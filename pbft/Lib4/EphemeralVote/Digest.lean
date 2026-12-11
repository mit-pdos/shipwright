import Lib4.Pbft3.EphemeralVoteImplementation

open Runtime (NodeID Time Event Signature Future)
open NodeRuntime (Verifier)
open ProtocolDefinitions (ViewValue ViewProof ValueCertificate)

namespace EphemeralVoteDigest
open EphemeralVoteImplementation

def handleActiveSpec {Env LazySig : Type} (codec : Codec.Bytes Message)
    (node : Node LazySig)
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySig) :
    Node LazySig × Env :=

  match rt.evt with
  | .interrupt =>
    let ctrl := rt.ctx.interrupt ()

    match ctrl with
    | .wake proof val ocert =>
      if node.vproof.isNone then
        ({ node with vproof := some (proof, val, ocert) }, rt.env)
      else
        (node, rt.env)

    | .send val proof =>
      if node.send.isSome then
        (node, rt.env)

      else
        let ores := rt.ctx.unseal_ proof ()
        let vproof := if node.vproof.isSome then node.vproof
          else if ores.isSome then some (proof, ores.get!.1,
                                                  ores.get!.2) else node.vproof
        let rmsgdata := voteData rt.sys.hash codec val
        let sig := rt.sys.sign rmsgdata
        let msg := Message.vote node.params.id rmsgdata none
        let msgdata := codec.enc msg
        let env :=
          RuntimeLibrary.transmitAll rt.sys.transmit rt.env msgdata [sig]
          node.params.size
        ({ node with vproof := vproof, send := some val }, env)

    | .noop => (node, rt.env)

  | .timeout _ => (node, rt.env)

  | .message emsg esigs =>
    let omsg := codec.dec emsg
    match omsg with
    | none => (node, rt.env)
    | some msg =>
      match msg with
      | .vote src data proof =>
        if src ∈ node.votes then
          (node, rt.env)
        else if src ≥ node.params.size
              then
          (node, rt.env)
        else if esigs.length ≠ 1 then
          (node, rt.env)

        else if node.vproof.isNone && proof.isNone then
          if rt.ctx.hold () && earlyKeep codec node src data esigs[0]!
              rt.sys.verify then
            ({ node with
                votes := node.votes.insert src (data, esigs[0]!),
                voters := node.voters.insert data
                  ((if hd : data ∈ node.voters then node.voters.get data hd
                    else []) ++ [(src, esigs[0]!)]) }, rt.env)
          else
            (node, rt.sys.transmit rt.env src
              (codec.enc (.retry node.params.id)) [])
        else if node.cert.isSome then
          (node, rt.env)
        else
          let oval := codec.dec data
          match oval with
          | some (.rawDigest _) =>
            let sig := esigs[0]!
            let ok := rt.sys.verify src data sig

            let ores : RuntimeLibrary.FutureOption (ViewValue × Option
                    ValueCertificate) :=
              if node.vproof.isSome then RuntimeLibrary.futureNone
              else rt.ctx.unseal_ proof.get!
            let ok0 : Future := if node.vproof.isSome then RuntimeLibrary.futureTrue
              else RuntimeLibrary.futureOptionBool ores

            if ok () && ok0 () then
              let votes := node.votes.insert src (data, sig)
              let vproof := if node.vproof.isSome then node.vproof
                else some (proof.get!, (ores ()).get!.1, (ores ()).get!.2)
              let vlist :=
                  if hd :
                  data ∈ node.voters then node.voters.get data hd else []
              let vlist' := vlist ++ [(src, sig)]
              let voters := node.voters.insert data vlist'
              let newq := Quorum.supermajority node.params.size vlist'.length &&
                  node.cert.isNone

              if newq && node.vproof.isNone then
                ({ node with vproof := vproof }, rt.sys.transmit rt.env src
                    (codec.enc (.retry node.params.id)) [])
              else if newq && (preimageSpec rt.sys.hash codec node data).isSome then
                let val := (preimageSpec rt.sys.hash codec node data).get!
                let cert0 : Certificate :=
                    { votedata := codec.enc (.rawVote val), voters := vlist' }
                ({ node with vproof := vproof, votes := votes, voters := voters,
                              cert := some (cert0, val) },
                  rt.env)
              else
                ({ node with vproof := vproof, votes := votes, voters :=
                              voters }, rt.env)
            else
              (node, rt.env)
          | _ => (node, rt.env)

      | .retry src =>
        if node.vproof.isSome && node.send.isSome then
          let rmsgdata := voteData rt.sys.hash codec node.send.get!
          let sig := rt.sys.sign rmsgdata
          let vmsg :=
              Message.vote node.params.id rmsgdata (some node.vproof.get!.1)
          let vmsgdata := codec.enc vmsg
          let env := rt.sys.transmit rt.env src vmsgdata [sig]
          (node, env)
        else
          (node, rt.env)

      | .rawVote _ => (node, rt.env)
      | .rawDigest _ => (node, rt.env)

def processNewVoteHelperSpec {LazySig : Type}
    (checkViewProof : EphemeralVoteAPI.CheckViewProofQ)
    (codec : Codec.Bytes Message) (node : Node LazySig)
    (verify : Verifier) (hash : Runtime.Hasher) (evt : Event) : Option (ViewValue × List
      (NodeID × Signature) × Bool × Option ViewProof × ViewProof) :=
  match evt with
  | .message emsg esigs =>
    let omsg := codec.dec emsg
    match omsg with
    | none => none
    | some msg =>
      match msg with
      | .vote src data proof =>
        if src ∈ node.votes then
          none
        else if src ≥ node.params.size
              then
          none
        else if esigs.length ≠ 1 then
          none
        else if node.vproof.isNone && proof.isNone then
          none
        else if node.cert.isSome then
          none
        else
          let oval := codec.dec data
          match oval with
          | some (.rawDigest _) =>
            let ok0 : Future := if node.vproof.isSome then RuntimeLibrary.futureTrue
              else checkViewProof proof.get!
            let pre := preimageSpec hash codec node data
            let ovalval := pre.getD none

            let sig := esigs[0]!
            let ok := verify src data sig

            let vlist :=
                if hd : data ∈ node.voters then node.voters.get data hd else []
            let vlist' := vlist ++ [(src, sig)]
            let newq := Quorum.supermajority node.params.size vlist'.length &&
                node.cert.isNone && node.vproof.isSome && pre.isSome

            let mproof :=
                if node.vproof.isSome then node.vproof.get!.1 else proof.get!

            if ok () && ok0
                () then some (ovalval, vlist', newq, proof, mproof) else none
          | _ => none
      | _ => none
  | _ => none

def withDig {Env LazySig : Type} (hash : Runtime.Hasher)
    (codec : Codec.Bytes Message) (r : Node LazySig × Env) :
    Node LazySig × Env :=
  ({ r.1 with sdig := r.1.send.map (voteData hash codec) }, r.2)

theorem withDig_digOk {Env LazySig : Type} (hash : Runtime.Hasher)
    (codec : Codec.Bytes Message) (r : Node LazySig × Env) :
    DigOk hash codec (withDig hash codec r).1 := rfl

theorem processNewVoteHelper_eq_spec {LazySig : Type}
    (checkViewProof : EphemeralVoteAPI.CheckViewProofQ)
    (codec : Codec.Bytes Message) (node : Node LazySig)
    (verify : Verifier) (hash : Runtime.Hasher) (evt : Event)
    (h : DigOk hash codec node) :
    processNewVoteHelper checkViewProof codec node verify hash evt =
      processNewVoteHelperSpec checkViewProof codec node verify hash evt := by
  unfold processNewVoteHelper processNewVoteHelperSpec
  simp only [preimage_eq_spec h]
  rfl

theorem handleActive_eq_spec {Env LazySig : Type}
    (codec : Codec.Bytes Message) (node : Node LazySig)
    (rt : NodeRuntime.Input Env EphemeralVoteAPI.Context LazySig)
    (hh : HintStep rt) (h : DigOk rt.sys.hash codec node) :
    handleActive codec node rt =
      withDig rt.sys.hash codec (handleActiveSpec codec node rt) := by
  unfold DigOk at h
  rcases node with ⟨params, send, vproof, start, votes, voters, cert, sdig⟩
  simp only at h
  subst h
  rcases rt with ⟨sys, env, ctx, evt⟩
  rcases evt with _ | _ | ⟨emsg, esigs⟩
  · rcases hc : ctx.interrupt () with ⟨proof, val, ocert⟩ | ⟨val, proof⟩ | _
    · simp only [handleActive, handleActiveSpec, hc]
      split <;> rfl
    · simp only [handleActive, handleActiveSpec, hc,
        hintDigest_eq (hh val proof rfl hc)]
      split <;> rfl
    · simp only [handleActive, handleActiveSpec, hc]; rfl
  · rfl
  · rcases hm : codec.dec emsg with _ | (_ | ⟨src, data, proof⟩ | src | _)
    · simp only [handleActive, handleActiveSpec, hm]; rfl
    · simp only [handleActive, handleActiveSpec, hm]; rfl
    · rcases hd : codec.dec data with _ | (val | _ | _ | _) <;>
        simp only [handleActive, handleActiveSpec, hm, hd,
          preimage_eq_spec (rfl : DigOk sys.hash codec (Node.mk (LazySig := LazySig)
            params send vproof start votes voters cert
            (send.map (voteData sys.hash codec)))),
          apply_ite (withDig sys.hash codec)] <;> rfl
    · simp only [handleActive, handleActiveSpec, hm,
        apply_ite (withDig sys.hash codec)]
      rfl
    · simp only [handleActive, handleActiveSpec, hm]; rfl

end EphemeralVoteDigest
