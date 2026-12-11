import Lib4.Pbft3.RSMMain
import Lib4.Pbft3.RSMBuild
import Framework.Server.Bridge
import Server.Apps
import Server.Report

set_option compiler.extract_closed false

namespace Server.Rsm

open Server.Bridge

def makeUpdate {Machine Op Res : Type} (app : Application Machine Op Res) :
    ReplicationServiceAPI.Update Machine Op Res :=
  fun dir m req => app.update dir m req.src req.cnt req.op

def makeCodec {T : Type} (enc : T → ByteArray) (dec : ByteArray → Option T) :
    Codec.Bytes T :=
  Codec.Codec.mk enc dec

abbrev toApp {Machine Op Res : Type} (app : Application Machine Op Res) :
    ReplicationServiceAPI.App :=
  { Machine := Machine, Operation := Op, Result := Res, update :=
      makeUpdate app,
    opcodec := makeCodec app.enc app.dec, mcodec := makeCodec app.encM app.decM,
    rcodec := makeCodec app.encR app.decR,
    updateAt := fun dir m i req => app.updateAt dir m i req.src req.cnt req.op,
    updateAt_eq := fun dir m i req => app.updateAt_eq dir m i req.src req.cnt
      req.op }

def config {Machine Op Res : Type} (app : Application Machine Op Res)
    (dir replicas : Runtime.Directory.Indexed) (priv : RSMMain.PrivConfig) :
    RSMMain.Config Machine RSMMain.PrivConfig :=
  { directory := dir, replicas := replicas, init := app.init, priv := priv }

theorem config_eq {Machine Op Res : Type} (app : Application Machine Op Res)
    (dir replicas : Runtime.Directory.Indexed) (priv : RSMMain.PrivConfig) :
    config app dir replicas priv =
      RSMMain.Config.mk dir replicas app.init priv :=
  rfl

def check {Machine Op Res : Type} (_app : Application Machine Op Res) :
    RSMMain.Config Machine RSMMain.PrivConfig → Bool :=
  RSMMain.checkParameters

theorem check_eq {Machine Op Res : Type} (app : Application Machine Op Res) :
    check app = RSMMain.checkParameters :=
  rfl

def protocol {Machine Op Res : Type} [DecidableEq Machine] [DecidableEq Res]
    (app : Application Machine Op Res) :
    Protocol (RSMMain.Config Machine RSMMain.PrivConfig) Op
      (ReplicationServiceAPI.Query Op Res) :=
  let prog := RSMMain.build (Env := Env) (LazySig := LazySig) (toApp app)
    app.init
  let step := (RSMMain.runStep (Env := Env) (LazySig := LazySig)
      (toApp app) app.init).fn
  stepProtocol step RSMMain.makeRecord prog.1.init
      (fun op => (⟨fun () => op⟩ : ReplicationServiceAPI.Context Op)) id
      Server.Report.showParams

end Server.Rsm
