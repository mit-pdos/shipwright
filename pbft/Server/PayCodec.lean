import Lib4.Pbft3.PaymentsAPI
import Server.Apps

namespace Server.PayCodec

abbrev Transaction := PaymentsAPI.Transaction
abbrev Receipt := PaymentsAPI.Receipt
abbrev Balances := PaymentsAPI.Balances

def encTx : Transaction → ByteArray
  | PaymentsAPI.Transaction.read_ => ByteArray.mk #[0]
  | PaymentsAPI.Transaction.pay dest amt => ByteArray.mk #[1] ++ StreamCodec.encodeNat amt ++ dest.bytes

def decTx (data : ByteArray) : Option Transaction :=
  if data.size = 1 && data.get! 0 == 0 then some PaymentsAPI.Transaction.read_
  else if data.size ≥ 1 && data.get! 0 == 1 then
    let (amt, rest) := StreamCodec.decodeNat (data.extract 1 data.size)
    some (PaymentsAPI.Transaction.pay ⟨rest⟩ amt)
  else none

def encReceipt : Receipt → ByteArray
  | PaymentsAPI.Receipt.status amt => ByteArray.mk #[0] ++ StreamCodec.encodeNat amt
  | PaymentsAPI.Receipt.processed ok => ByteArray.mk #[1, if ok then 1 else 0]

def decReceipt (data : ByteArray) : Option Receipt :=
  if data.size ≥ 1 && data.get! 0 == 0 then
    some (PaymentsAPI.Receipt.status (StreamCodec.decodeNat (data.extract 1 data.size)).1)
  else if data.size = 2 && data.get! 0 == 1 then
    some (PaymentsAPI.Receipt.processed (data.get! 1 == 1))
  else none

def entries (bal : Balances) : List (Runtime.PublicKey × Nat) :=
  (Dafny.Map.keys bal |>.sort (· ≤ ·)).map fun k => (k, PaymentsAPI.lookup bal k)

def encBal (bal : Balances) : ByteArray :=
  (entries bal).foldl (fun buf (k, a) => putKey (buf ++ StreamCodec.encodeNat a) k)
    (StreamCodec.encodeNat (entries bal).length)

def getEntries (acc : List (Runtime.PublicKey × Nat)) :
    Nat → ByteArray → Option (List (Runtime.PublicKey × Nat))
  | 0, data => if data.size = 0 then some acc.reverse else none
  | n + 1, data =>
    let (a, rest) := StreamCodec.decodeNat data
    match getKey? rest with
    | none => none
    | some (k, rest') => getEntries ((k, a) :: acc) n rest'

def ofEntries (l : List (Runtime.PublicKey × Nat)) : Balances :=
  l.foldl (fun m (k, a) => Dafny.Map.insert m k a) (Dafny.Map.empty : Balances)

def decBal (data : ByteArray) : Option Balances :=
  let (n, rest) := StreamCodec.decodeNat data
  (getEntries [] n rest).map ofEntries

def opcodec : Codec.Bytes Transaction := ⟨encTx, decTx⟩
def mcodec : Codec.Bytes Balances := ⟨encBal, decBal⟩
def rcodec : Codec.Bytes Receipt := ⟨encReceipt, decReceipt⟩

end Server.PayCodec
