import Lib4H.HotStuff.HotStuffMain
import Framework.Server.Bridge
import Server.Apps
import Server.Rsm

namespace ServerH.Hs

open Server Server.Bridge

def config {Machine Op Res : Type} (app : Application Machine Op Res)
    (dir replicas : Runtime.Directory.Indexed) (priv : RSMMain.PrivConfig) :
    RSMMain.Config Machine RSMMain.PrivConfig :=
  Server.Rsm.config app dir replicas priv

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
  let built := HotStuffMain.build (Env := Env) (LazySig := LazySig)
    (Server.Rsm.toApp app) app.init
  let step := (HotStuffMain.buildStep (Env := Env) (LazySig := LazySig)
      (Server.Rsm.toApp app) app.init).fn
  stepProtocol step RSMMain.makeRecord built.1.init
      (fun op => (⟨fun () => op⟩ : ReplicationServiceAPI.Context Op)) id
      Server.Report.showParams

end ServerH.Hs
