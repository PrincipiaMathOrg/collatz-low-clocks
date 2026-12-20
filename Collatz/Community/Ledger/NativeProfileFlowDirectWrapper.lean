-- Generic direct-gate wrapper for NativeProfileFlow.Ready plus the 12 R-tag
-- instances at buyer (1061111159576370514, 1247968747541495808).
-- Data from findings n-9b42c22092 (tcejvan19, think-67358e418bcd);
-- serving noDivergentOrbit/noNontrivialCycle via
-- Row314Ray40ThreeGates.open_steps_iff. Discharges neither row-314 callback.
import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.Row314DirectSupport
import Collatz.Community.Ledger.Row314LocalizedFootprints

namespace CollatzConjecture.NativeProfileFlowDirectWrapper

/-- Generic direct wrapper: ordinary helper whose cylinder lies in a
Row314DirectSupport.Donors gate family is Ready, via admitFloor. -/
theorem ready_direct {A S a s ga gs u p : ℕ}
    (ok : NativeProfileFlow.ordinary A S a s)
    (ha : a = ga + gs * u) (hs : s = gs * p)
    (hgate : ∀ t, Row314DirectSupport.Donors (ga + gs * t)) :
    NativeProfileFlow.Ready A S a s := by
  apply NativeProfileFlow.admitFloor ok
  intro z
  have hzz : a + s * z = ga + gs * (u + p * z) := by rw [ha, hs]; ring
  rw [hzz]
  exact Or.inl (Or.inr (Or.inr (Or.inl (hgate _))))

/-- Gate 0 family of Row314DirectSupport.Donors. -/
theorem gate0_family : ∀ t, Row314DirectSupport.Donors (31129325362 + 19327352832 * t) :=
  fun t => Row314DirectSupport.Donors.gate0 t

/-- Gate 5 family of Row314DirectSupport.Donors. -/
theorem gate5_family : ∀ t, Row314DirectSupport.Donors (14296163122 + 9663676416 * t) :=
  fun t => Row314DirectSupport.Donors.gate5 t

theorem ready_2941 : NativeProfileFlow.Ready 1061111159576370514 1247968747541495808
    37509775537458012933574450 44115102527743250191613952 :=
  ready_direct (ga := 31129325362) (gs := 19327352832) (u := 1940761151488559) (p := 2282521714753536) (by decide) (by decide) (by decide) gate0_family

theorem ready_2942 : NativeProfileFlow.Ready 1061111159576370514 1247968747541495808
    900234612898992309543358258 1058762460665838004598734848 :=
  ready_direct (ga := 31129325362) (gs := 19327352832) (u := 46578267635725453) (p := 54780521154084864) (by decide) (by decide) (by decide) gate0_family

theorem ready_2943 : NativeProfileFlow.Ready 1061111159576370514 1247968747541495808
    400104272399552139836510002 470561093629261335377215488 :=
  ready_direct (ga := 31129325362) (gs := 19327352832) (u := 20701452282544645) (p := 24346898290704384) (by decide) (by decide) (by decide) gate0_family

theorem ready_2944 : NativeProfileFlow.Ready 1061111159576370514 1247968747541495808
    355648242132935234574077746 418276527670454520335302656 :=
  ready_direct (ga := 31129325362) (gs := 19327352832) (u := 18401290917817462) (p := 21641687369515008) (by decide) (by decide) (by decide) gate0_family

theorem ready_2945 : NativeProfileFlow.Ready 1061111159576370514 1247968747541495808
    1066944726398805699445641010 1254829583011363561005907968 :=
  ready_direct (ga := 31129325362) (gs := 19327352832) (u := 55203872753452389) (p := 64925062108545024) (by decide) (by decide) (by decide) gate0_family

theorem ready_2946 : NativeProfileFlow.Ready 1061111159576370514 1247968747541495808
    52688628464138553302175538 61966892988215484494118912 :=
  ready_direct (ga := 31129325362) (gs := 19327352832) (u := 2726117173009993) (p := 3206175906594816) (by decide) (by decide) (by decide) gate0_family

theorem ready_2947 : NativeProfileFlow.Ready 1061111159576370514 1247968747541495808
    999132510134775527024873266 1175075896665419557814403072 :=
  ready_direct (ga := 31129325362) (gs := 19327352832) (u := 51695258984485822) (p := 60798594969501696) (by decide) (by decide) (by decide) gate0_family

theorem ready_2948 : NativeProfileFlow.Ready 1061111159576370514 1247968747541495808
    222029446696616784372682546 261127977036759901736534016 :=
  ready_direct (ga := 31129325362) (gs := 19327352832) (u := 11487835329885737) (p := 13510798882111488) (by decide) (by decide) (by decide) gate0_family

theorem ready_2949 : NativeProfileFlow.Ready 1061111159576370514 1247968747541495808
    11114007566654226116256562 13071141489701703760478208 :=
  ready_direct (ga := 14296163122) (gs := 9663676416) (u := 1150080682363590) (p := 1352605460594688) (by decide) (by decide) (by decide) gate5_family

theorem ready_2950 : NativeProfileFlow.Ready 1061111159576370514 1247968747541495808
    1066944726398805701939831602 1254829583011363561005907968 :=
  ready_direct (ga := 14296163122) (gs := 9663676416) (u := 110407745506904780) (p := 129850124217090048) (by decide) (by decide) (by decide) gate5_family

theorem ready_2951 : NativeProfileFlow.Ready 1061111159576370514 1247968747541495808
    632263541569662637926392626 743602715858585813929426944 :=
  ready_direct (ga := 14296163122) (gs := 9663676416) (u := 65426812152239869) (p := 76948221758275584) (by decide) (by decide) (by decide) gate5_family

theorem ready_2952 : NativeProfileFlow.Ready 1061111159576370514 1247968747541495808
    666088340089850351335646002 783383931110279705209602048 :=
  ready_direct (ga := 14296163122) (gs := 9663676416) (u := 68927011979314430) (p := 81064793292668928) (by decide) (by decide) (by decide) gate5_family

end CollatzConjecture.NativeProfileFlowDirectWrapper
