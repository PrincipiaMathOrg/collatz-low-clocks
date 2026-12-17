import Collatz.Community.Ledger.WalletChartFaultTables
namespace CollatzConjecture.WalletChartAllMembers
open WalletCriticalSampleCheck (Row axis)
open WalletChartSurplus (Strict chosen)
open WalletChartNaturalPorts (forward owner owner_eq genuine)
open WalletChartNaturalPrice (Match start W entrance)
open WalletPumpedContacts (clock value)
open WalletChartFaultTables (Mem)
open WalletLadderWords (C up)
local notation "T" => shortcutStep
def Funded (z:Row) (b:Bool) (j h k g:ℕ):Prop:=
  Strict z b false j h g ∧ Strict z (!b) true j k g
theorem fault {z b R j h k g u d} (pair:Match z b R j h k (u:ℕ)) (fit:Funded z b j h k g)
    (eq:2^g*C u=W*axis z R+d):Mem z g d:=by
  have lo:WalletPositiveFareFloor.Path j h ((start false u:ℤ)+1) ((owner z b R:ℤ)+1):=by
    rw [show (start false u:ℤ)+1=3199029554+3^19*(u:ℤ) by simp [start];ring]
    exact pair.1
  have hi:WalletPositiveFareFloor.Path j k ((start true u:ℤ)+1) ((owner z (!b) R:ℤ)+1):=by
    rw [show (start true u:ℤ)+1=2332092543642+3^25*(u:ℤ) by simp [start];ring]
    exact pair.2
  by_cases same:b=chosen z
  · rw [same] at lo
    have fb:=fit.1
    rw [same] at fb
    obtain ⟨g0,cap,phase⟩:=WalletChartSurplus.fault lo fb eq
    exact WalletChartFaultTables.mem g0 cap phase
  · have other:(!b)=chosen z:=by cases b <;> cases q:chosen z <;> simp_all
    rw [other] at hi
    have fb:=fit.2
    rw [other] at fb
    obtain ⟨g0,cap,phase⟩:=WalletChartSurplus.fault hi fb eq
    exact WalletChartFaultTables.mem g0 cap phase
theorem buy {z b R j h k g n} (pair:Match z b R j h k n) (fit:Funded z b j h k g)
    (away:∀d, Mem z g d→2^g*C n.toNat≠W*axis z R+d):
    ∃u:ℕ,(u:ℤ)=n ∧ 2^g*C u<W*axis z R ∧ T^[20+j] (C u)=T^[clock z] (value b (axis z R)) ∧
    T^[20+j] (up (C u))=T^[clock z] (value (!b) (axis z R)):=by
  have pos:=genuine pair.1
  lift n to ℕ using pos
  have cost:2^g*C n<W*axis z R:=by
    by_contra! no
    obtain ⟨d,eq⟩:=Nat.exists_eq_add_of_le no
    exact away d (fault pair fit eq) eq
  refine ⟨n,rfl,cost,?_,?_⟩
  · have lo:WalletPositiveFareFloor.Path j h ((start false n:ℤ)+1) ((owner z b R:ℤ)+1):=by
      rw [show (start false n:ℤ)+1=3199029554+3^19*(n:ℤ) by simp [start];ring];exact pair.1
    have eq:=forward lo
    rw [Nat.add_comm,Function.iterate_add_apply,←show value false (C n)=C n by rfl,entrance,owner_eq]
    omega
  · have hi:WalletPositiveFareFloor.Path j k ((start true n:ℤ)+1) ((owner z (!b) R:ℤ)+1):=by
      rw [show (start true n:ℤ)+1=2332092543642+3^25*(n:ℤ) by simp [start];ring];exact pair.2
    have eq:=forward hi
    rw [Nat.add_comm,Function.iterate_add_apply,←show value true (C n)=up (C n) by rfl,entrance,owner_eq]
    omega
theorem cash29 {b R j h k g n} (pair:Match .r29 b R j h k n) (fit:Funded .r29 b j h k g):
    2^g*C n.toNat<W*axis .r29 R:=by
  obtain ⟨u,eq,cut,_⟩:=buy pair fit (fun d hd=>(WalletChartFaultTables.no29 _ d hd).elim)
  subst n;exact cut
theorem cash40 {b R j h k g n} (pair:Match .r40 b R j h k n) (fit:Funded .r40 b j h k g) (high:6≤g):
    2^g*C n.toNat<W*axis .r40 R:=by
  obtain ⟨u,eq,cut,_⟩:=buy pair fit (fun _ hd=>((Nat.not_lt.mpr high) ((WalletChartFaultTables.digits hd).2 rfl)).elim)
  subst n;exact cut
#print axioms buy
#print axioms cash29
#print axioms cash40
end CollatzConjecture.WalletChartAllMembers
