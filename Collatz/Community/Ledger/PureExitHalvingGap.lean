import Collatz.Community.Ledger.PureExitHalving
namespace CollatzConjecture.PureExitHalvingGap
open PureExitHalving Function MixedBundleTrajectory

private theorem below_seed (H s t : ℕ) (small : s<2^H)
    (first : 49 ≡ power s [MOD 2^(H+3)]) (second : 49 ≡ power t [MOD 2^(H+3)]) : s≤t := by
  by_contra! early
  let d:=s-t
  have fac : power s=power t*(3^42)^d := by
    unfold power;rw [←pow_mul,←pow_add];congr 1;unfold d;omega
  have dvd:=Nat.ModEq.dvd' (second.symm.trans first)
  rw [fac,show power t*(3^42)^d-power t=power t*((3^42)^d-1) by rw [Nat.mul_sub,Nat.mul_one]] at dvd
  have cp : Nat.Coprime (2^(H+3)) (power t) := by
    unfold power;exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have le:=Nat.le_of_dvd (by unfold d;omega : 0<d) (PureExitOrder.order H d (cp.dvd_of_dvd_mul_left dvd))
  unfold d at le;omega

private theorem size_bound {t h y : ℕ} (form : power t=49+2^(h+2)*y)
    (afford : 196609*y<81000*B (PureExitHalving.grade t) 1) : 54*t+562<95*h := by
  by_contra! bad
  have low:=PureExitOdds.obstruction (PureExitHalving.grade t) (h+2) (by unfold PureExitHalving.grade;omega)
  rw [Nat.add_comm (a _) _,iterate_add_apply,(MixedLateMargins.exit _).2] at low
  change 81000*B (PureExitHalving.grade t) 1<196609*shortcutStep^[h+2] (PureExitSandwich.U (PureExitHalving.grade t)) at low
  rw [clock form] at low;omega

def seed : ℕ := 0x1881c5e6180b64ef5555fa471e729ab7306bacea7dfd747834203d2508023656f984f3e5a88c58346b0d266083f73dd80f466d26692f3f9405a340dcfbf41c08776327436c8ef6a7ed417e9459570643051b68c8aa2c4ceeec50bf87f859953dee03c8b00f2b2215bff57888aeca1ba9507b8441c9e5f44b559ca9fe3cf6524bf

private theorem modular (H s : ℕ) (cert : Nat.powMod 3 (518+42*s) (2^(H+3))=49%(2^(H+3))) :
    49 ≡ power s [MOD 2^(H+3)] := by
  change 49%2^(H+3)=3^(518+42*s)%2^(H+3)
  rw [←Nat.powMod_def];exact cert.symm

theorem desert {t : ℕ} (yes : bought t) : 2^1024<t := by
  obtain ⟨h,y,form,ok⟩:=yes
  have minH:=size_bound form ok
  have addr (H : ℕ) (fit : H+3≤h+2) : 49 ≡ power t [MOD 2^(H+3)] := by
    rw [form]
    apply Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 fit)
    simp [Nat.ModEq,Nat.add_mod]
  have one:=below_seed 5 31 t (by decide) (modular _ _ (by decide +kernel)) (addr 5 (by omega))
  have two:=below_seed 23 6628543 t (by decide) (modular _ _ (by decide +kernel)) (addr 23 (by omega))
  have three:=below_seed 1025 seed t (by decide +kernel) (modular _ _ (by decide +kernel)) (addr 1025 (by omega))
  exact (by decide +kernel : 2^1024<seed).trans_le three
#print axioms desert
end CollatzConjecture.PureExitHalvingGap
