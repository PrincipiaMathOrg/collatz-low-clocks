import Collatz.Community.Ledger.Edge2629

/-! Outside four residue classes the only companion-six edge reaching cell 27
comes from b729_384. Its source is selected and misses every cheap book. -/
namespace CollatzConjecture.Edge27
open ThreeHeightSixGateCertificates
open Original54Crossed (B)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314SixWithoutFive (Selected)
open Row314MiddleFootprints (SixDonor)
open RebookedCrossedCuts (separated)
open private solve rawMiss from Collatz.Community.Ledger.Edge2629

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def clearSource (g : Form) :=
  decide (separated 323510194 509607936 g.constant g.slope)

private def gateOK (f g : Form) := decide (
  separated 5110131764530 9895604649984 g.constant g.slope ∨
  (g.constant=2310221974834 ∧ g.slope=1190155742208) ∨
  (g.constant=67582672906546 ∧ g.slope=32134205039616) ∨
  (g.constant=92575943492914 ∧ g.slope=32134205039616) ∨
  (g.constant=78294074586418 ∧ g.slope=32134205039616) ∨
  (g.constant=9972038962 ∧ g.slope=6530347008 ∧ f.constant=5129650 ∧ f.slope=3359232))

private theorem bookTest {f gs} (reg : Row314CarrySix.Book f gs) :
    gs.all (fun g => clearSource g.form && gateOK f g.form) = true := by
  cases reg <;> decide +kernel

private theorem ticketsTest {rs} (reg : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => clearSource r.gate.form) = true := by
  cases reg <;> decide +kernel

private theorem noCheap {b : ℕ} (cheap : CheapSix b) {k : ℕ}
    (eq : b=323510194+509607936*k) : False := by
  rcases cheap with ⟨_,rs,reg,r,mem,t,rfl⟩ | ⟨_,a,f,gs,reg,g,mem,t,_,rfl⟩ | image
  · unfold value at eq
    exact rawMiss eq (of_decide_eq_true (List.all_eq_true.mp (ticketsTest reg) r mem))
  · unfold value at eq
    exact rawMiss eq (of_decide_eq_true (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (bookTest reg) g mem)).1)
  · cases image <;> exact rawMiss eq (by decide +kernel)

theorem noSix (q : ℕ) (off1 : q%129140163 ≠ 70574576) (off2 : q%3486784401 ≠ 987841742)
    (off3 : q%3486784401 ≠ 213000764) (off4 : q%3486784401 ≠ 2150103209) :
    ¬SixDonor (B 27 q) := by
  rintro ⟨b,early,f,gs,reg,g,mem,t,rfl,h⟩
  change 5110131764530+9895604649984*q=g.form.constant+g.form.slope*t at h
  have good := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (bookTest reg) g mem)).2
  rcases good with sep | ⟨gc,gm⟩ | ⟨gc,gm⟩ | ⟨gc,gm⟩ | ⟨gc,gm⟩ | ⟨gc,gm,fc,fs⟩
  · exact rawMiss h.symm sep
  · rw [gc,gm] at h
    obtain ⟨k,hk⟩ := solve h 70574576 129140163 (by decide) (by decide +kernel)
      (by decide) (by decide +kernel)
    exact off1 (by rw [hk,Nat.add_mul_mod_self_left])
  · rw [gc,gm] at h
    obtain ⟨k,hk⟩ := solve h 987841742 3486784401 (by decide) (by decide +kernel)
      (by decide) (by decide +kernel)
    exact off2 (by rw [hk,Nat.add_mul_mod_self_left])
  · rw [gc,gm] at h
    obtain ⟨k,hk⟩ := solve h 213000764 3486784401 (by decide) (by decide +kernel)
      (by decide) (by decide +kernel)
    exact off3 (by rw [hk,Nat.add_mul_mod_self_left])
  · rw [gc,gm] at h
    obtain ⟨k,hk⟩ := solve h 2150103209 3486784401 (by decide) (by decide +kernel)
      (by decide) (by decide +kernel)
    exact off4 (by rw [hk,Nat.add_mul_mod_self_left])
  · rw [gc,gm] at h
    obtain ⟨k,rfl⟩ := solve h.symm 81757165 268435456 (by decide) (by decide +kernel)
      (by decide) (by decide +kernel)
    simp only [value,fc,fs] at early
    rcases early with cheap | reject
    · exact noCheap cheap (k := 538926+1769472*k) (by omega)
    · apply reject
      rw [show (5129650+3359232*(81757165+268435456*k)-946)/4608 =
          384+729*(81757166+268435456*k) by omega]
      exact .of8 (.ray729_384 _)

end CollatzConjecture.Edge27
