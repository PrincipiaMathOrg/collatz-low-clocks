import Collatz.Community.Ledger.FourPairedReturns

/-! A signed pair for the second of the nine M1 lifts.
    Arithmetic and actual meetings only. Registration is a separate check. -/
namespace CollatzConjecture.SignedM1Return
open Function FourPairedReturns
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem fork_aux (k z : ℕ) (hk : ¬ 2^k ∣ z+1) :
    ∃ h : ℕ, shortcutStep^[h] (3*z+2) = shortcutStep^[h] z ∨
      shortcutStep^[h] (3*z+2) = shortcutStep^[h] (9*z+8) := by
  induction k generalizing z with
  | zero => simp at hk
  | succ k ih =>
    by_cases hz : z%2=0
    · refine ⟨2,?_⟩
      have e1 : shortcutStep z = z/2 := by simp [shortcutStep,Nat.even_iff,hz]
      have e2 : shortcutStep (3*z+2) = (3*z+2)/2 := by
        rw [shortcutStep, ite_eq_left (Nat.even_iff.mpr (by omega))]
      have e3 : shortcutStep (9*z+8) = (9*z+8)/2 := by
        rw [shortcutStep, ite_eq_left (Nat.even_iff.mpr (by omega))]
      simp only [iterate_succ_apply,iterate_zero_apply,e1,e2,e3]
      by_cases hh : z%4=2
      · left
        simp only [shortcutStep,Nat.even_iff]
        split_ifs <;> omega
      · right
        simp only [shortcutStep,Nat.even_iff]
        split_ifs <;> omega
    · let w := (3*z+1)/2
      have step1 : shortcutStep z = w := by simp [shortcutStep,Nat.even_iff,hz,w]
      have step2 : shortcutStep (3*z+2) = 3*w+2 := by
        rw [shortcutStep, ite_eq_right (show ¬Even (3*z+2) by rw [Nat.even_iff]; omega)]
        unfold w
        omega
      have step3 : shortcutStep (9*z+8) = 9*w+8 := by
        rw [shortcutStep, ite_eq_right (show ¬Even (9*z+8) by rw [Nat.even_iff]; omega)]
        unfold w
        omega
      have hn : ¬ 2^k ∣ w+1 := by
        intro hd
        apply hk
        have hw : w+1=3*((z+1)/2) := by unfold w; omega
        rw [hw] at hd
        have cp : Nat.Coprime (2^k) 3 := (by decide : Nat.Coprime 2 3).pow_left k
        have hh := cp.dvd_of_dvd_mul_left hd
        rw [pow_succ',show z+1=2*((z+1)/2) by omega]
        exact Nat.mul_dvd_mul_left 2 hh
      obtain ⟨h,he⟩ := ih w hn
      refine ⟨h+1,?_⟩
      simpa only [iterate_succ_apply,step1,step2,step3] using he

def Meets (x y : ℕ) := ∃ i j : ℕ, shortcutStep^[i] x = shortcutStep^[j] y

def x (t : ℕ) := 2249077695710054194 + 14215144014964850688*t
def a (t : ℕ) := 247889338972996438596437650 + 1566767862220559410419204096*t
def b (t : ℕ) := 440692158174215891371651090 + 2785365088392105618523029504*t

theorem m1_second (t : ℕ) :
    x t = source (2270241+14348907*t) ∧
    ((2^30*a t < 2^65*x t ∧ Meets (x t) (a t) ∧ Meets (9*x t-1) (9*a t-1)) ∨
     (2^30*b t < 2^65*x t ∧ Meets (x t) (9*b t-1) ∧ Meets (9*x t-1) (b t))) := by
  refine ⟨by unfold x source; ring,?_⟩
  have lin (c d : ℕ) (hc : 0<c) : 9*(c+d*t)-1 = 9*c-1+9*d*t := by
    rw [mul_add,mul_assoc]; omega
  have eqs :
      shortcutStep^[24] (x t) = shortcutStep^[84] (a t) ∧
      shortcutStep^[24] (x t) = shortcutStep^[88] (9*b t-1) ∧
      shortcutStep^[24] (9*x t-1) = 3*shortcutStep^[84] (9*a t-1)+2 ∧
      shortcutStep^[88] (b t) = 9*shortcutStep^[84] (9*a t-1)+8 := by
    unfold x a b
    simp only [lin _ _ (by decide : 0 < (2249077695710054194:ℕ)),
      lin _ _ (by decide : 0 < (247889338972996438596437650:ℕ)),
      lin _ _ (by decide : 0 < (440692158174215891371651090:ℕ))]
    simp only [advance_sound _ _ _ _ (by decide +kernel : 2^24 ∣ (14215144014964850688:ℕ)),
      advance_sound _ _ _ _ (by decide +kernel : 2^24 ∣ 9*(14215144014964850688:ℕ)),
      advance_sound _ _ _ _ (by decide +kernel : 2^84 ∣ (1566767862220559410419204096:ℕ)),
      advance_sound _ _ _ _ (by decide +kernel : 2^84 ∣ 9*(1566767862220559410419204096:ℕ)),
      advance_sound _ _ _ _ (by decide +kernel : 2^88 ∣ (2785365088392105618523029504:ℕ)),
      advance_sound _ _ _ _ (by decide +kernel : 2^88 ∣ 9*(2785365088392105618523029504:ℕ))]
    have num0 : advance 24 2249077695710054194 14215144014964850688 = (879537985417466,5559060566555523) := by decide +kernel
    have num1 : advance 24 (9*2249077695710054194-1) (9*14215144014964850688) = (1923549574107996620,12157665459056928801) := by decide +kernel
    have num2 : advance 84 247889338972996438596437650 1566767862220559410419204096 = (879537985417466,5559060566555523) := by decide +kernel
    have num3 : advance 84 (9*247889338972996438596437650-1) (9*1566767862220559410419204096) = (641183191369332206,4052555153018976267) := by decide +kernel
    have num4 : advance 88 440692158174215891371651090 2785365088392105618523029504 = (5770648722323989862,36472996377170786403) := by decide +kernel
    have num5 : advance 88 (9*440692158174215891371651090-1) (9*2785365088392105618523029504) = (879537985417466,5559060566555523) := by decide +kernel
    norm_num [num0,num1,num2,num3,num4,num5]
    omega
  obtain ⟨p,q,r,s⟩ := eqs
  let z := shortcutStep^[84] (9*a t-1)
  have small : ¬2^(z+1) ∣ z+1 := fun h => (Nat.not_le.mpr (Nat.lt_two_pow_self)) (Nat.le_of_dvd (by omega) h)
  obtain ⟨h,hz|hz⟩ := fork_aux (z+1) z small
  · left
    refine ⟨by unfold x a; omega,⟨24,84,p⟩,h+24,h+84,?_⟩
    rw [iterate_add_apply,iterate_add_apply,r]
    exact hz
  · right
    refine ⟨by unfold x b; omega,⟨24,88,q⟩,h+24,h+88,?_⟩
    rw [iterate_add_apply,iterate_add_apply,r,s]
    exact hz

#print axioms m1_second
end CollatzConjecture.SignedM1Return
