import Collatz.Community.Ledger.WeightedCentreNegativeTerminalNow
import Collatz.Community.Ledger.BoundedActualInversePrefixNow

namespace CollatzConjecture.WeightedCentreTerminalMenuNow
open Function
open WeightedCentreNegativeTerminalNow (Eupper upper_attach)
open OriginalDirectSixRowsNow (C X row geom)
open DirectJointCentreNow (A s)
open UniversalIntegerRelay (W)
open BoundedActualInversePrefixNow (inverse_block)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def cap (r : Bool) : ℕ := if r then 32 else 121
def Menu := Bool × ℕ × ℕ
def good (M A K x : ℕ) (w : Menu) : Prop :=
  if w.1 then
    let a := w.2.1
    let l := w.2.2
    a+l+1≤K ∧ 3*((2^l-1)/3)+1=2^l ∧
      (2^a*(2^l*x+(2^l-1)/3))%M=A
  else
    w.2.1+1≤K ∧ (2^w.2.1*(3*x+1))%M=(2*A)%M

instance (M A K x : ℕ) (w : Menu) : Decidable (good M A K x w) := by
  unfold good
  split <;> infer_instance

private def tab81_0 : List Menu := [
  (true,6,10), (true,6,8), (true,4,6), (false,16,0), (true,6,2), (true,6,6), (true,14,4), (true,2,2), (true,21,10),
  (true,4,4), (true,15,0), (false,6,0), (true,0,4), (false,14,0), (false,18,0), (true,4,10), (false,8,0), (true,6,0),
  (false,4,0), (false,2,0), (true,14,0), (true,6,4), (true,25,0), (false,0,0), (false,10,0), (true,14,2), (false,12,0),
  (true,21,2), (true,21,0), (true,2,0), (true,13,2), (true,4,14), (true,4,18), (true,21,8), (true,5,0), (true,0,0),
  (false,22,0), (true,4,2), (false,6,0), (true,18,4), (true,13,0), (false,18,0), (true,2,4), (false,8,0), (true,4,12),
  (false,4,0), (false,2,0), (true,21,4), (true,4,16), (true,0,2), (false,0,0), (false,10,0), (true,21,6), (false,12,0),
  (true,3,2), (true,3,0), (true,15,4), (false,16,0), (true,1,0), (true,1,4), (true,3,8), (true,4,8), (true,18,0),
  (true,15,2), (false,20,0), (false,6,0), (true,25,2), (false,14,0), (true,4,0), (true,5,2), (false,8,0), (true,2,6),
  (false,4,0), (false,2,0), (true,3,4), (true,1,2), (true,18,2), (false,0,0), (false,10,0), (true,3,6), (false,12,0)]
private theorem tab81_0_ok : ∀ j : Fin 81,
    good 81 35 32 (0+j.val) (tab81_0.getD j.val (false,0,0)) := by decide +kernel

private theorem covering81 (x : ℕ) (hx : x<81) :
    ∃ w : Menu, good 81 35 32 x w := by
  let j : Fin 81 := ⟨x%81, Nat.mod_lt _ (by decide)⟩
  have h := Nat.mod_add_div x 81
  change j.val+81*(x/81)=x at h

  have e : x=0+j.val := by omega
  rw [e]
  exact ⟨_,tab81_0_ok j⟩

private def tab729_0 : List Menu := [
  (true,16,14), (true,16,12), (true,7,36), (true,2,14), (true,51,14), (true,16,10), (true,27,10), (true,100,18), (true,43,6),
  (true,7,34), (true,80,0), (true,32,22), (true,68,14), (true,2,12), (true,4,28), (true,11,34), (true,100,0), (true,51,12),
  (true,27,22), (true,23,44), (true,17,12), (true,16,8), (true,45,14), (true,72,4), (true,4,20), (true,27,8), (true,3,12),
  (true,23,28), (true,1,32), (true,100,16), (true,24,2), (true,35,2), (true,8,16), (true,43,4), (true,70,0), (true,46,40),
  (true,3,22), (true,7,32), (true,7,18), (true,16,26), (false,25,0), (true,11,78), (true,13,4), (true,11,68), (true,69,12),
  (true,32,20), (true,68,18), (true,1,36), (true,69,16), (true,68,12), (true,57,0), (true,23,52), (true,35,14), (true,2,10),
  (true,4,50), (true,12,6), (true,59,12), (true,4,26), (true,4,42), (true,34,10), (true,68,8), (true,11,32), (true,70,22),
  (true,51,4), (true,46,12), (true,70,34), (true,69,34), (true,0,18), (true,69,0), (true,51,10), (true,11,14), (true,3,30),
  (true,22,14), (true,27,20), (true,46,34), (true,46,26), (true,51,32), (true,23,42), (true,10,2), (true,7,2), (true,7,24)]
private theorem tab729_0_ok : ∀ j : Fin 81,
    good 729 481 121 (0+j.val) (tab729_0.getD j.val (false,0,0)) := by decide +kernel

private def tab729_1 : List Menu := [
  (true,17,10), (true,42,24), (false,35,0), (true,42,2), (true,16,6), (true,59,24), (true,4,2), (true,4,36), (true,45,12),
  (true,1,16), (true,2,18), (true,23,48), (true,72,2), (true,59,2), (true,0,22), (false,39,0), (true,4,18), (true,2,28),
  (true,4,14), (true,8,36), (true,27,6), (true,17,4), (true,35,20), (false,11,0), (true,3,10), (true,25,2), (true,57,12),
  (true,35,10), (true,23,26), (true,33,6), (true,11,22), (false,43,0), (true,1,30), (true,23,34), (true,2,24), (false,5,0),
  (true,100,14), (false,31,0), (false,17,0), (true,0,2), (true,24,0), (true,5,6), (true,6,14), (true,2,6), (true,35,0),
  (true,69,40), (true,11,8), (true,69,24), (true,8,14), (true,11,2), (true,4,10), (true,35,34), (true,43,2), (true,28,4),
  (true,3,40), (true,68,0), (true,80,4), (true,3,16), (true,13,8), (true,4,46), (true,46,38), (true,1,20), (true,25,6),
  (true,5,10), (true,3,20), (true,25,18), (true,8,32), (true,100,6), (true,7,30), (true,5,16), (true,1,2), (true,34,4),
  (true,7,16), (true,25,14), (true,13,18), (true,12,2), (true,16,24), (true,11,60), (false,21,0), (false,1,0), (false,23,0)]
private theorem tab729_1_ok : ∀ j : Fin 81,
    good 729 481 121 (81+j.val) (tab729_1.getD j.val (false,0,0)) := by decide +kernel

private def tab729_2 : List Menu := [
  (true,51,22), (true,27,2), (true,23,12), (true,11,76), (true,42,18), (true,70,10), (true,42,32), (true,13,2), (true,8,28),
  (true,24,8), (true,59,8), (true,11,66), (false,9,0), (true,8,48), (true,6,4), (true,69,10), (true,20,6), (true,17,0),
  (true,3,4), (true,32,18), (true,16,16), (true,51,16), (true,43,8), (true,68,16), (true,100,2), (true,17,14), (true,4,22),
  (true,1,34), (true,8,18), (true,3,24), (false,27,0), (true,69,14), (true,69,18), (true,35,16), (true,59,14), (true,68,10),
  (true,46,14), (true,69,2), (true,22,16), (true,51,34), (true,7,26), (true,42,4), (true,4,38), (true,23,50), (false,41,0),
  (true,8,38), (false,13,0), (true,35,12), (false,45,0), (false,7,0), (true,0,4), (true,2,8), (true,69,26), (true,35,36),
  (true,68,2), (true,4,48), (true,5,12), (true,100,8), (true,34,6), (true,12,4), (false,3,0), (true,23,14), (true,42,34),
  (true,59,10), (true,6,6), (true,3,6), (true,43,10), (true,4,24), (false,29,0), (true,59,16), (true,22,18), (true,4,40),
  (false,15,0), (true,0,6), (true,68,4), (true,34,8), (true,42,36), (true,21,0), (true,22,20), (true,68,6), (true,23,0)]
private theorem tab729_2_ok : ∀ j : Fin 81,
    good 729 481 121 (162+j.val) (tab729_2.getD j.val (false,0,0)) := by decide +kernel

private def tab729_3 : List Menu := [
  (true,5,28), (true,5,26), (true,11,30), (true,32,32), (true,35,56), (true,5,24), (true,70,20), (true,34,0), (true,1,42),
  (true,11,28), (true,51,2), (true,21,6), (true,22,8), (true,32,30), (true,46,10), (true,8,8), (true,57,8), (true,35,54),
  (true,70,32), (true,45,20), (true,50,4), (true,5,22), (true,69,32), (true,7,12), (true,46,2), (true,70,18), (true,0,16),
  (true,45,4), (true,32,0), (true,67,0), (true,64,8), (true,11,38), (true,35,6), (true,1,40), (true,51,8), (true,7,6),
  (true,0,26), (true,11,26), (true,11,12), (true,25,10), (false,25,0), (true,51,0), (true,3,28), (true,8,42), (true,23,18),
  (true,21,4), (true,22,12), (true,32,4), (true,23,22), (true,22,6), (true,27,18), (true,45,28), (true,11,50), (true,32,28),
  (true,46,32), (true,13,14), (true,42,10), (true,46,8), (true,46,24), (true,6,22), (true,22,2), (true,8,6), (true,51,30),
  (true,35,46), (true,33,2), (true,57,6), (true,23,40), (true,20,12), (true,23,6), (true,35,52), (true,10,0), (true,0,34),
  (true,6,44), (true,70,30), (true,7,0), (true,33,16), (true,27,14), (true,45,18), (true,7,22), (true,4,54), (true,11,18)]
private theorem tab729_3_ok : ∀ j : Fin 81,
    good 729 481 121 (243+j.val) (tab729_3.getD j.val (false,0,0)) := by decide +kernel

private def tab729_4 : List Menu := [
  (true,50,2), (true,17,8), (false,35,0), (true,28,8), (true,5,20), (true,42,22), (true,16,20), (true,46,18), (true,69,30),
  (false,33,0), (true,32,36), (true,45,24), (true,7,10), (true,42,0), (true,20,16), (false,39,0), (true,46,0), (true,16,4),
  (true,16,32), (true,35,26), (true,70,16), (true,59,22), (true,11,56), (false,11,0), (true,0,14), (true,4,0), (true,27,30),
  (true,11,46), (true,45,2), (true,4,34), (true,10,8), (true,1,26), (false,47,0), (true,45,10), (true,16,0), (false,5,0),
  (true,57,22), (true,1,14), (false,17,0), (true,29,4), (true,64,6), (true,2,16), (true,100,20), (true,32,24), (true,11,36),
  (true,23,46), (true,72,6), (true,23,30), (true,35,4), (true,72,0), (true,16,28), (true,11,70), (true,1,38), (true,59,0),
  (true,12,8), (true,34,12), (true,51,6), (true,0,20), (true,3,32), (true,46,28), (true,7,4), (false,37,0), (true,4,4),
  (true,2,20), (true,0,24), (true,4,16), (true,35,22), (true,57,14), (true,11,24), (true,2,26), (false,19,0), (true,6,16),
  (true,11,10), (true,4,12), (true,3,42), (true,13,10), (true,25,8), (true,8,34), (true,1,4), (false,1,0), (false,23,0)]
private theorem tab729_4_ok : ∀ j : Fin 81,
    good 729 481 121 (324+j.val) (tab729_4.getD j.val (false,0,0)) := by decide +kernel

private def tab729_5 : List Menu := [
  (true,27,4), (true,70,12), (true,24,10), (true,8,50), (true,17,2), (true,51,18), (true,17,16), (true,3,26), (true,35,18),
  (true,69,4), (true,42,6), (true,8,40), (false,9,0), (true,35,38), (true,100,10), (true,23,16), (true,3,8), (true,59,18),
  (true,0,8), (true,21,2), (true,25,0), (true,35,58), (true,36,0), (true,22,10), (true,57,10), (true,50,6), (true,46,4),
  (true,32,2), (true,35,8), (true,0,28), (false,27,0), (true,23,20), (true,23,24), (true,11,52), (true,42,12), (true,22,4),
  (true,33,4), (true,23,8), (true,6,46), (true,27,16), (true,11,20), (true,28,10), (true,46,20), (true,45,26), (false,41,0),
  (true,35,28), (false,13,0), (true,11,48), (true,1,28), (false,7,0), (true,29,6), (true,32,26), (true,23,32), (true,11,72),
  (true,34,14), (true,46,30), (true,2,22), (true,57,16), (true,6,18), (true,13,12), (false,3,0), (true,24,12), (true,17,18),
  (true,42,8), (true,100,12), (true,0,10), (true,36,2), (true,46,6), (false,29,0), (true,42,14), (true,6,48), (true,46,22),
  (false,15,0), (true,20,0), (true,34,16), (true,6,20), (true,0,0), (true,36,4), (true,6,50), (true,22,0), (true,6,52)]
private theorem tab729_5_ok : ∀ j : Fin 81,
    good 729 481 121 (405+j.val) (tab729_5.getD j.val (false,0,0)) := by decide +kernel

private def tab729_6 : List Menu := [
  (true,2,38), (true,2,36), (true,8,4), (true,5,4), (true,70,6), (true,2,34), (true,51,28), (true,6,12), (true,32,10),
  (true,8,2), (true,35,44), (true,2,4), (true,6,38), (true,5,2), (true,33,0), (true,7,40), (true,27,26), (true,70,4),
  (true,57,4), (true,69,38), (true,42,28), (true,2,32), (true,23,38), (true,11,6), (true,25,22), (true,51,26), (true,20,10),
  (true,69,22), (false,49,0), (true,6,10), (true,23,4), (true,8,12), (true,11,42), (true,32,8), (true,35,50), (true,11,0),
  (true,20,20), (true,8,0), (true,72,10), (true,4,8), (true,1,8), (true,35,42), (true,0,32), (true,35,32), (true,24,16),
  (true,2,2), (true,6,42), (true,43,0), (true,24,20), (true,6,36), (true,70,28), (true,28,2), (true,8,24), (true,5,0),
  (true,9,4), (true,3,38), (true,31,0), (true,41,4), (true,33,14), (true,107,6), (true,6,32), (true,7,38), (true,27,12),
  (true,80,2), (true,4,30), (true,27,24), (true,45,16), (true,3,14), (true,24,4), (true,70,2), (true,7,20), (true,13,6),
  (true,68,20), (true,57,2), (true,4,52), (true,4,44), (true,70,24), (true,69,36), (true,11,16), (true,46,36), (true,10,4)]
private theorem tab729_6_ok : ∀ j : Fin 81,
    good 729 481 121 (486+j.val) (tab729_6.getD j.val (false,0,0)) := by decide +kernel

private def tab729_7 : List Menu := [
  (true,42,26), (true,50,0), (true,1,18), (true,59,4), (true,2,30), (true,17,6), (true,25,4), (true,33,8), (true,23,36),
  (false,33,0), (true,5,8), (true,37,0), (true,11,4), (true,28,6), (true,3,18), (true,1,22), (true,25,20), (true,5,18),
  (true,25,16), (true,11,62), (true,51,24), (true,42,20), (true,8,30), (false,11,0), (true,20,8), (true,16,18), (true,100,4),
  (true,8,20), (true,69,20), (true,46,16), (true,7,28), (false,43,0), (false,47,0), (true,69,28), (true,5,14), (false,5,0),
  (true,6,8), (false,31,0), (true,1,0), (true,42,38), (true,23,2), (true,32,34), (true,34,2), (true,21,8), (true,8,10),
  (true,45,22), (true,7,14), (true,45,6), (true,11,40), (true,7,8), (true,25,12), (true,8,44), (true,32,6), (true,45,30),
  (true,13,16), (true,6,24), (true,35,48), (true,20,14), (true,12,0), (true,9,0), (true,4,56), (false,37,0), (true,16,22),
  (true,32,38), (true,20,18), (true,16,34), (true,11,58), (true,6,0), (true,10,10), (true,16,2), (false,19,0), (true,107,0),
  (true,72,8), (true,16,30), (true,12,10), (true,3,34), (true,4,6), (true,35,24), (false,21,0), (false,1,0), (true,1,6)]
private theorem tab729_7_ok : ∀ j : Fin 81,
    good 729 481 121 (567+j.val) (tab729_7.getD j.val (false,0,0)) := by decide +kernel

private def tab729_8 : List Menu := [
  (true,70,14), (true,51,20), (true,69,6), (true,35,40), (true,59,20), (true,27,0), (true,50,8), (true,0,30), (true,11,54),
  (true,23,10), (true,28,12), (true,35,30), (false,9,0), (true,11,74), (true,57,18), (true,24,14), (true,0,12), (true,42,16),
  (true,20,2), (true,2,0), (true,2,40), (true,70,8), (true,32,12), (true,6,40), (true,27,28), (true,42,30), (true,41,0),
  (false,51,0), (true,11,44), (true,13,0), (true,1,10), (true,24,18), (true,45,0), (true,8,26), (true,31,2), (true,6,34),
  (true,4,32), (true,24,6), (true,68,22), (true,70,26), (true,10,6), (true,59,6), (true,33,10), (true,28,0), (true,1,24),
  (true,11,64), (false,13,0), (true,8,22), (false,45,0), (false,7,0), (true,3,0), (true,21,10), (true,45,8), (true,8,46),
  (true,6,26), (true,9,2), (true,32,40), (true,6,2), (true,107,2), (true,3,36), (false,3,0), (true,69,8), (true,29,0),
  (true,28,14), (true,57,20), (true,20,4), (true,32,14), (true,41,2), (true,1,12), (true,31,4), (true,64,0), (true,33,12),
  (false,15,0), (true,3,2), (true,6,28), (true,107,4), (true,29,2), (true,32,16), (true,64,2), (true,6,30), (true,64,4)]
private theorem tab729_8_ok : ∀ j : Fin 81,
    good 729 481 121 (648+j.val) (tab729_8.getD j.val (false,0,0)) := by decide +kernel

private theorem covering729 (x : ℕ) (hx : x<729) :
    ∃ w : Menu, good 729 481 121 x w := by
  let j : Fin 81 := ⟨x%81, Nat.mod_lt _ (by decide)⟩
  have h := Nat.mod_add_div x 81
  change j.val+81*(x/81)=x at h

  have hd : x/81<9 := by omega

  rcases (by omega : x/81=0 ∨ x/81=1 ∨ x/81=2 ∨ x/81=3 ∨ x/81=4 ∨ x/81=5 ∨ x/81=6 ∨ x/81=7 ∨ x/81=8) with h0|h1|h2|h3|h4|h5|h6|h7|h8

  · have e : x=0+j.val := by omega
    rw [e]
    exact ⟨_,tab729_0_ok j⟩

  · have e : x=81+j.val := by omega
    rw [e]
    exact ⟨_,tab729_1_ok j⟩

  · have e : x=162+j.val := by omega
    rw [e]
    exact ⟨_,tab729_2_ok j⟩

  · have e : x=243+j.val := by omega
    rw [e]
    exact ⟨_,tab729_3_ok j⟩

  · have e : x=324+j.val := by omega
    rw [e]
    exact ⟨_,tab729_4_ok j⟩

  · have e : x=405+j.val := by omega
    rw [e]
    exact ⟨_,tab729_5_ok j⟩

  · have e : x=486+j.val := by omega
    rw [e]
    exact ⟨_,tab729_6_ok j⟩

  · have e : x=567+j.val := by omega
    rw [e]
    exact ⟨_,tab729_7_ok j⟩

  · have e : x=648+j.val := by omega
    rw [e]
    exact ⟨_,tab729_8_ok j⟩


/-- Finite symbolic congruences, not observations of actual grades. -/
theorem covering (r : Bool) (x : ℕ) :
    ∃ w : Menu, good (3^s r) (A r) (cap r) (x%3^s r) w := by
  cases r
  · exact covering729 (x%729) (Nat.mod_lt _ (by decide))
  · exact covering81 (x%81) (Nat.mod_lt _ (by decide))

private theorem lift_good (M A K x : ℕ) (w : Menu)
    (h : good M A K (x%M) w) :
    good M A K x w := by
  have hm : x ≡ x%M [MOD M] := by
    unfold Nat.ModEq
    rw [Nat.mod_mod]
  cases hb : w.1
  · simp only [good,hb,Bool.false_eq_true,ite_false] at h ⊢
    obtain ⟨hk,hr⟩ := h
    refine ⟨hk,?_⟩
    have he := ((hm.mul_left 3).add_right 1).mul_left (2^w.2.1)
    exact he.trans hr
  · simp only [good,hb,ite_true] at h ⊢
    obtain ⟨hk,hp,hr⟩ := h
    refine ⟨hk,hp,?_⟩
    have he := ((hm.mul_left (2^w.2.2)).add_right ((2^w.2.2-1)/3)).mul_left (2^w.2.1)
    change _ % M = _ % M at he
    exact he.trans hr

/-- One adaptive terminal from any positive odd auxiliary input.
The price and contact are actual; no valuation constraint on its quotient. -/
theorem realize_good (r : Bool) (K x : ℕ) (w : Menu) (hx : 1<x) (ho : x%2=1)
    (hw : good (3^s r) (A r) K (x%3^s r) w) :
    ∃ k y : ℕ, k≤K ∧ x≤y ∧ y<2^K*x ∧
      y%3^s r=A r ∧ shortcutStep^[k] y=shortcutStep x := by
  let Z := shortcutStep x
  have hZ : 2*Z=3*x+1 := two_mul_shortcutStep_of_mod_two_eq_one ho
  have h := lift_good _ _ _ _ _ hw
  unfold good at h
  split at h
  · let a := w.2.1
    let l := w.2.2
    let c := (2^l-1)/3
    obtain ⟨hk,hc,hm⟩ := h
    change a+l+1≤K at hk
    change 3*c+1=2^l at hc
    let v := 2^l*x+c
    let y := 2^a*v
    have bal : 3*v+1=2^(l+1)*Z := calc
      _ = 2^l*(3*x)+ (3*c+1) := by dsimp [v];ring
      _ = 2^l*(3*x+1) := by rw [hc];ring
      _ = _ := by rw [←hZ,pow_succ];ring
    have hh := inverse_block v Z (l+1) (by omega) bal
    have hit : shortcutStep^[a+l+1] y=Z := by
      rw [show a+l+1=(l+1)+a by omega,iterate_add_apply]
      dsimp [y]
      rw [shortcutIterate_two_pow_mul]
      exact hh
    have oneL : 1≤(2:ℕ)^l := Nat.pow_pos (by decide)
    have oneA : 1≤(2:ℕ)^a := Nat.pow_pos (by decide)
    have xle : x≤2^l*x := by simpa only [one_mul] using Nat.mul_le_mul_right x oneL
    have yge : x≤y := by
      have hv : x≤v := by dsimp [v];omega
      have hy : v≤y := by simpa only [one_mul,y] using Nat.mul_le_mul_right v oneA
      exact hv.trans hy
    have pl : (2:ℕ)^l≤2^l*x := by
      simpa only [mul_one] using Nat.mul_le_mul_left (2^l) (by omega : 1≤x)
    have clt : c<2^l*x := by omega
    have vlt : v<2*(2^l*x) := by dsimp [v];omega
    have ylt : y<2^(a+l+1)*x := calc
      _ < 2^a*(2*(2^l*x)) := Nat.mul_lt_mul_of_pos_left vlt (by positivity)
      _ = _ := by rw [pow_succ,pow_add];ring
    have yp : (2:ℕ)^(a+l+1)≤2^K := Nat.pow_le_pow_right (by decide) hk
    exact ⟨a+l+1,y,hk,yge,ylt.trans_le (Nat.mul_le_mul_right x yp),hm,hit⟩
  · let e := w.2.1
    obtain ⟨hk,hm⟩ := h
    change e+1≤K at hk
    let y := 2^e*Z
    have hy : 2*y=2^e*(3*x+1) := by dsimp [y];rw [←hZ];ring
    have hmod : y%3^s r=A r := by
      change (2^e*(3*x+1))%3^s r=(2*A r)%3^s r at hm
      rw [←hy] at hm
      cases r <;> norm_num [s,A] at hm ⊢ <;> omega
    have hge : x≤Z := by omega
    have hlt : Z<2*x := by omega
    have oneE : 1≤(2:ℕ)^e := Nat.pow_pos (by decide)
    have yg : x≤y := hge.trans (by simpa only [one_mul,y] using Nat.mul_le_mul_right Z oneE)
    have yl : y<2^(e+1)*x := calc
      _ < 2^e*(2*x) := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
      _ = _ := by rw [pow_succ];ring
    have hp : (2:ℕ)^(e+1)≤2^K := Nat.pow_le_pow_right (by decide) hk
    exact ⟨e,y,by omega,yg,yl.trans_le (Nat.mul_le_mul_right x hp),hmod,shortcutIterate_two_pow_mul e Z⟩

/-- Uniform one-inverse menu on the complete abstract residue cover. -/
theorem attach_root (r : Bool) (x : ℕ) (hx : 1<x) (ho : x%2=1) :
    ∃ k y : ℕ, k≤cap r ∧ x≤y ∧ y<2^cap r*x ∧
      y%3^s r=A r ∧ shortcutStep^[k] y=shortcutStep x := by
  obtain ⟨w,hw⟩ := covering r x
  exact realize_good r (cap r) x w hx ho hw

/-- The complete positive exact-W1 attachment, with a uniform
small price overhead and short additional clock in either row. -/
theorem attach (r : Bool) (x J b : ℕ) (hx : 1<x) (ho : x%2=1)
    (hJ : 0<J) (hit : shortcutStep^[J] x=b) :
    ∃ z k : ℕ, k≤J+5+cap r ∧ 0<C r z ∧ C r z%576=row r ∧
      C r z%9=1 ∧ W (C r z)=81000*C r z ∧
      shortcutStep^[k] (C r z)=b ∧ x≤X r z ∧ X r z<2^cap r*x ∧
      x≤2*C r z ∧ C r z<2^(Eupper r+cap r)*x := by
  obtain ⟨k,y,hk,hge,hlt,hm,hroot⟩ := attach_root r x hx ho
  obtain ⟨z,zp,zres,zu,zfee,hpre,hX,hc⟩ := upper_attach r y hm
  have ht : shortcutStep^[J-1] (shortcutStep x)=b := by
    rw [show J=(J-1)+1 by omega,iterate_add_apply] at hit
    exact hit
  have final : shortcutStep^[J-1+k+6] (C r z)=b := by
    rw [iterate_add_apply,hpre,iterate_add_apply,hroot,ht]
  have cash : C r z<2^(Eupper r+cap r)*x := calc
    _ ≤ 2^Eupper r*y := hc
    _ < 2^Eupper r*(2^cap r*x) := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
    _ = _ := by rw [pow_add];ring
  refine ⟨z,J-1+k+6,by omega,zp,zres,zu,zfee,final,?_,?_,?_,cash⟩
  · simpa only [hX] using hge
  · simpa only [hX] using hlt
  · exact (by simpa only [hX] using hge : x≤X r z).trans (geom r z).2

#print axioms covering
#print axioms realize_good
#print axioms attach_root
#print axioms attach
end CollatzConjecture.WeightedCentreTerminalMenuNow
