import Mathlib

/-! Corrected finite signed cases in @konradburnik's E=11 replay
(n-d1a7e522d4). The dyadic checkpoint factor is 2^h. -/
namespace CollatzConjecture.TriplingMixedMergeShort

def budget : ℕ := 27*196609
def beta : ℕ := 9592

def entry (n v : ℕ) : Prop :=
  2^n*(v+1) ≡ 68*3^n [MOD 3^(n+5)]

instance (n v : ℕ) : Decidable (entry n v) := inferInstanceAs (Decidable (_ ≡ _ [MOD _]))

def inside (v h tail n : ℕ) : Prop :=
  11≤tail+n ∧ 4*2^h*2^n≤budget*3^n ∧ entry n (2^h*(beta+1)-v)

def missing (v h tail e : ℕ) : Prop :=
  11≤tail ∧ 0<e ∧ 4*2^h*3^e≤budget*2^e ∧
    2^h*3^e*(beta+1) ≡ (67+v)*2^e [MOD 243]

instance (v h t n : ℕ) : Decidable (inside v h t n) := by unfold inside; infer_instance
instance (v h t e : ℕ) : Decidable (missing v h t e) := by unfold missing; infer_instance

def nodeOK (v h tail : ℕ) : Bool :=
  (tail=0 || (List.range 11).all (fun n=>decide (¬inside v h tail n))) &&
  (tail<11 || (List.range 36).all (fun e=>decide (¬missing v h tail e)))

def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, v, h, t =>
    nodeOK v h t && (h≥26 || scan fuel (2*v) (h+1) 0) &&
      (v%3!=1 || scan fuel ((2*v+1)/3) h (t+1))

/-- A signed path starting with the mandatory opening double. The final
coordinate counts its trailing inverse-odd letters. -/
inductive Path : ℕ→ℕ→ℕ→Prop where
  | start : Path 2 1 0
  | double {v h t} (p : Path v h t) : Path (2*v) (h+1) 0
  | odd {v h t} (p : Path v h t) (ok : v%3=1) : Path ((2*v+1)/3) h (t+1)

set_option maxHeartbeats 0 in
private theorem root_certificate : scan 131 2 1 0=true := by decide +kernel

theorem scan_reachable {v h t : ℕ} (p : Path v h t) (stop : h≤26) :
    ∃ fuel, scan (fuel+1) v h t=true := by
  induction p with
  | start => exact ⟨130,root_certificate⟩
  | @double v h t p ih =>
    obtain ⟨f,ok⟩ := ih (by omega)
    simp only [scan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    have go := ok.1.2.resolve_left (by omega)
    cases f with
    | zero => simp [scan] at go
    | succ f => exact ⟨f,go⟩
  | @odd v h t p oh ih =>
    obtain ⟨f,ok⟩ := ih stop
    simp only [scan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    have go : scan f ((2*v+1)/3) h (t+1)=true := by simpa [oh] using ok.2
    cases f with
    | zero => simp [scan] at go
    | succ f => exact ⟨f,go⟩

private theorem local_checks {v h t : ℕ} (p : Path v h t) (lim : h≤26) :
    (∀ n<11, ¬inside v h t n) ∧ (∀ e<36, ¬missing v h t e) := by
  obtain ⟨f,ok⟩ := scan_reachable p lim
  simp only [scan,Bool.and_eq_true] at ok
  have cur : nodeOK v h t=true := ok.1.1
  simp only [nodeOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at cur
  constructor
  · intro n hn bad
    rcases cur.1 with empty|pass
    · obtain ⟨reach,_,_⟩ := bad; omega
    · exact pass n hn bad
  · intro e he bad
    rcases cur.2 with short|pass
    · obtain ⟨reach,_,_,_⟩ := bad; omega
    · exact pass e he bad

private theorem strict_mono_ratio {a b n k : ℕ} (le : n≤k) (fail : a*2^n<b*3^n) :
    a*2^k<b*3^k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,pow_add,←Nat.mul_assoc,←Nat.mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right fail (by positivity : 0<(2:ℕ)^l)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) l))

theorem inside_excluded {v h t n : ℕ} (p : Path v h t) (hn : n<11) : ¬inside v h t n := by
  intro bad
  have limit : h≤26 := by
    by_contra! big
    have pow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) big
    have slope := bad.2.1
    have fail : budget*3^n < 4*2^27*2^n := by
      by_contra! no
      have ex := Nat.mul_le_mul no (Nat.pow_le_pow_left (by decide : 2≤3) (10-n))
      have ideal : 4*2^27*2^10≤budget*3^10 := by
        rw [show 10=n+(10-n) by omega,pow_add 2 n,pow_add 3 n]
        simpa only [Nat.mul_assoc] using ex
      revert ideal; decide
    have minle : 4*2^27*2^n ≤ 4*2^h*2^n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pow)
    omega
  exact (local_checks p limit).1 n hn bad

theorem missing_excluded {v h t e : ℕ} (p : Path v h t) : ¬missing v h t e := by
  intro bad
  have cost := bad.2.2.1
  have p23 := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) e
  have small : 4*2^h≤budget := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left (4*2^h) p23).trans cost) (by positivity : 0<(2:ℕ)^e)
  have hl : h≤26 := by
    by_contra! hg
    have f := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hg
    norm_num [budget] at f small
    omega
  have el : e<36 := by
    by_contra! eg
    have fail := strict_mono_ratio eg (by decide : budget*2^36<4*3^36)
    have pw : 1≤(2:ℕ)^h := Nat.one_le_pow _ _ (by decide)
    have lo : 4*3^e≤4*2^h*3^e := Nat.mul_le_mul_right _ (by omega)
    omega
  exact (local_checks p hl).2 e el bad

theorem pure_short {n : ℕ} (hn : n<11) : ¬entry n beta := by
  interval_cases n <;> decide

#print axioms inside_excluded
#print axioms missing_excluded
#print axioms pure_short
end CollatzConjecture.TriplingMixedMergeShort
