import Mathlib
import Collatz.Community.Ledger.ThreePeriodicCuts
import Collatz.Community.Ledger.RepeatedWordJunction

/-! A relative denominator estimate for three repeated stretches in the least period of a positive Syracuse orbit. -/


namespace CollatzConjecture.ThreeStretchWords

def P (u : List ℕ) : ℕ := 3^u.length
def Q (u : List ℕ) : ℕ := 2^u.sum
def C (u : List ℕ) : ℕ := wordNumerator u
def M (u : List ℕ) : ℕ := max (P u) (Q u)
def L (u : List ℕ) : ℕ := 2^(u.sum-u.length)*P u

theorem P_le_L (u : List ℕ) : P u ≤ L u := by
  unfold L
  simpa using Nat.mul_le_mul_right (P u) (Nat.one_le_pow _ _ (by decide))

private theorem length_le_word_sum (u : List ℕ) (hu : ∀ a ∈ u, 0 < a) :
    u.length ≤ u.sum := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have ha := hu a (by simp)
    have ht := ih (fun e he => hu e (by simp [he]))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem C_add_Q_le_L (u : List ℕ) (hu : ∀ a ∈ u, 0 < a) : C u + Q u ≤ L u := by
  induction u with
  | nil => simp [C, Q, L, P, wordNumerator]
  | cons a u ih =>
    have ha := hu a (by simp)
    have ht : ∀ e ∈ u, 0 < e := fun e he => hu e (by simp [he])
    have hs := length_le_word_sum u ht
    have hpow : (2:ℕ)^a = 2^(a-1)*2 := by
      have h : a-1+1=a := by omega
      rw [← pow_succ, h]
    have hL : L (a::u) = 3*2^(a-1)*L u := by
      simp only [L, P, List.sum_cons, List.length_cons]
      rw [show a+u.sum-(u.length+1)=(a-1)+(u.sum-u.length) by omega, pow_add, pow_succ]
      ring
    have hz : 1 ≤ (2:ℕ)^(a-1) := Nat.one_le_pow _ _ (by decide)
    have hp : P u ≤ 2^(a-1)*L u := (P_le_L u).trans (by simpa using Nat.mul_le_mul_right (L u) hz)
    change 3^u.length + 2^a*wordNumerator u + 2^(a+u.sum) ≤ _
    rw [pow_add, hL]
    change P u + 2^a*C u + 2^a*Q u ≤ _
    calc
      _ = P u + 2^a*(C u+Q u) := by ring
      _ ≤ 2^(a-1)*L u + 2^a*L u := Nat.add_le_add hp (Nat.mul_le_mul_left _ (ih ht))
      _ = _ := by rw [hpow]; ring

theorem Q_le_L (u : List ℕ) (hu : ∀ a ∈ u, 0 < a) : Q u ≤ L u := by
  have := C_add_Q_le_L u hu
  omega

theorem C_le_L (u : List ℕ) (hu : ∀ a ∈ u, 0 < a) : C u ≤ L u := by
  have := C_add_Q_le_L u hu
  omega
end CollatzConjecture.ThreeStretchWords
namespace CollatzConjecture.ThreeStretchWords
open TwoBlockWords

def cutU (i j t : List ℕ) (m n : ℕ) : ℕ :=
  P t ^ n * M j ^ (m-1) * L i * L j

def cutV (i j t : List ℕ) (m n : ℕ) : ℕ :=
  Q j ^ m * M t ^ (n-1) * L i * L t

private def bounded (u : List ℕ) : Prop := M u ≤ L u ∧ C u ≤ L u
private def K (i a : List ℕ) := (crossTerm i a).natAbs

private theorem p_le_m (a : List ℕ) : P a ≤ M a := le_max_left _ _
private theorem q_le_m (a : List ℕ) : Q a ≤ M a := le_max_right _ _

private theorem D_le_M (a : List ℕ) : (cycleDenominator a).natAbs ≤ M a := by
  have h : |(Q a : ℤ) - (P a : ℤ)| ≤ (M a : ℤ) :=
    abs_sub_le_of_nonneg_of_le (by positivity) (by exact_mod_cast q_le_m a)
      (by positivity) (by exact_mod_cast p_le_m a)
  have ht : (cycleDenominator a).natAbs ≤ M a := by
    apply (Int.ofNat_le).mp
    rw [Int.natCast_natAbs]
    simpa [cycleDenominator, Q, P] using h
  exact ht

private theorem K_le (i u : List ℕ) (hi : bounded i) (hu : bounded u) :
    K i u ≤ 2 * L i * L u := by
  calc
    K i u ≤ C i * (cycleDenominator u).natAbs + C u * (cycleDenominator i).natAbs := by
      simpa [K, crossTerm, C, Int.natAbs_mul] using
        Int.natAbs_sub_le ((wordNumerator i : ℤ) * cycleDenominator u)
          ((wordNumerator u : ℤ) * cycleDenominator i)
    _ ≤ L i * L u + L u * L i :=
      Nat.add_le_add (Nat.mul_le_mul hi.2 ((D_le_M u).trans hu.1))
        (Nat.mul_le_mul hu.2 ((D_le_M i).trans hi.1))
    _ = _ := by ring

private theorem Ppow (u : List ℕ) (m : ℕ) : P (blockPow u m) = P u ^ m := by
  simp [P, length_blockPow, pow_mul']
private theorem Qpow (u : List ℕ) (m : ℕ) : Q (blockPow u m) = Q u ^ m := by
  simp [Q, sum_blockPow, pow_mul']
private theorem Qappend (u v : List ℕ) : Q (u ++ v) = Q u * Q v := by
  simp [Q, pow_add]

private theorem Kappend (i u v : List ℕ) :
    K i (u ++ v) ≤ P v * K i u + Q u * K i v := by
  unfold K
  rw [crossTerm_append_right]
  have h := Int.natAbs_add_le ((P v : ℤ) * crossTerm i u) ((Q u : ℤ) * crossTerm i v)
  simpa [P,Q,Int.natAbs_mul] using h

private theorem Kpow_succ (i u : List ℕ) (m : ℕ) :
    K i (blockPow u (m+1)) ≤ (m+1) * M u ^ m * K i u := by
  induction m with
  | zero => simp [blockPow]
  | succ m ih =>
    calc
      K i (blockPow u ((m+1)+1)) ≤
          P u ^ (m+1) * K i u + Q u * K i (blockPow u (m+1)) := by
        rw [show blockPow u ((m+1)+1) = u ++ blockPow u (m+1) from rfl]
        simpa only [Ppow] using Kappend i u (blockPow u (m+1))
      _ ≤ M u ^ (m+1) * K i u + M u * ((m+1) * M u ^ m * K i u) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (p_le_m u) _))
          (Nat.mul_le_mul (q_le_m u) ih)
      _ = _ := by ring

/-- Five terms in time order, before bounding the gap multipliers. -/
private theorem Kfive (i a b c d e : List ℕ) :
    K i ((((a ++ b) ++ c) ++ d) ++ e) ≤
      P e * (P d * (P c * (P b * K i a + Q a * K i b) + (Q a * Q b) * K i c) +
        (Q a * Q b * Q c) * K i d) + (Q a * Q b * Q c * Q d) * K i e := by
  have f := Kappend i a b
  have g := Kappend i (a++b) c
  have h := Kappend i ((a++b)++c) d
  have j := Kappend i (((a++b)++c)++d) e
  simp only [Qappend] at g h j
  exact j.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (h.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (g.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ f) _))) _))) _)

private theorem Kfive_bound (i j t a b c : List ℕ) (m n : ℕ)
    (hi : bounded i) (hj : bounded j) (ht : bounded t)
    (ha : bounded a) (hb : bounded b) (hc : bounded c) :
    K i ((((a ++ blockPow j (m+1)) ++ b) ++ blockPow t (n+1)) ++ c) ≤
      2 * (3 + (m+1) + (n+1)) * (L a * L b * L c) *
        max (cutU i j t (m+1) (n+1)) (cutV i j t (m+1) (n+1)) := by
  let U := cutU i j t (m+1) (n+1)
  let V := cutV i j t (m+1) (n+1)
  let Z := max U V
  let G := L a * L b * L c
  have hA := K_le i a hi ha
  have hB := K_le i b hi hb
  have hC := K_le i c hi hc
  have hJ := (Kpow_succ i j m).trans (Nat.mul_le_mul_left _ (K_le i j hi hj))
  have hT := (Kpow_succ i t n).trans (Nat.mul_le_mul_left _ (K_le i t hi ht))
  have pc := (p_le_m c).trans hc.1
  have pb := (p_le_m b).trans hb.1
  have qa := (q_le_m a).trans ha.1
  have qb := (q_le_m b).trans hb.1
  have hu (s : ℕ) (hs : s ≤ M j) :
      P t^(n+1) * s^(m+1) * L i ≤ Z := by
    apply le_trans _ (le_max_left U V)
    calc
      _ ≤ P t^(n+1) * M j^(m+1) * L i := by gcongr
      _ = P t^(n+1) * M j^m * L i * M j := by ring
      _ ≤ U := by simpa [U,cutU] using (Nat.mul_le_mul_left (P t^(n+1) * M j^m * L i) hj.1)
  have hv : Q j^(m+1) * Q t^(n+1) * L i ≤ Z := by
    apply le_trans _ (le_max_right U V)
    calc
      _ ≤ Q j^(m+1) * M t^(n+1) * L i := by gcongr; exact q_le_m t
      _ = Q j^(m+1) * M t^n * L i * M t := by ring
      _ ≤ V := by simpa [V,cutV] using (Nat.mul_le_mul_left (Q j^(m+1) * M t^n * L i) ht.1)
  have base := Kfive i a (blockPow j (m+1)) b (blockPow t (n+1)) c
  simp only [Ppow,Qpow] at base
  calc
    _ ≤ _ := base
    _ ≤ L c * (P t^(n+1) * (L b * (P j^(m+1) * (2*L i*L a) +
          L a * (((m+1) * M j^m) * (2*L i*L j))) +
          (L a * Q j^(m+1)) * (2*L i*L b)) +
          (L a * Q j^(m+1) * L b) * (((n+1)*M t^n)*(2*L i*L t))) +
          (L a * Q j^(m+1) * L b * Q t^(n+1)) * (2*L i*L c) := by
      gcongr
    _ = 2 * G * ((P t^(n+1) * P j^(m+1) * L i) + (m+1)*U +
          (P t^(n+1) * Q j^(m+1) * L i) + (n+1)*V +
          (Q j^(m+1) * Q t^(n+1) * L i)) := by
      simp only [G,U,V,cutU,cutV,Nat.add_sub_cancel]
      ring
    _ ≤ 2 * G * (Z + (m+1)*Z + Z + (n+1)*Z + Z) := by
      have hzU : U ≤ Z := le_max_left _ _
      have hzV : V ≤ Z := le_max_right _ _
      have h0 := hu (P j) (p_le_m j)
      have h2 := hu (Q j) (q_le_m j)
      gcongr
    _ = _ := by change _ = 2 * (3 + (m+1) + (n+1)) * G * Z; ring

/-- Absolute determinant at one boundary of three repeating stretches, with three
arbitrary positive-letter gaps (including the empty word). -/
theorem one_cut_bound (i j t a b c : List ℕ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hi : ∀ x ∈ i, 0 < x) (hj : ∀ x ∈ j, 0 < x) (ht : ∀ x ∈ t, 0 < x)
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ x ∈ b, 0 < x) (hc : ∀ x ∈ c, 0 < x) :
    (crossTerm i (a ++ blockPow j m ++ b ++ blockPow t n ++ c)).natAbs ≤
      2 * (3+m+n) * (L a * L b * L c) * max (cutU i j t m n) (cutV i j t m n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have good (w : List ℕ) (hw : ∀ x ∈ w, 0 < x) : bounded w :=
    ⟨max_le (P_le_L w) (Q_le_L w hw), C_le_L w hw⟩
  simpa only [List.append_assoc,K] using Kfive_bound i j t a b c m n
    (good i hi) (good j hj) (good t ht) (good a ha) (good b hb) (good c hc)

end CollatzConjecture.ThreeStretchWords

namespace CollatzConjecture.ThreeStretchWords
open TwoBlockWords

/-- The six pieces in time order; the closing gap is allowed to be empty. -/
def periodWord (u v w a b c : List ℕ) (m n h : ℕ) : List ℕ :=
  blockPow u m ++ a ++ blockPow v n ++ b ++ blockPow w h ++ c

theorem positive_word_length_le_sum (u : List ℕ) (hu : ∀ e ∈ u, 0 < e) :
    u.length ≤ u.sum := length_le_word_sum u hu

theorem mem_blockPow_iff {u : List ℕ} {m e : ℕ} (hm : 0 < m) :
    e ∈ blockPow u m ↔ e ∈ u := by
  cases m with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp [blockPow]
    | succ n ih =>
      rw [show blockPow u (n+1+1) = u ++ blockPow u (n+1) by rfl,
        List.mem_append, ih (by omega), or_self]

theorem positive_of_mem_blockPow (u : List ℕ) (m : ℕ) (hm : 0 < m)
    (hu : ∀ e ∈ blockPow u m, 0 < e) : ∀ e ∈ u, 0 < e :=
  fun e he => hu e ((mem_blockPow_iff hm).2 he)

theorem periodWord_positive_iff (u v w a b c : List ℕ) (m n h : ℕ)
    (hm : 0 < m) (hn : 0 < n) (hh : 0 < h) :
    (∀ e ∈ periodWord u v w a b c m n h, 0 < e) ↔
      (∀ e ∈ u, 0 < e) ∧ (∀ e ∈ v, 0 < e) ∧ (∀ e ∈ w, 0 < e) ∧
      (∀ e ∈ a, 0 < e) ∧ (∀ e ∈ b, 0 < e) ∧ (∀ e ∈ c, 0 < e) := by
  simp only [periodWord, List.mem_append, mem_blockPow_iff hm, mem_blockPow_iff hn,
    mem_blockPow_iff hh]
  grind

theorem periodWord_sum (u v w a b c : List ℕ) (m n h : ℕ) :
    (periodWord u v w a b c m n h).sum =
      m*u.sum + n*v.sum + h*w.sum + a.sum + b.sum + c.sum := by
  simp only [periodWord,List.sum_append,sum_blockPow]
  omega

theorem periodWord_length (u v w a b c : List ℕ) (m n h : ℕ) :
    (periodWord u v w a b c m n h).length =
      m*u.length + n*v.length + h*w.length + a.length + b.length + c.length := by
  simp only [periodWord,List.length_append,length_blockPow]
  omega

/-- A nonempty positive template accounts for at least one halving per copy. -/
theorem periodWord_budget (u v w a b c : List ℕ) (m n h : ℕ)
    (hm : 0 < m) (hn : 0 < n) (hh : 0 < h)
    (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ [])
    (hp : ∀ e ∈ periodWord u v w a b c m n h, 0 < e) :
    let A := (periodWord u v w a b c m n h).sum
    u.length ≤ u.sum ∧ v.length ≤ v.sum ∧ w.length ≤ w.sum ∧
      m+n+h ≤ A ∧ m ≤ A ∧ n ≤ A ∧ h ≤ A := by
  obtain ⟨pu,pv,pw,_,_,_⟩ := (periodWord_positive_iff u v w a b c m n h hm hn hh).mp hp
  have lu := positive_word_length_le_sum u pu
  have lv := positive_word_length_le_sum v pv
  have lw := positive_word_length_le_sum w pw
  have su : 1 ≤ u.sum := lt_of_lt_of_le (List.length_pos_iff.mpr hu) lu
  have sv : 1 ≤ v.sum := lt_of_lt_of_le (List.length_pos_iff.mpr hv) lv
  have sw : 1 ≤ w.sum := lt_of_lt_of_le (List.length_pos_iff.mpr hw) lw
  have bu : m ≤ m*u.sum := by simpa using Nat.mul_le_mul_left m su
  have bv : n ≤ n*v.sum := by simpa using Nat.mul_le_mul_left n sv
  have bw : h ≤ h*w.sum := by simpa using Nat.mul_le_mul_left h sw
  dsimp only
  rw [periodWord_sum]
  omega

end CollatzConjecture.ThreeStretchWords


namespace CollatzConjecture.ThreeStretchPhysical
open TwoBlockWords Function

/-- The exact odd-to-odd Syracuse map and its observed valuations. -/
def oddGap (x : ℕ) := (3*x+1).factorization 2
def oddStep (x : ℕ) := (3*x+1) / 2^(oddGap x)
def oddWord (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => oddGap x :: oddWord (oddStep x) n

theorem oddWord_affine (x n : ℕ) : AffineWord (oddWord x n) x (oddStep^[n] x) := by
  induction n generalizing x with
  | zero => exact .nil x
  | succ n ih =>
    rw [iterate_succ_apply]
    exact .cons (Nat.ordProj_mul_ordCompl_eq_self (3*x+1) 2) (ih (oddStep x))

theorem oddWord_length (x n : ℕ) : (oddWord x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [oddWord, ih]

theorem oddWord_take (x n k : ℕ) (hn : n ≤ k) : (oddWord x k).take n = oddWord x n := by
  induction n generalizing x k with
  | zero => simp [oddWord]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [oddWord, ih _ k (by omega)]

/-- Algebraic bridge. Physical closure gives the positive denominator and integrality;
the observed first copy that ends away from its source gives nonvanishing. -/
theorem affine_cut (u W : List ℕ) (m x y : ℕ)
    (hu : AffineWord u x y) (hmove : y ≠ x)
    (hw : blockPow u m ++ W ≠ [])
    (hcycle : AffineWord (blockPow u m ++ W) x x) :
    0 < cycleDenominator (blockPow u m ++ W) ∧
    (cycleRoot (blockPow u m ++ W)).den = 1 ∧
    crossTerm u W ≠ 0 ∧
    cycleDenominator (blockPow u m ++ W) ∣ crossTerm u W ∧
    cycleDenominator (blockPow u m ++ W) ≤ |crossTerm u W| := by
  let v := blockPow u m ++ W
  have hd : 0 < cycleDenominator v := cycleDenominator_pos_of_affineWord hw hcycle
  have hi : (cycleRoot v).den = 1 := by rw [cycleRoot_of_affineWord hw hcycle]; simp
  have hdiv := dvd_crossTerm_of_integral_repeat_suffix u W m hd hi
  have hne : crossTerm u W ≠ 0 := by
    intro hz
    have hfull : (2:ℤ)^v.sum*x=(3:ℤ)^v.length*x+wordNumerator v := by
      exact_mod_cast affineWord_formula hcycle
    have hf : (wordNumerator v:ℤ)=cycleDenominator v*x := by
      unfold cycleDenominator
      linear_combination -hfull
    have hid := repeat_suffix_cross_identity u W m
    change cycleDenominator u*(wordNumerator v:ℤ) -
        (wordNumerator u:ℤ)*cycleDenominator v = _ at hid
    rw [hf, hz, mul_zero, neg_zero] at hid
    have hprod : cycleDenominator v*(cycleDenominator u*x-wordNumerator u)=0 := by
      linear_combination hid
    have hfix := (mul_eq_zero.mp hprod).resolve_left hd.ne'
    have hprefix : (2:ℤ)^u.sum*y=(3:ℤ)^u.length*x+wordNumerator u := by
      exact_mod_cast affineWord_formula hu
    have hxy : (2:ℤ)^u.sum*((y:ℤ)-x)=0 := by
      unfold cycleDenominator at hfix
      linear_combination hprefix - hfix
    have hxy' := (mul_eq_zero.mp hxy).resolve_left (by positivity)
    exact hmove (by exact_mod_cast sub_eq_zero.mp hxy')
  exact ⟨hd, hi, hne, hdiv, Int.le_of_dvd (abs_pos.mpr hne) (by simpa using hdiv)⟩

/-- At any cyclic cut of an actual least-period orbit, the only word data needed
are the observed factorization and a nonempty template repeated at least twice. -/
theorem physical_cut_at_any_offset (x k offset m : ℕ) (u W : List ℕ)
    (hperiod : minimalPeriod oddStep x = k) (hm : 2 ≤ m) (hu : u ≠ [])
    (hword : oddWord (oddStep^[offset] x) k = blockPow u m ++ W) :
    0 < cycleDenominator (blockPow u m ++ W) ∧
    (cycleRoot (blockPow u m ++ W)).den = 1 ∧
    crossTerm u W ≠ 0 ∧
    cycleDenominator (blockPow u m ++ W) ∣ crossTerm u W ∧
    cycleDenominator (blockPow u m ++ W) ≤ |crossTerm u W| := by
  let z := oddStep^[offset] x
  have hl : 0 < u.length := List.length_pos_iff.mpr hu
  have hk : k=m*u.length+W.length := by
    simpa [oddWord_length, length_blockPow] using congrArg List.length hword
  have htwice := Nat.mul_le_mul_right u.length hm
  have hlt : u.length < k := by omega
  have hx : x ∈ periodicPts oddStep := minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
  have hper : minimalPeriod oddStep z = k := (minimalPeriod_apply_iterate hx offset).trans hperiod
  have hclosed : oddStep^[k] z = z := hper ▸ isPeriodicPt_minimalPeriod oddStep z
  have hmove : oddStep^[u.length] z ≠ z := by
    intro hs
    have hr : IsPeriodicPt oddStep u.length z := hs
    have hle := hr.minimalPeriod_le hl
    omega
  have hfirst : oddWord z u.length = u := by
    rw [← oddWord_take z u.length k hlt.le, hword]
    cases m with
    | zero => omega
    | succ m => simp only [blockPow, List.append_assoc, List.take_left]
  have hfull := oddWord_affine z k
  rw [hclosed, hword] at hfull
  have hproper := oddWord_affine z u.length
  rw [hfirst] at hproper
  apply affine_cut u W m z _ hproper hmove _ hfull
  intro hnil
  have he := congrArg List.length hnil
  simp only [List.length_append, length_blockPow, List.length_nil] at he
  omega

/-- Concatenating complete observed words respects physical time. -/
theorem oddWord_add (x a b : ℕ) : oddWord x (a+b) =
    oddWord x a ++ oddWord (oddStep^[a] x) b := by
  induction a generalizing x with
  | zero => simp [oddWord]
  | succ a ih =>
    simp only [Nat.succ_add, oddWord, List.cons_append, iterate_succ_apply, ih]

/-- An observed closed word split as A++B is observed as B++A at the cut. -/
theorem oddWord_at_cut (x k : ℕ) (A B : List ℕ) (hclose : oddStep^[k] x = x)
    (hw : oddWord x k = A ++ B) : oddWord (oddStep^[A.length] x) k = B ++ A := by
  have hk : k = A.length + B.length := by
    simpa [oddWord_length] using congrArg List.length hw
  have hsplit := hw
  rw [hk, oddWord_add] at hsplit
  have ha := List.append_inj_left hsplit (oddWord_length _ _)
  have hb := List.append_inj_right hsplit (oddWord_length _ _)
  have hret : oddStep^[B.length] (oddStep^[A.length] x) = x := by
    rw [← iterate_add_apply, Nat.add_comm, ← hk, hclose]
  rw [hk, Nat.add_comm, oddWord_add, hret, ha, hb]

/-- A single observed factorization at the original starting point suffices for any
cyclic rephasing of that factorization. -/
theorem physical_cut_of_cyclic_split (x k m : ℕ) (A B u W : List ℕ)
    (hperiod : minimalPeriod oddStep x = k) (hm : 2 ≤ m) (hu : u ≠ [])
    (hw : oddWord x k = A ++ B) (hcut : B ++ A = blockPow u m ++ W) :
    0 < cycleDenominator (blockPow u m ++ W) ∧
    (cycleRoot (blockPow u m ++ W)).den = 1 ∧
    crossTerm u W ≠ 0 ∧
    cycleDenominator (blockPow u m ++ W) ∣ crossTerm u W ∧
    cycleDenominator (blockPow u m ++ W) ≤ |crossTerm u W| := by
  have hclose : oddStep^[k] x = x := hperiod ▸ isPeriodicPt_minimalPeriod oddStep x
  exact physical_cut_at_any_offset x k A.length m u W hperiod hm hu
    ((oddWord_at_cut x k A B hclose hw).trans hcut)

/-- The odd part of 3x+1 is odd even if the supplied input is even. -/
theorem oddStep_odd (x : ℕ) : Odd (oddStep x) := by
  have h : ¬ 2 ∣ oddStep x := Nat.not_dvd_ordCompl Nat.prime_two (by omega : 3*x+1 ≠ 0)
  rw [Nat.odd_iff]
  omega

theorem oddStep_iterate_odd (x n : ℕ) (hx : Odd x) : Odd (oddStep^[n] x) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ_apply]
    exact ih (oddStep x) (oddStep_odd x)

/-- Every actual gap read from an odd start is positive. -/
theorem oddWord_positive (x n : ℕ) (hx : Odd x) : ∀ a ∈ oddWord x n, 0 < a := by
  induction n generalizing x with
  | zero => simp [oddWord]
  | succ n ih =>
    have hgap : 0 < oddGap x := by
      apply Nat.prime_two.factorization_pos_of_dvd (by omega)
      rcases hx with ⟨w, hw⟩
      omega
    simpa [oddWord] using And.intro hgap (ih (oddStep x) (oddStep_odd x))

private theorem physical_cut_original_denominator (x k m : ℕ) (A B u W : List ℕ)
    (hp : minimalPeriod oddStep x = k) (hm : 2 ≤ m) (hu : u ≠ [])
    (hw : oddWord x k = A ++ B) (hcut : B ++ A = blockPow u m ++ W) :
    0 < cycleDenominator (oddWord x k) ∧ cycleDenominator (oddWord x k) ≤ |crossTerm u W| := by
  have h := physical_cut_of_cyclic_split x k m A B u W hp hm hu hw hcut
  have he : cycleDenominator (oddWord x k) = cycleDenominator (blockPow u m ++ W) := by
    rw [hw, ← hcut]
    simp [cycleDenominator, Nat.add_comm]
  rw [he]
  exact ⟨h.1, h.2.2.2.2⟩

/-- All three cuts in the same observed least-period word use its original denominator. -/
theorem physical_three_rotated_bounds (x k m n h : ℕ) (u v w a b c : List ℕ)
    (_hx : Odd x) (hp : minimalPeriod oddStep x = k)
    (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ [])
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hh : 3 ≤ h)
    (hword : oddWord x k = blockPow u m ++ a ++ blockPow v n ++ b ++ blockPow w h ++ c) :
    let D := cycleDenominator (oddWord x k)
    let W0 := a ++ blockPow v n ++ b ++ blockPow w h ++ c
    let W1 := b ++ blockPow w h ++ c ++ blockPow u m ++ a
    let W2 := c ++ blockPow u m ++ a ++ blockPow v n ++ b
    0 < D ∧ D ≤ |crossTerm u W0| ∧ D ≤ |crossTerm v W1| ∧ D ≤ |crossTerm w W2| := by
  let U := blockPow u m
  let V := blockPow v n
  let Z := blockPow w h
  have H0 := physical_cut_original_denominator x k m [] (U++a++V++b++Z++c) u
    (a++V++b++Z++c) hp (by omega) hu (by simpa [U,V,Z] using hword)
    (by simp [U,List.append_assoc])
  have H1 := physical_cut_original_denominator x k n (U++a) (V++b++Z++c) v
    (b++Z++c++U++a) hp (by omega) hv (by simpa [U,V,Z,List.append_assoc] using hword)
    (by simp [V,List.append_assoc])
  have H2 := physical_cut_original_denominator x k h (U++a++V++b) (Z++c) w
    (c++U++a++V++b) hp (by omega) hw (by simpa [U,V,Z,List.append_assoc] using hword)
    (by simp [Z,List.append_assoc])
  exact ⟨H0.1, H0.2, H1.2, H2.2⟩

end CollatzConjecture.ThreeStretchPhysical




namespace CollatzConjecture.ThreePeriodicCuts

/-- The number of odd departures, total halvings, and number of copies in one stretch. -/
structure TemplateScale where
  r : ℕ
  B : ℕ
  m : ℕ
  length_le_sum : r ≤ B
  three_le_copies : 3 ≤ m

namespace TemplateScale

noncomputable def P (u : TemplateScale) : ℝ := 3 ^ u.r
noncomputable def Q (u : TemplateScale) : ℝ := 2 ^ u.B
noncomputable def M (u : TemplateScale) : ℝ := max u.P u.Q
noncomputable def L (u : TemplateScale) : ℝ := 2 ^ (u.B - u.r) * 3 ^ u.r

/-- The upper and lower terms before multiplying by the common gap factor. -/
noncomputable def upperTerm (i j t : TemplateScale) : ℝ :=
  t.P ^ t.m * j.M ^ j.m * i.L * j.L / j.M

noncomputable def lowerTerm (i j t : TemplateScale) : ℝ :=
  j.Q ^ j.m * t.M ^ t.m * i.L * t.L / t.M

noncomputable def cutFactor (i j t : TemplateScale) : ℝ := max (upperTerm i j t) (lowerTerm i j t)

private noncomputable def mass (A x : ℝ) : ℝ := Real.logb 2 x / A
private noncomputable def p (A : ℝ) (u : TemplateScale) : ℝ := u.m * mass A u.P
private noncomputable def q (A : ℝ) (u : TemplateScale) : ℝ := u.m * mass A u.Q

private theorem one_le_P (u : TemplateScale) : 1 ≤ u.P := one_le_pow₀ (by norm_num)
private theorem one_le_Q (u : TemplateScale) : 1 ≤ u.Q := one_le_pow₀ (by norm_num)
private theorem one_le_M (u : TemplateScale) : 1 ≤ u.M :=
  (one_le_P u).trans (le_max_left _ _)

private theorem cancel_last_power {x : ℝ} {m : ℕ} (hx : 0 < x) (hm : 1 ≤ m) (lead u v : ℝ) :
    lead * x^m * u * v / x = lead * x^(m-1) * u * v := by
  have hp : x^(m-1) * x = x^m := by rw [← pow_succ, Nat.sub_add_cancel hm]
  apply (div_eq_iff hx.ne').2
  rw [← hp]
  ring

/-- Division-free factors in the order produced by the integer boundary estimate. -/
theorem cutFactor_eq_pred (i j t : TemplateScale) :
    cutFactor i j t =
      max (t.P ^ t.m * j.M ^ (j.m - 1) * i.L * j.L)
          (j.Q ^ j.m * t.M ^ (t.m - 1) * i.L * t.L) := by
  unfold cutFactor upperTerm lowerTerm
  rw [cancel_last_power (m := j.m) (lt_of_lt_of_le zero_lt_one (one_le_M j))
        ((by decide : 1 ≤ 3).trans j.three_le_copies),
      cancel_last_power (m := t.m) (lt_of_lt_of_le zero_lt_one (one_le_M t))
        ((by decide : 1 ≤ 3).trans t.three_le_copies)]

private theorem M_le_L (u : TemplateScale) : u.M ≤ u.L := by
  apply max_le
  · simpa only [P, L, one_mul] using
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := u.B-u.r))
        (show (0:ℝ) ≤ 3^u.r by positivity)
  · have h : (2:ℝ)^u.r ≤ 3^u.r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc u.Q = (2:ℝ)^(u.B-u.r) * 2^u.r := by
           rw [← pow_add, Nat.sub_add_cancel u.length_le_sum]; rfl
         _ ≤ u.L := mul_le_mul_of_nonneg_left h (by positivity)

private theorem mass_mono {A x y : ℝ} (hA : 0 < A) (hx : 0 < x) (h : x ≤ y) :
    mass A x ≤ mass A y :=
  div_le_div_of_nonneg_right (Real.logb_le_logb_of_le (by norm_num) hx h) hA.le

private theorem mass_nonneg {A x : ℝ} (hA : 0 < A) (hx : 1 ≤ x) : 0 ≤ mass A x :=
  div_nonneg (Real.logb_nonneg (by norm_num) hx) hA.le

private theorem log_three_bound : 5 * Real.logb 2 3 ≤ 8 := by
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (x:=(3:ℝ)^5) (y:=(2:ℝ)^8)
    (by positivity) (by norm_num)
  simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),
    Nat.cast_ofNat, mul_one] using h

private theorem mass_P (A : ℝ) (u : TemplateScale) :
    mass A u.P = u.r * Real.logb 2 3 / A := by simp only [mass, P, Real.logb_pow]
private theorem mass_Q (A : ℝ) (u : TemplateScale) : mass A u.Q = u.B / A := by
  simp only [mass, Q, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one]
private theorem mass_L (A : ℝ) (u : TemplateScale) :
    mass A u.L = (u.B-u.r + u.r * Real.logb 2 3) / A := by
  simp only [mass, L, Real.logb_mul (by positivity : (2:ℝ)^(u.B-u.r) ≠ 0)
    (by positivity : (3:ℝ)^u.r ≠ 0), Real.logb_pow, Nat.cast_sub u.length_le_sum,
    Real.logb_self_eq_one (by norm_num : (1:ℝ)<2), mul_one]

private theorem weight_M {A : ℝ} (hA : 0 < A) (u : TemplateScale) :
    (u.m : ℝ) * mass A u.M = max (p A u) (q A u) := by
  unfold p q
  rcases le_total u.P u.Q with h | h
  · have h' := mul_le_mul_of_nonneg_left (mass_mono hA (lt_of_lt_of_le zero_lt_one (one_le_P u)) h)
      (Nat.cast_nonneg u.m)
    rw [M, max_eq_right h, max_eq_right h']
  · have h' := mul_le_mul_of_nonneg_left (mass_mono hA (lt_of_lt_of_le zero_lt_one (one_le_Q u)) h)
      (Nat.cast_nonneg u.m)
    rw [M, max_eq_left h, max_eq_left h']

private theorem weight_L {A : ℝ} (hA : 0 < A) (u : TemplateScale) :
    (u.m : ℝ) * mass A u.L ≤ complexity (p A u) (q A u) := by
  simp only [complexity, p, q, mass_P, mass_Q, mass_L]
  have h := mul_le_mul_of_nonneg_left log_three_bound (Nat.cast_nonneg u.r)
  have hm := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg u.m)
  field_simp [hA.ne']
  nlinarith only [hm]

private theorem weight_ratio {A : ℝ} (hA : 0 < A) (u : TemplateScale) :
    5 * p A u / 8 ≤ q A u := by
  simp only [p, q, mass_P, mass_Q]
  have h := mul_le_mul_of_nonneg_left log_three_bound (Nat.cast_nonneg u.r)
  have hr : (u.r:ℝ) ≤ u.B := by exact_mod_cast u.length_le_sum
  have hm := mul_le_mul_of_nonneg_left (show 5*(u.r*Real.logb 2 3) ≤ 8*u.B by linarith) (Nat.cast_nonneg u.m)
  field_simp [hA.ne']
  nlinarith only [hm]

private theorem correction {A : ℝ} (hA : 0 < A) (i j : TemplateScale) :
    mass A i.L + (mass A j.L - mass A j.M) ≤
      (complexity (p A i) (q A i) + complexity (p A j) (q A j) - max (p A j) (q A j)) / 3 := by
  have hi : (3:ℝ) ≤ i.m := by exact_mod_cast i.three_le_copies
  have hj : (3:ℝ) ≤ j.m := by exact_mod_cast j.three_le_copies
  have hli := mass_nonneg hA ((one_le_M i).trans (M_le_L i))
  have hlj := mass_mono hA (lt_of_lt_of_le zero_lt_one (one_le_M j)) (M_le_L j)
  have hi' := mul_le_mul_of_nonneg_right hi hli
  have hj' := mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr hlj)
  rw [←weight_M hA j]
  linarith only [hi', hj', weight_L hA i, weight_L hA j]

private theorem mass_factor (A X : ℝ) (i j : TemplateScale) (s : ℕ) (hX : 0 < X) :
    mass A (X^s * j.M^j.m * i.L * j.L / j.M) =
      s * mass A X + j.m * mass A j.M + mass A i.L + (mass A j.L - mass A j.M) := by
  have hm : 0 < j.M := lt_of_lt_of_le zero_lt_one (one_le_M j)
  have hi : 0 < i.L := lt_of_lt_of_le zero_lt_one ((one_le_M i).trans (M_le_L i))
  have hj : 0 < j.L := lt_of_lt_of_le zero_lt_one ((one_le_M j).trans (M_le_L j))
  simp only [mass, Real.logb_div (by positivity : X^s * j.M^j.m * i.L * j.L ≠ 0) hm.ne',
    Real.logb_mul (by positivity : X^s * j.M^j.m * i.L ≠ 0) hj.ne',
    Real.logb_mul (by positivity : X^s * j.M^j.m ≠ 0) hi.ne',
    Real.logb_mul (by positivity : X^s ≠ 0) (by positivity : j.M^j.m ≠ 0), Real.logb_pow]
  ring

private theorem local_factor {A : ℝ} (hA : 0 < A) (i j t : TemplateScale) :
    cutFactor i j t ≤ (2:ℝ)^
      (cutCost (p A i) (q A i) (p A j) (q A j) (p A t) (q A t) * A) := by
  have hP : 0 < t.P := lt_of_lt_of_le zero_lt_one (one_le_P t)
  have hQ : 0 < j.Q := lt_of_lt_of_le zero_lt_one (one_le_Q j)
  have hmj : 0 < j.M := lt_of_lt_of_le zero_lt_one (one_le_M j)
  have hmt : 0 < t.M := lt_of_lt_of_le zero_lt_one (one_le_M t)
  have hli : 0 < i.L := lt_of_lt_of_le zero_lt_one ((one_le_M i).trans (M_le_L i))
  have hlj : 0 < j.L := lt_of_lt_of_le zero_lt_one ((one_le_M j).trans (M_le_L j))
  have hlt : 0 < t.L := lt_of_lt_of_le zero_lt_one ((one_le_M t).trans (M_le_L t))
  apply max_le
  · apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (show 0 < upperTerm i j t by unfold upperTerm; positivity)).mp
    apply (div_le_iff₀ hA).mp
    change mass A (upperTerm i j t) ≤ _
    rw [upperTerm, mass_factor A _ _ _ _ hP, weight_M hA j]
    unfold cutCost
    apply le_trans _ (le_max_left _ _)
    change p A t + _ + _ + _ ≤ _
    linarith only [correction hA i j]
  · apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (show 0 < lowerTerm i j t by unfold lowerTerm; positivity)).mp
    apply (div_le_iff₀ hA).mp
    change mass A (lowerTerm i j t) ≤ _
    rw [lowerTerm, mass_factor A _ _ _ _ hQ, weight_M hA t]
    unfold cutCost
    apply le_trans _ (le_max_right _ _)
    change q A j + _ + _ + _ ≤ _
    linarith only [correction hA i t]


/-- The actual three multiplicative cuts satisfy the stated real-power bound.
The two totals allow for additional odd steps and halvings in the gaps. -/
theorem three_template_factor_bound (u : Fin 3 → TemplateScale) (A : ℕ) (hA : 0 < A)
    (hodd : 3 ^ ((u 0).m * (u 0).r + (u 1).m * (u 1).r + (u 2).m * (u 2).r) ≤ 2 ^ A)
    (hhalf : (u 0).m * (u 0).B + (u 1).m * (u 1).B + (u 2).m * (u 2).B ≤ A) :
    min (cutFactor (u 0) (u 1) (u 2))
      (min (cutFactor (u 1) (u 2) (u 0)) (cutFactor (u 2) (u 0) (u 1))) ≤
      (2 : ℝ) ^ ((5617 / 5832 : ℝ) * A) := by
  have ha : (0:ℝ) < A := by exact_mod_cast hA
  have hp (i : Fin 3) : 0 ≤ p A (u i) :=
    mul_nonneg (Nat.cast_nonneg _) (mass_nonneg ha (one_le_P _))
  have hq (i : Fin 3) : 0 ≤ q A (u i) :=
    mul_nonneg (Nat.cast_nonneg _) (mass_nonneg ha (one_le_Q _))
  have hp_sum : p A (u 0) + p A (u 1) + p A (u 2) ≤ 1 := by
    have h : (3:ℝ)^((u 0).m * (u 0).r + (u 1).m * (u 1).r + (u 2).m * (u 2).r) ≤ (2:ℝ)^A :=
      by exact_mod_cast hodd
    have hlog := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) h
    simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),
      mul_one, Nat.cast_add, Nat.cast_mul] at hlog
    simp only [p, mass_P]
    field_simp [ha.ne']
    linarith only [hlog]
  have hq_sum : q A (u 0) + q A (u 1) + q A (u 2) ≤ 1 := by
    have h : ((u 0).m:ℝ) * (u 0).B + (u 1).m * (u 1).B + (u 2).m * (u 2).B ≤ A :=
      by exact_mod_cast hhalf
    simp only [q, mass_Q]
    field_simp [ha.ne']
    linarith only [h]
  have bound := normalized_three_cut_bound (fun i => p A (u i)) (fun i => q A (u i))
    hp hq hp_sum hq_sum (fun i => weight_ratio ha (u i))
  have lift (i j t : Fin 3)
      (h : cutCost (p A (u i)) (q A (u i)) (p A (u j)) (q A (u j)) (p A (u t)) (q A (u t)) ≤ 5617/5832) :
      cutFactor (u i) (u j) (u t) ≤ (2:ℝ) ^ ((5617/5832:ℝ)*A) :=
    (local_factor ha _ _ _).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right h ha.le))
  rcases min_le_iff.mp bound with h | h
  · exact (min_le_left _ _).trans (lift 0 1 2 h)
  · rcases min_le_iff.mp h with h | h
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (lift 1 2 0 h))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (lift 2 0 1 h))

end TemplateScale
end CollatzConjecture.ThreePeriodicCuts




namespace CollatzConjecture.ThreePeriodicCuts
open ThreeStretchWords

/-- The multiplicative scale of an actual positive-letter template. -/
def wordScale (u : List ℕ) (m : ℕ) (hr : u.length ≤ u.sum) (hm : 3 ≤ m) : TemplateScale :=
  ⟨u.length, u.sum, m, hr, hm⟩

/-- The integer determinant's two costs equal their real factor after casting. -/
theorem cutFactor_wordScale (i j t : List ℕ) (h m n : ℕ)
    (hi : i.length ≤ i.sum) (hj : j.length ≤ j.sum) (ht : t.length ≤ t.sum)
    (hh : 3 ≤ h) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (↑(max (cutU i j t m n) (cutV i j t m n)) : ℝ) =
      TemplateScale.cutFactor (wordScale i h hi hh) (wordScale j m hj hm)
        (wordScale t n ht hn) := by
  rw [TemplateScale.cutFactor_eq_pred]
  simp [wordScale,cutU,cutV,M,L,P,Q,TemplateScale.M,TemplateScale.L,
    TemplateScale.P,TemplateScale.Q,Nat.cast_max]

private theorem single_gap_amplitude (a : List ℕ) (ha : ∀ e ∈ a, 0 < e) :
    L a ≤ 3^a.sum := by
  have hl := positive_word_length_le_sum a ha
  calc
    L a ≤ 3^(a.sum-a.length) * 3^a.length :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
    _ = _ := by rw [←pow_add, Nat.sub_add_cancel hl]

/-- The three gaps cost at most three to their total halving count. -/
theorem gap_amplitude (a b c : List ℕ)
    (ha : ∀ e ∈ a, 0 < e) (hb : ∀ e ∈ b, 0 < e) (hc : ∀ e ∈ c, 0 < e) :
    L a * L b * L c ≤ 3^(a.sum+b.sum+c.sum) := by
  simpa only [pow_add] using Nat.mul_le_mul
    (Nat.mul_le_mul (single_gap_amplitude a ha) (single_gap_amplitude b hb))
    (single_gap_amplitude c hc)

end CollatzConjecture.ThreePeriodicCuts



namespace CollatzConjecture.ThreePeriodicCuts

open TwoBlockWords ThreeStretchWords

/-- An actual junction and a common budget give an unnormalized upper bound at one cut. -/
private theorem one_budgeted_cut (i j t a b c : List ℕ) (m n A e : ℕ) (D : ℤ)
    (hm : 0 < m) (hn : 0 < n) (hbudget : 3+m+n ≤ A) (he : a.sum+b.sum+c.sum = e)
    (hi : ∀ l ∈ i, 0 < l) (hj : ∀ l ∈ j, 0 < l) (ht : ∀ l ∈ t, 0 < l)
    (ha : ∀ l ∈ a, 0 < l) (hb : ∀ l ∈ b, 0 < l) (hc : ∀ l ∈ c, 0 < l)
    (hd : D ≤ |crossTerm i (a ++ blockPow j m ++ b ++ blockPow t n ++ c)|) :
    (D : ℝ) ≤ (2 * (A : ℝ) * 3^e) * ((max (cutU i j t m n) (cutV i j t m n) : ℕ) : ℝ) := by
  have raw := one_cut_bound i j t a b c m n hm hn hi hj ht ha hb hc
  have gap := gap_amplitude a b c ha hb hc
  rw [he] at gap
  have habs := raw.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.mul_le_mul_left 2 hbudget) gap))
  rw [← Int.natCast_natAbs] at hd
  have hz := hd.trans (Int.ofNat_le.mpr habs)
  exact_mod_cast hz

/-- Three rotated bounds on the same positive cycle denominator suffice for the
claimed relative-gap estimate. All logarithmic constraints are derived from the word. -/
theorem denominator_ratio_of_three_cuts (u v w a b c : List ℕ) (m n h : ℕ) (D : ℤ)
    (_hd : 0 < D) (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ [])
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hh : 3 ≤ h)
    (hp : ∀ l ∈ periodWord u v w a b c m n h, 0 < l)
    (hodd : 3^(periodWord u v w a b c m n h).length ≤ 2^(periodWord u v w a b c m n h).sum)
    (h0 : D ≤ |crossTerm u (a ++ blockPow v n ++ b ++ blockPow w h ++ c)|)
    (h1 : D ≤ |crossTerm v (b ++ blockPow w h ++ c ++ blockPow u m ++ a)|)
    (h2 : D ≤ |crossTerm w (c ++ blockPow u m ++ a ++ blockPow v n ++ b)|) :
    let A := (periodWord u v w a b c m n h).sum
    (D : ℝ) / 2^A ≤ 2 * (A : ℝ) * 3^(a.sum+b.sum+c.sum) * (2 : ℝ)^(-(215/5832 : ℝ)*A) := by
  let A := (periodWord u v w a b c m n h).sum
  let e := a.sum+b.sum+c.sum
  change (D : ℝ) / 2^A ≤ 2 * (A : ℝ) * 3^e * (2 : ℝ)^(-(215/5832 : ℝ)*A)
  obtain ⟨pu,pv,pw,pa,pb,pc⟩ := (periodWord_positive_iff u v w a b c m n h
    (by omega) (by omega) (by omega)).mp hp
  obtain ⟨ru,rv,rw',hcounts,_,_,_⟩ := periodWord_budget u v w a b c m n h
    (by omega) (by omega) (by omega) hu hv hw hp
  change m+n+h ≤ A at hcounts
  have hA : 0 < A := by omega
  let U := wordScale u m ru hm
  let V := wordScale v n rv hn
  let W := wordScale w h rw' hh
  let scales : Fin 3 → TemplateScale := ![U,V,W]
  have hsum : m*u.sum + n*v.sum + h*w.sum ≤ A := by
    dsimp [A]
    rw [periodWord_sum]
    omega
  have hlen : m*u.length + n*v.length + h*w.length ≤ (periodWord u v w a b c m n h).length := by
    rw [periodWord_length]
    omega
  have hpow := (Nat.pow_le_pow_right (by decide : 0 < 3) hlen).trans hodd
  have opt := TemplateScale.three_template_factor_bound scales A hA (by exact hpow) (by exact hsum)
  change min (TemplateScale.cutFactor U V W)
    (min (TemplateScale.cutFactor V W U) (TemplateScale.cutFactor W U V)) ≤ _ at opt
  have first := one_budgeted_cut u v w a b c n h A e D (by omega) (by omega) (by omega)
    rfl pu pv pw pa pb pc h0
  have second := one_budgeted_cut v w u b c a h m A e D (by omega) (by omega) (by omega)
    (by dsimp [e]; omega) pv pw pu pb pc pa h1
  have third := one_budgeted_cut w u v c a b m n A e D (by omega) (by omega) (by omega)
    (by dsimp [e]; omega) pw pu pv pc pa pb h2
  rw [cutFactor_wordScale u v w m n h ru rv rw' hm hn hh] at first
  rw [cutFactor_wordScale v w u n h m rv rw' ru hn hh hm] at second
  rw [cutFactor_wordScale w u v h m n rw' ru rv hh hm hn] at third
  have hcoef : (0 : ℝ) ≤ 2 * (A:ℝ) * 3^e := by positivity
  have total : (D : ℝ) ≤ (2 * (A : ℝ) * 3^e) * (2 : ℝ)^((5617/5832 : ℝ)*A) := by
    rcases min_le_iff.mp opt with left | rest
    · exact first.trans (mul_le_mul_of_nonneg_left left hcoef)
    rcases min_le_iff.mp rest with mid | right
    · exact second.trans (mul_le_mul_of_nonneg_left mid hcoef)
    · exact third.trans (mul_le_mul_of_nonneg_left right hcoef)
  calc
    (D : ℝ) / 2^A ≤ ((2 * (A:ℝ) * 3^e) * (2:ℝ)^((5617/5832:ℝ)*A)) / 2^A :=
      div_le_div_of_nonneg_right total (by positivity)
    _ = _ := by
      rw [mul_div_assoc, ← Real.rpow_natCast (2 : ℝ) A, ← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
      congr 2
      ring

end CollatzConjecture.ThreePeriodicCuts


namespace CollatzConjecture.ThreePeriodicCuts

open Function TwoBlockWords ThreeStretchPhysical ThreeStretchWords

/-- A least-period odd orbit with three stretches of at least three copies has
a small relative denominator. The gaps may be empty. The period and valuation
totals in the conclusion come from the one observed orbit. -/
theorem physical_denominator_ratio_of_three_stretches
    (x k : ℕ) (u v w a b c : List ℕ) (m n h : ℕ)
    (hx : Odd x) (hperiod : minimalPeriod oddStep x = k)
    (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ [])
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hh : 3 ≤ h)
    (hword : oddWord x k = periodWord u v w a b c m n h) :
    let A := (oddWord x k).sum
    ((2 : ℝ)^A - (3 : ℝ)^k) / 2^A ≤
      2 * (A : ℝ) * 3^(a.sum + b.sum + c.sum) * (2 : ℝ)^(-(215/5832 : ℝ) * A) := by
  obtain ⟨hd, h0, h1, h2⟩ :=
    physical_three_rotated_bounds x k m n h u v w a b c hx hperiod hu hv hw hm hn hh hword
  have hp : ∀ e ∈ periodWord u v w a b c m n h, 0 < e := hword ▸ oddWord_positive x k hx
  have hg : (3 : ℤ)^(oddWord x k).length < (2 : ℤ)^(oddWord x k).sum := sub_pos.mp hd
  have hodd : (3 : ℕ)^(periodWord u v w a b c m n h).length ≤
      2^(periodWord u v w a b c m n h).sum := by
    rw [← hword]
    exact_mod_cast hg.le
  have bound := denominator_ratio_of_three_cuts u v w a b c m n h (cycleDenominator (oddWord x k))
    hd hu hv hw hm hn hh hp hodd h0 h1 h2
  simpa only [← hword, cycleDenominator, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, oddWord_length]
    using bound

end CollatzConjecture.ThreePeriodicCuts


#print axioms CollatzConjecture.ThreePeriodicCuts.physical_denominator_ratio_of_three_stretches
