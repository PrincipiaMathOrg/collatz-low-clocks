import Collatz.Ledger.SignedPacketSwitch
import Collatz.Ledger.ShortcutDrift

/-!
# A common price for two packet alphabets

The tag is the exact initial run of H = 110 followed by 10, with at least two H's.
At that input the 11-comparison starts at W = (33m+5)/32. It changes the class
of the exponent of two in m+5, so it has strictly smaller price. All subsequent
comparisons happen along a single genuine trajectory, even when contracting
packets and arbitrarily long runs of either parity are interleaved.
-/

namespace CollatzConjecture.HLScopePrice

open Function SignedPacketSwitch

/-- An exact factor 2^(3n+1) in m+5 for some n ≥ 2. -/
def Tagged (m : ℕ) : Prop :=
  ∃ k u : ℕ, m+5 = 128 * 8^k * (2*u+1)

open Classical in
noncomputable def price (m : ℕ) := if Tagged m then 28*m else 27*m

theorem price_bounds (m : ℕ) : 27*m ≤ price m ∧ price m ≤ 28*m := by
  unfold price
  split <;> omega

theorem pay_smaller {m y : ℕ} (ht : Tagged m) (hy : y < m) :
    price y < price m := by
  have := price_bounds y
  rw [show price m = 28*m by simp [price, ht]]
  omega

theorem pay_untagged {m y : ℕ} (ht : Tagged m) (hg : ¬Tagged y) (hy : 27*y < 28*m) :
    price y < price m := by
  simpa [price, hg, ht] using hy

private theorem odd_scale (n k v u : ℕ) :
    132 * 8^n * (2*v+1) ≠ 128 * 8^k * (2*u+1) := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, mul_one, mul_assoc]
    omega
  | succ n ih =>
    cases k with
    | zero =>
      cases n with
      | zero => norm_num; omega
      | succ n =>
        rw [pow_succ, pow_succ, pow_zero, mul_one, mul_assoc 132]
        have eqn : 132 * (8^n * 8 * 8 * (2*v+1)) =
            256 * (33 * (8^n * (2*v+1))) := by ring
        rw [eqn]
        omega
    | succ k =>
      intro he
      apply ih k
      rw [pow_succ, pow_succ] at he
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
      linear_combination he

/-- The price of the new positive integer is lower although W is larger. -/
theorem paid_W {m : ℕ} (ht : Tagged m) :
    ∃ y : ℕ, 0 < y ∧ 32*y = 33*m+5 ∧ price y < price m := by
  obtain ⟨n,v,h⟩ := ht
  let y := 132 * 8^n * (2*v+1) - 5
  have pos : 0 < 8^n * (2*v+1) := by positivity
  rw [mul_assoc] at h
  have hy : y + 5 = 132 * 8^n * (2*v+1) := by
    dsimp only [y]
    rw [mul_assoc]
    omega
  have hn : ¬Tagged y := by
    rintro ⟨k,u,hu⟩
    exact odd_scale n k v u (hy.symm.trans hu)
  rw [mul_assoc] at hy
  refine ⟨y, by omega, by omega, ?_⟩
  exact pay_untagged ⟨n,v,by rw [mul_assoc]; exact h⟩ hn (by omega)

theorem packet_tag {m n w : ℕ} (hn : 2 ≤ n)
    (hm : m+5 = 2 * 8^n * w) (hw : w % 2 = 1) : Tagged m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨k,w/2, ?_⟩
  rw [hm, pow_add, show 2 * (w/2) + 1 = w by omega]
  ring

/-- Any strict numerical decrease at a packet input with two or more
initial 110 blocks and then a 101 block works for this price. -/
theorem packet_pay {m n w y : ℕ} (hn : 2 ≤ n)
    (hm : m+5 = 2 * 8^n * w) (hw : w % 8 = 7) (hy : y < m) :
    price y < price m :=
  pay_smaller (packet_tag hn hm (by omega)) hy

/-- Input letters are actual parities of successive shortcuts. -/
def Reads : ℕ → List ℕ → Prop
  | _, [] => True
  | x, b::w => x%2 = b ∧ Reads (shortcutStep x) w

theorem reads_append (x : ℕ) (u v : List ℕ) :
    Reads x (u++v) ↔ Reads x u ∧ Reads (shortcutStep^[u.length] x) v := by
  induction u generalizing x with
  | nil => simp [Reads]
  | cons a u ih => simp [Reads, ih, iterate_succ_apply, and_assoc]

def slope : List ℕ → ℕ
  | [] => 1
  | b::w => (1+2*b) * slope w

def bias : List ℕ → ℕ
  | [] => 0
  | b::w => slope w * b + 2*bias w

theorem affine {x : ℕ} {w : List ℕ} (hw : Reads x w) :
    2^w.length * shortcutStep^[w.length] x = slope w * x + bias w := by
  induction w generalizing x with
  | nil => simp [slope,bias]
  | cons b w ih =>
    obtain ⟨hx,hw⟩ := hw
    have h : 2 * shortcutStep x = (1+2*b)*x+b := by
      simp only [shortcutStep, Nat.even_iff]
      split
      · have hb : b = 0 := by omega
        rw [hb]
        omega
      · have hb : b = 1 := by omega
        rw [hb]
        omega
    rw [List.length_cons, iterate_succ_apply, pow_succ', mul_assoc, ih hw, slope, bias]
    linear_combination slope w * h

/-- Only the source and input are hypotheses. The visitor follows the true map. -/
def Carries (f : Chart) (w : List ℕ) (g : Chart) : Prop :=
  ∀ x y : ℕ, Reads x w → f.atValue x y →
    g.atValue (shortcutStep^[w.length] x) (shortcutStep^[w.length] y)

theorem carry {f g : Chart} {w : List ℕ} (r : ℕ)
    (h : (Edge.mk f g (2^w.length) (slope w) (bias w) w.length r).valid) :
    Carries f w g :=
  fun _ _ hw hy => Edge.advance h (affine hw) hy

theorem Carries.append {f g k : Chart} {u v : List ℕ}
    (hu : Carries f u g) (hv : Carries g v k) : Carries f (u++v) k := by
  intro x y hxy hf
  obtain ⟨hw,hw'⟩ := (reads_append x u v).mp hxy
  rw [List.length_append, Nat.add_comm, iterate_add_apply, iterate_add_apply]
  exact hv _ _ hw' (hu _ _ hw hf)

def copies (u : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => u ++ copies u n

theorem Carries.copies {f : Chart} {u : List ℕ} (hu : Carries f u f) (n : ℕ) :
    Carries f (HLScopePrice.copies u n) f := by
  induction n with
  | zero => intro x y _ h; exact h
  | succ n ih => exact hu.append ih

/-- At the shortcut immediately after an odd departure, this chart equals
(11x−5)/6 at the preceding odd input x. -/
def S : Chart := ⟨11,9,13,0⟩

/-- Any family of certified returns to S can be interleaved. -/
def Covers (x : ℕ) : Prop :=
  ∀ N : ℕ, ∃ w : List ℕ, N < w.length ∧ Reads x w ∧ Carries S w S

private theorem escapes {x : ℕ} (hx : HasUnboundedOrbit x) :
    ∀ B, ∃ k, B < shortcutStep^[k] x := by
  by_contra! h
  exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit x).mp hx)
    ((hasBoundedOrbit_iff_shortcutBound x).mpr h)

theorem unbounded_carries {x y : ℕ} (hx : HasUnboundedOrbit x)
    (hc : Covers x) (hy : S.atValue x y) : HasUnboundedOrbit y := by
  intro B
  obtain ⟨j, _, hj⟩ := exists_last_visit_of_unbounded
    (show x ≤ x+9*B+13 by omega) (escapes hx)
  obtain ⟨w,hl,hr,hf⟩ := hc j
  have h := hf _ _ hr hy
  have hz := hj w.length hl
  obtain ⟨t,ht⟩ := exists_collatzIterate_eq_shortcutIterate w.length y
  refine ⟨t,?_⟩
  rw [ht]
  unfold Chart.atValue S at h
  dsimp at h
  omega

private theorem unbounded_iterate {x : ℕ} (hx : HasUnboundedOrbit x) (i : ℕ) :
    HasUnboundedOrbit (shortcutStep^[i] x) := by
  obtain ⟨k,hk⟩ := exists_collatzIterate_eq_shortcutIterate i x
  exact hk ▸ hasUnboundedOrbit_iterate hx k

theorem descent {m : ℕ} (ht : Tagged m) (hu : HasUnboundedOrbit m)
    (hc : Covers (shortcutStep^[4] m)) :
    ∃ y, 0 < y ∧ price y < price m ∧ HasUnboundedOrbit y := by
  obtain ⟨y,hp,hy,hp'⟩ := paid_W ht
  have he : 16*shortcutStep^[4] m = 27*m+23 := by
    obtain ⟨k,v,h⟩ := ht
    have hmod : m % 16 = 11 := by rw [mul_assoc] at h; omega
    have hh : Reads m [1,1,0,1] := by
      simp only [Reads, shortcutStep, Nat.even_iff, and_true]
      split_ifs <;> omega
    exact affine hh
  have h0 : S.atValue (shortcutStep^[4] m) (2*y) := by
    change 9 * (2*y) + 13 = 11 * shortcutStep^[4] m + 0
    omega
  have hu' := unbounded_carries (unbounded_iterate hu 4) hc h0
  have hy' := unbounded_iterate hu' 1
  rw [iterate_one, shortcutStep, ite_eq_left (even_two_mul y), Nat.mul_div_cancel_left _ (by decide : 0<2)] at hy'
  exact ⟨y,hp,hp',hy'⟩

theorem gap2 : Carries S [0,1] S :=
  carry 1 (by decide +kernel)

theorem gap12 : Carries S [1,0,1] S :=
  carry 6 (by decide +kernel)

theorem gap13212 : Carries S [1,0,0,1,0,1,1,0,1] S :=
  carry 146 (by decide +kernel)

theorem gap13222 : Carries S [1,0,0,1,0,1,0,1,0,1] S :=
  carry 722 (by decide +kernel)

theorem gap311132 : Carries S [0,0,1,1,1,1,0,0,1,0,1] S :=
  carry 271 (by decide +kernel)

theorem gap311232 : Carries S [0,0,1,1,1,0,1,0,0,1,0,1] S :=
  carry 2991 (by decide +kernel)

theorem gap321332 : Carries S [0,0,1,0,1,1,0,0,1,0,0,1,0,1] S :=
  carry 5639 (by decide +kernel)

theorem burstStart : Carries S [1,1,0,1,0,0,0,0,1] ⟨11,9,0,2⟩ :=
  carry 460 (by decide +kernel)

theorem burstOnes : Carries ⟨11,9,0,2⟩ [1] ⟨11,9,0,2⟩ :=
  carry 1 (by decide +kernel)

theorem burstMiddle : Carries ⟨11,9,0,2⟩ [0,0,1] ⟨11,3,1,0⟩ :=
  carry 6 (by decide +kernel)

theorem burstToZero : Carries ⟨11,3,1,0⟩ [0] ⟨11,1,0,0⟩ :=
  carry 1 (by decide +kernel)

theorem burstZeros : Carries ⟨11,1,0,0⟩ [0] ⟨11,1,0,0⟩ :=
  carry 0 (by decide +kernel)

theorem burstFromZero : Carries ⟨11,1,0,0⟩ [1] ⟨11,1,5,0⟩ :=
  carry 1 (by decide +kernel)

theorem burstEnd : Carries ⟨11,1,5,0⟩ [1,0,0,1,0,1] S :=
  carry 42 (by decide +kernel)

theorem clusterStart : Carries S [1,1,0,1,1,1,0,1] ⟨11,9,0,14⟩ :=
  carry 252 (by decide +kernel)

theorem clusterLoop : Carries ⟨11,9,0,14⟩ [1,0,1] ⟨11,9,0,14⟩ :=
  carry 1 (by decide +kernel)

theorem clusterMiddle : Carries ⟨11,9,0,14⟩ [1,1,0,1,0,1,0,1,0,1,0,1] ⟨11,3,7,0⟩ :=
  carry 1519 (by decide +kernel)

theorem clusterEndH : Carries ⟨11,3,7,0⟩ [1,0,1] S :=
  carry 4 (by decide +kernel)

theorem clusterEndLL : Carries ⟨11,3,7,0⟩ [0,1,0,1] S :=
  carry 5 (by decide +kernel)

/-- Shifted gap e contributes e−1 zeros then a one. The variable gap
is k+2 in this word, independently of the number r of single ones. -/
def burst (r k : ℕ) : List ℕ :=
  [1,1,0,1,0,0,0,0,1] ++ copies [1] r ++ [0,0,1] ++ [0] ++
    copies [0] k ++ [1] ++ [1,0,0,1,0,1]

def cluster (r : ℕ) : List ℕ :=
  [1,1,0,1,1,1,0,1] ++ copies [1,0,1] r ++ [1,1,0,1,0,1,0,1,0,1,0,1]

theorem burstReturn (r k : ℕ) : Carries S (burst r k) S :=
  (((((burstStart.append (burstOnes.copies r)).append burstMiddle).append burstToZero).append
    (burstZeros.copies k)).append burstFromZero).append burstEnd

theorem clusterReturnH (r : ℕ) : Carries S (cluster r ++ [1,0,1]) S :=
  ((clusterStart.append (clusterLoop.copies r)).append clusterMiddle).append clusterEndH

theorem clusterReturnLL (r : ℕ) : Carries S (cluster r ++ [0,1,0,1]) S :=
  ((clusterStart.append (clusterLoop.copies r)).append clusterMiddle).append clusterEndLL

/-- Purely input-side grammar. Words may be combined in any order. -/
inductive Phrase : List ℕ → Prop
  | low : Phrase [0,1]
  | high : Phrase [1,0,1]
  | c13212 : Phrase [1,0,0,1,0,1,1,0,1]
  | c13222 : Phrase [1,0,0,1,0,1,0,1,0,1]
  | c311132 : Phrase [0,0,1,1,1,1,0,0,1,0,1]
  | c311232 : Phrase [0,0,1,1,1,0,1,0,0,1,0,1]
  | c321332 : Phrase [0,0,1,0,1,1,0,0,1,0,0,1,0,1]
  | extra (r k : ℕ) : Phrase (burst r k)
  | withH (r : ℕ) : Phrase (cluster r ++ [1,0,1])
  | withLL (r : ℕ) : Phrase (cluster r ++ [0,1,0,1])
  | append {u v : List ℕ} : Phrase u → Phrase v → Phrase (u ++ v)

theorem Phrase.valid {w : List ℕ} (h : Phrase w) : Carries S w S := by
  induction h with
  | low => exact gap2
  | high => exact gap12
  | c13212 => exact gap13212
  | c13222 => exact gap13222
  | c311132 => exact gap311132
  | c311232 => exact gap311232
  | c321332 => exact gap321332
  | extra r k => exact burstReturn r k
  | withH r => exact clusterReturnH r
  | withLL r => exact clusterReturnLL r
  | append _ _ hu hv => exact hu.append hv

def Mixed (x : ℕ) : Prop :=
  ∀ N : ℕ, ∃ w : List ℕ, N < w.length ∧ Reads x w ∧ Phrase w

theorem mixed_descent {m : ℕ} (ht : Tagged m) (hu : HasUnboundedOrbit m)
    (htail : Mixed (shortcutStep^[4] m)) :
    ∃ y, 0 < y ∧ price y < price m ∧ HasUnboundedOrbit y := by
  apply descent ht hu
  intro N
  obtain ⟨w,hl,hr,hp⟩ := htail N
  exact ⟨w,hl,hr,hp.valid⟩

#print axioms burstReturn
#print axioms clusterReturnH
#print axioms clusterReturnLL
#print axioms mixed_descent
/-- Packet high and low in ordinary order. They are the shortcut
words 110 and 10. The equations alone imply the correct input bits. -/
def Hi (x y : ℕ) : Prop := 8*y = 9*x+5
def Lo (x y : ℕ) : Prop := 4*y = 3*x+1

def HighLow (m : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, a 0 = m ∧
    ∀ i, Hi (a i) (a (i+1)) ∨ Lo (a i) (a (i+1))

private theorem high_bits {x y : ℕ} (h : Hi x y) :
    Reads x [1,1,0] ∧ shortcutStep^[3] x = y := by
  unfold Hi at h
  simp only [Reads, shortcutStep, Nat.even_iff, and_true,
    show 3 = Nat.succ (Nat.succ (Nat.succ 0)) from rfl,
    iterate_succ_apply, iterate_zero_apply]
  split_ifs <;> omega

private theorem low_bits {x y : ℕ} (h : Lo x y) :
    Reads x [1,0] ∧ shortcutStep^[2] x = y := by
  unfold Lo at h
  change Reads x [1,0] ∧ shortcutStep (shortcutStep x) = y
  simp only [Reads, shortcutStep, Nat.even_iff, and_true]
  split_ifs <;> omega

private theorem odd_source {x y : ℕ} (h : Hi x y ∨ Lo x y) :
    x%2 = 1 := by
  unfold Hi Lo at h
  omega

private theorem shifted {x y : ℕ} (h : Hi x y ∨ Lo x y) (hy : y%2=1) :
    ∃ w, Phrase w ∧ 0 < w.length ∧ Reads (shortcutStep x) w ∧
      shortcutStep^[w.length] (shortcutStep x) = shortcutStep y := by
  rcases h with h|h
  · obtain ⟨hr,hf⟩ := high_bits h
    refine ⟨[1,0,1],.high,by decide,?_,?_⟩
    · change Reads (shortcutStep x) ([1,0]++[1])
      rw [reads_append]
      rw [show shortcutStep^[[1,0].length] (shortcutStep x) = y from hf]
      exact ⟨hr.2,hy,trivial⟩
    · change shortcutStep (shortcutStep^[3] x) = shortcutStep y
      rw [hf]
  · obtain ⟨hr,hf⟩ := low_bits h
    refine ⟨[0,1],.low,by decide,?_,?_⟩
    · change Reads (shortcutStep x) ([0]++[1])
      rw [reads_append]
      rw [show shortcutStep^[[0].length] (shortcutStep x) = y from hf]
      exact ⟨hr.2,hy,trivial⟩
    · change shortcutStep (shortcutStep^[2] x) = shortcutStep y
      rw [hf]

theorem highLow_mixed {a : ℕ → ℕ}
    (ha : ∀ i, Hi (a i) (a (i+1)) ∨ Lo (a i) (a (i+1))) (i : ℕ) :
    Mixed (shortcutStep (a i)) := by
  intro N
  induction N generalizing i with
  | zero =>
    obtain ⟨w,hp,hl,hr,_⟩ := shifted (ha i) (odd_source (ha (i+1)))
    exact ⟨w,hl,hr,hp⟩
  | succ N ih =>
    obtain ⟨w,hp,hl,hr,hf⟩ := shifted (ha i) (odd_source (ha (i+1)))
    obtain ⟨v,hl',hr',hp'⟩ := ih (i+1)
    refine ⟨w++v,by rw [List.length_append]; omega,?_,hp.append hp'⟩
    rw [reads_append,hf]
    exact ⟨hr,hr'⟩

private theorem highs {a : ℕ → ℕ} (n : ℕ)
    (h : ∀ i < n, Hi (a i) (a (i+1))) :
    ∃ u, a 0+5 = 8^n*u ∧ a n+5 = 9^n*u := by
  induction n with
  | zero => exact ⟨a 0 + 5, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨u,h0,h1⟩ := ih (fun i hi => h i (by omega))
    have hh := h n (by omega)
    unfold Hi at hh
    have h8 : 8 ∣ 9^n * u :=
      (by decide : Nat.Coprime 8 9).dvd_of_dvd_mul_left ⟨a (n+1)+5,by omega⟩
    have hc : Nat.Coprime 8 (9^n) := (by decide : Nat.Coprime 8 9).pow_right _
    obtain ⟨v,hv⟩ := hc.dvd_of_dvd_mul_left h8
    refine ⟨v, ?_, ?_⟩
    · rw [h0,hv,pow_succ,mul_assoc]
    · rw [hv] at h1
      rw [pow_succ]
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
      linear_combination 9 * h1 + hh

private theorem first_low {a : ℕ → ℕ}
    (ha : ∀ i, Hi (a i) (a (i+1)) ∨ Lo (a i) (a (i+1))) :
    ∃ n, (∀ i < n, Hi (a i) (a (i+1))) ∧ Lo (a n) (a (n+1)) := by
  have hex : ∃ n, Lo (a n) (a (n+1)) := by
    by_contra! hn
    obtain ⟨u,h0,hu⟩ := highs (a 0+5) (a:=a) (fun i _ => (ha i).resolve_right (hn i))
    have hpos : 0 < u := by
      by_contra! h
      rw [show u = 0 by omega, mul_zero] at h0
      omega
    have hp := Nat.le_mul_of_pos_right (8^(a 0+5)) hpos
    have hh := Nat.lt_two_pow_self (n:=a 0+5)
    have h2 := Nat.pow_le_pow_left (by decide : 2 ≤ 8) (a 0+5)
    omega
  classical
  refine ⟨Nat.find hex,?_, Nat.find_spec hex⟩
  intro i hi
  exact (ha i).resolve_right (Nat.find_min hex hi)

private theorem tag_of_low {a : ℕ → ℕ} {n : ℕ}
    (hn : 2 ≤ n) (h : ∀ i < n, Hi (a i) (a (i+1)))
    (l : Lo (a n) (a (n+1))) : Tagged (a 0) := by
  obtain ⟨u,h0,hu⟩ := highs n h
  unfold Lo at l
  have hm : (9^n*u)%4 = 2 := by omega
  have hp : 9^n%4 = 1 := by
    have hcong : Nat.ModEq 4 9 1 := by decide
    simpa [Nat.ModEq] using hcong.pow n
  rw [Nat.mul_mod, hp] at hm
  have hodd : (u/2)%2 = 1 := by omega
  apply packet_tag (w:=u/2) hn _ hodd
  calc
    a 0 + 5 = 8^n * u := h0
    _ = 8^n * (2 * (u/2)) := congrArg (fun r => 8^n * r) (by omega : u = 2*(u/2))
    _ = _ := by ring

/-- The entire unrestricted two-clock alphabet, including every ordering
of expanding H and contracting L, is excluded at this common price. -/
theorem highLow_descent {m : ℕ} (hm : 0 < m) (hu : HasUnboundedOrbit m)
    (ht : HighLow m) :
    ∃ y, 0 < y ∧ price y < price m ∧ HasUnboundedOrbit y := by
  obtain ⟨a,rfl,ha⟩ := ht
  obtain ⟨n,hhi,hlo⟩ := first_low ha
  by_cases h : 2 ≤ n
  · have hx := (high_bits (hhi 0 (by omega))).2
    apply mixed_descent (tag_of_low h hhi hlo) hu
    rw [show 4 = 3+1 from rfl, iterate_succ_apply', hx]
    exact highLow_mixed ha 1
  have hgt : 1 < a 0 := by
    by_contra! he
    have hr : shortcutStep^[0] (a 0) = shortcutStep^[2] (a 0) := by
      rw [show a 0 = 1 by omega]
      decide
    obtain ⟨B,hB⟩ := orbit_bounded_of_repeat (by decide : 0 < 2) hr
    obtain ⟨j,hj⟩ := escapes hu B
    exact (not_le.mpr hj) (hB _)
  rcases (by omega : n = 0 ∨ n = 1) with rfl|rfl
  · have hh := unbounded_iterate hu 2
    rw [(low_bits hlo).2] at hh
    change 4*a 1 = 3*a 0 + 1 at hlo
    refine ⟨a 1,by omega,?_,hh⟩
    have := (price_bounds (a 1)).2
    have := (price_bounds (a 0)).1
    omega
  · have hh := unbounded_iterate hu (2+3)
    have h0 := hhi 0 (by omega)
    rw [iterate_add_apply, (high_bits h0).2, (low_bits hlo).2] at hh
    have hn := odd_source (ha 2)
    change 8*a 1 = 9*a 0 + 5 at h0
    change 4*a 2 = 3*a 1 + 1 at hlo
    refine ⟨a 2,by omega,?_,hh⟩
    have := (price_bounds (a 2)).2
    have := (price_bounds (a 0)).1
    omega

/-- The small openings before the first 101 have a true cheaper
iterate under the same price. No condition on the rest of the word. -/
theorem short_packet {m n w : ℕ} (hn : n ≤ 2)
    (hm : m+5 = 2 * 8^n * w) (hw : w % 8 = 7) (hu : HasUnboundedOrbit m) :
    ∃ y, 0 < y ∧ price y < price m ∧ HasUnboundedOrbit y := by
  have one {x t : ℕ} (he : x+5 = 2*t) (ht : t%8=7) :
      2*shortcutStep^[2] x + 7 = 3*t := by
    change 2*shortcutStep (shortcutStep x)+7 = 3*t
    simp only [shortcutStep, Nat.even_iff]
    split_ifs <;> omega
  have high {x t : ℕ} (he : x+5 = 16*t) :
      shortcutStep^[3] x + 5 = 18*t := by
    have hh : Hi x (18*t-5) := by unfold Hi; omega
    rw [(high_bits hh).2]
    omega
  have ev : 2 * shortcutStep^[2+3*n] m + 7 = 3 * 9^n * w := by
    interval_cases n
    · simpa using one (x:=m) (t:=w) (by simpa using hm) hw
    · rw [iterate_add_apply]
      have h1 := high (t:=w) (x:=m) (by simpa using hm)
      have h2 := one (x:=shortcutStep^[3] m) (t:=9*w) (by omega) (by omega)
      simpa [← mul_assoc] using h2
    · have h1 := high (t:=8*w) (x:=m) (by norm_num at hm; omega)
      have h2 := high (x:=shortcutStep^[3] m) (t:=9*w) (by omega)
      have h3 := one (x:=shortcutStep^[3] (shortcutStep^[3] m)) (t:=81*w) (by omega) (by omega)
      rw [iterate_add_apply, show 3*2 = 3+3 from rfl, iterate_add_apply]
      simpa [← mul_assoc] using h3
  let y := shortcutStep^[2+3*n] m
  have e : 2*y+7 = 3*9^n*w := ev
  have hp : 0 < y ∧ 28*y < 27*m := by
    interval_cases n <;> norm_num at hm e <;> omega
  exact ⟨y,hp.1,lt_of_le_of_lt (price_bounds y).2
    (lt_of_lt_of_le hp.2 (price_bounds m).1), unbounded_iterate hu _⟩

/-- Visitors starting with three odd steps are untagged. This also
covers the nonnumerical row in the delayed packet comparison. -/
theorem packet_pay_three {m n w y : ℕ} (hn : 2 ≤ n)
    (hm : m+5 = 2 * 8^n * w) (hw : w % 8 = 7) (hy : y % 8 = 7)
    (hprice : 27*y < 28*m) : price y < price m := by
  apply pay_untagged (packet_tag hn hm (by omega)) _ hprice
  rintro ⟨k,u,he⟩
  rw [mul_assoc] at he
  omega

#print axioms packet_pay_three
#print axioms short_packet
#print axioms pay_untagged
#print axioms packet_tag
#print axioms highLow_mixed
#print axioms highLow_descent
#print axioms paid_W
#print axioms packet_pay
#print axioms descent

end CollatzConjecture.HLScopePrice
