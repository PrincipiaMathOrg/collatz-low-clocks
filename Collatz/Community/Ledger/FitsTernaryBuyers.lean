import Collatz.Community.Ledger.FitsCylinderSparse
import Collatz.Community.Ledger.SparseReverseClock
import Collatz.Community.Ledger.OneFamilyStepBridge
import Collatz.Ledger.OddMergerObstruction

/-!
# Direct payments on ternary cells of Fits

A normalized inverse block on one representative transports to a whole
ternary cell. Each subsequent free digit admits two disjoint refinements.
Pascal's identity counts paths with exactly h of the more expensive choices.

The short block covering is checked here. The larger block covering
from n-7d66d7a19f is isolated as the explicit finite proposition Finite24.
-/

namespace CollatzConjecture.FitsTernaryBuyers

open Function SparseCylinderFitsCount

set_option maxHeartbeats 900000
set_option maxRecDepth 8000

/-- From target x back to y, with i odd and b even departures. -/
def Path (x y i b : ℕ) : Prop :=
  shortcutStep^[i+b] y = x ∧ shortcutSlope (i+b) y = 3^i

theorem Path.trans {x y z i b l c : ℕ} (p : Path x y i b) (q : Path y z l c) :
    Path x z (i+l) (b+c) := by
  unfold Path
  constructor
  · rw [show i+l+(b+c) = (i+b)+(l+c) by omega, iterate_add_apply, q.1, p.1]
  · rw [show i+l+(b+c) = (l+c)+(i+b) by omega, shortcutSlope_add,
      q.1, q.2, p.2, pow_add, mul_comm]

theorem Path.shift {x y i b : ℕ} (p : Path x y i b) (u : ℕ) :
    Path (x + 3^i*u) (y + 2^(i+b)*u) i b := by
  unfold Path
  rw [shortcutIterate_add_pow, shortcutSlope_add_pow, p.1, p.2]
  exact ⟨rfl, rfl⟩

def Normal (x i b : ℕ) : Prop := ∃ y, Path x y i b ∧ y%3 = 2

theorem Normal.extend {x a i b e : ℕ} (p : Normal a i b)
    (h : x % 3^e = a) (he : i+1 ≤ e) : Normal x i b := by
  obtain ⟨y, py, hy⟩ := p
  obtain ⟨w, hw⟩ := Nat.pow_dvd_pow 3 he
  let t := w * (x / 3^e)
  have hx : a + 3^i * (3*t) = x := by
    calc
      _ = a + 3^e*(x / 3^e) := by
        rw [← mul_assoc, ← pow_succ, show 3^e * (x / 3^e) = (3^(i+1)*w)*(x / 3^e)
            from congrArg (fun n => n * (x / 3^e)) hw, mul_assoc]
      _ = x := by rw [← h, Nat.mod_add_div]
  have pp := py.shift (3*t)
  rw [hx] at pp
  refine ⟨_, pp, ?_⟩
  rw [mul_left_comm, Nat.add_mul_mod_self_left]
  exact hy

private theorem digit {x m a : ℕ} (h : x%m = a) (hm : 0 < m) :
    x%(m*3) = a ∨ x%(m*3) = a+m ∨ x%(m*3) = a+2*m := by
  let u := x%(m*3)
  have lt : u / m < 3 := (Nat.div_lt_iff_lt_mul hm).mpr (by
    rw [mul_comm]; exact Nat.mod_lt _ (by positivity))
  have hu : u%m = a := by
    unfold u
    rw [Nat.mod_mod_of_dvd x (dvd_mul_right m 3), h]
  have e := Nat.mod_add_div u m
  rw [hu] at e
  change u = a ∨ u = a+m ∨ u = a+2*m
  have cases3 (k : ℕ) (hk : k < 3) : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases3 _ lt with c|c|c <;>
    rw [c] at e <;> omega

private theorem leaf (r y i b : ℕ) {x : ℕ} (h : x%3^(i+1) = r)
    (p : Path r y i b ∧ y%3 = 2) : Normal x i b :=
  Normal.extend ⟨y,p⟩ h le_rfl

private theorem short1 (x : ℕ) (h : x%3=2) : ∃ b, b ≤ 3 ∧ Normal x 1 b := by
  rcases digit h (by decide) with h|h|h
  · exact ⟨1, by decide, leaf 2 2 1 1 h (by unfold Path; decide +kernel)⟩
  · exact ⟨3, by decide, leaf 5 26 1 3 h (by unfold Path; decide +kernel)⟩
  · exact ⟨0, by decide, leaf 8 5 1 0 h (by unfold Path; decide +kernel)⟩

private theorem short2 (x : ℕ) (h : x%3=2) : ∃ b, b ≤ 5 ∧ Normal x 2 b := by
  rcases digit h (by decide) with h|h|h
  · rcases digit h (by decide) with h|h|h
    · exact ⟨2, by decide, leaf 2 2 2 2 h (by unfold Path; decide +kernel)⟩
    · exact ⟨3, by decide, leaf 11 38 2 3 h (by unfold Path; decide +kernel)⟩
    · exact ⟨1, by decide, leaf 20 17 2 1 h (by unfold Path; decide +kernel)⟩
  · rcases digit h (by decide) with h|h|h
    · exact ⟨3, by decide, leaf 5 17 2 3 h (by unfold Path; decide +kernel)⟩
    · exact ⟨4, by decide, leaf 14 98 2 4 h (by unfold Path; decide +kernel)⟩
    · exact ⟨5, by decide, leaf 23 326 2 5 h (by unfold Path; decide +kernel)⟩
  · rcases digit h (by decide) with h|h|h
    · exact ⟨3, by decide, leaf 8 26 2 3 h (by unfold Path; decide +kernel)⟩
    · exact ⟨1, by decide, leaf 17 14 2 1 h (by unfold Path; decide +kernel)⟩
    · exact ⟨0, by decide, leaf 26 11 2 0 h (by unfold Path; decide +kernel)⟩

/-- Each of these 33 leaves verifies a concrete shortcut orbit. -/
theorem short6 (x : ℕ) (h : x%3=2) :
    ∃ i b : ℕ, 1 ≤ i ∧ i ≤ 6 ∧ 3*b ≤ 5*i ∧ Normal x i b := by
  rcases digit h (by decide) with h|h|h
  · exact ⟨1, 1, by decide, by decide, by decide, leaf 2 2 1 1 h (by unfold Path; decide +kernel)⟩
  · rcases digit h (by decide) with h|h|h
    · exact ⟨2, 3, by decide, by decide, by decide, leaf 5 17 2 3 h (by unfold Path; decide +kernel)⟩
    · rcases digit h (by decide) with h|h|h
      · exact ⟨3, 4, by decide, by decide, by decide, leaf 14 65 3 4 h (by unfold Path; decide +kernel)⟩
      · exact ⟨3, 5, by decide, by decide, by decide, leaf 41 386 3 5 h (by unfold Path; decide +kernel)⟩
      · rcases digit h (by decide) with h|h|h
        · exact ⟨4, 6, by decide, by decide, by decide, leaf 68 857 4 6 h (by unfold Path; decide +kernel)⟩
        · rcases digit h (by decide) with h|h|h
          · exact ⟨5, 7, by decide, by decide, by decide, leaf 149 2507 5 7 h (by unfold Path; decide +kernel)⟩
          · rcases digit h (by decide) with h|h|h
            · exact ⟨6, 9, by decide, by decide, by decide, leaf 392 17609 6 9 h (by unfold Path; decide +kernel)⟩
            · exact ⟨6, 10, by decide, by decide, by decide, leaf 1121 100754 6 10 h (by unfold Path; decide +kernel)⟩
            · exact ⟨6, 9, by decide, by decide, by decide, leaf 1850 83147 6 9 h (by unfold Path; decide +kernel)⟩
          · exact ⟨5, 8, by decide, by decide, by decide, leaf 635 21398 5 8 h (by unfold Path; decide +kernel)⟩
        · rcases digit h (by decide) with h|h|h
          · exact ⟨5, 8, by decide, by decide, by decide, leaf 230 7745 5 8 h (by unfold Path; decide +kernel)⟩
          · exact ⟨5, 8, by decide, by decide, by decide, leaf 473 15938 5 8 h (by unfold Path; decide +kernel)⟩
          · exact ⟨5, 7, by decide, by decide, by decide, leaf 716 12065 5 7 h (by unfold Path; decide +kernel)⟩
    · rcases digit h (by decide) with h|h|h
      · rcases digit h (by decide) with h|h|h
        · rcases digit h (by decide) with h|h|h
          · exact ⟨5, 8, by decide, by decide, by decide, leaf 23 770 5 8 h (by unfold Path; decide +kernel)⟩
          · exact ⟨5, 7, by decide, by decide, by decide, leaf 266 4481 5 7 h (by unfold Path; decide +kernel)⟩
          · exact ⟨5, 8, by decide, by decide, by decide, leaf 509 17153 5 8 h (by unfold Path; decide +kernel)⟩
        · exact ⟨4, 6, by decide, by decide, by decide, leaf 104 1313 4 6 h (by unfold Path; decide +kernel)⟩
        · rcases digit h (by decide) with h|h|h
          · exact ⟨5, 8, by decide, by decide, by decide, leaf 185 6230 5 8 h (by unfold Path; decide +kernel)⟩
          · exact ⟨5, 7, by decide, by decide, by decide, leaf 428 7211 5 7 h (by unfold Path; decide +kernel)⟩
          · rcases digit h (by decide) with h|h|h
            · exact ⟨6, 9, by decide, by decide, by decide, leaf 671 30155 6 9 h (by unfold Path; decide +kernel)⟩
            · exact ⟨6, 9, by decide, by decide, by decide, leaf 1400 62921 6 9 h (by unfold Path; decide +kernel)⟩
            · exact ⟨6, 10, by decide, by decide, by decide, leaf 2129 191378 6 10 h (by unfold Path; decide +kernel)⟩
      · exact ⟨3, 5, by decide, by decide, by decide, leaf 50 473 3 5 h (by unfold Path; decide +kernel)⟩
      · rcases digit h (by decide) with h|h|h
        · exact ⟨4, 6, by decide, by decide, by decide, leaf 77 971 4 6 h (by unfold Path; decide +kernel)⟩
        · rcases digit h (by decide) with h|h|h
          · exact ⟨5, 8, by decide, by decide, by decide, leaf 158 5321 5 8 h (by unfold Path; decide +kernel)⟩
          · rcases digit h (by decide) with h|h|h
            · exact ⟨6, 9, by decide, by decide, by decide, leaf 401 18017 6 9 h (by unfold Path; decide +kernel)⟩
            · exact ⟨6, 10, by decide, by decide, by decide, leaf 1130 101570 6 10 h (by unfold Path; decide +kernel)⟩
            · exact ⟨6, 10, by decide, by decide, by decide, leaf 1859 167105 6 10 h (by unfold Path; decide +kernel)⟩
          · exact ⟨5, 8, by decide, by decide, by decide, leaf 644 21707 5 8 h (by unfold Path; decide +kernel)⟩
        · rcases digit h (by decide) with h|h|h
          · exact ⟨5, 7, by decide, by decide, by decide, leaf 239 4025 5 7 h (by unfold Path; decide +kernel)⟩
          · exact ⟨5, 7, by decide, by decide, by decide, leaf 482 8123 5 7 h (by unfold Path; decide +kernel)⟩
          · exact ⟨5, 8, by decide, by decide, by decide, leaf 725 24434 5 8 h (by unfold Path; decide +kernel)⟩
  · exact ⟨1, 0, by decide, by decide, by decide, leaf 8 5 1 0 h (by unfold Path; decide +kernel)⟩

private theorem fixed_pairs (n x : ℕ) (hx : x%3=2) :
    ∃ b, 2*b ≤ 5*n+1 ∧ Normal x n b := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases two : 2 ≤ n
    · obtain ⟨b,hb,y,p,hy⟩ := short2 x hx
      obtain ⟨c,hc,z,q,hz⟩ := ih (n-2) (by omega) y hy
      refine ⟨b+c, by omega, z, ?_, hz⟩
      have pq := p.trans q
      rwa [show 2+(n-2)=n by omega] at pq
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
      · exact ⟨0, by decide, x, ⟨rfl,rfl⟩, hx⟩
      · obtain ⟨b,hb,p⟩ := short1 x hx
        exact ⟨b, by omega, p⟩

private theorem assemble {L p q r : ℕ}
    (small : ∀ n, n < L → ∀ x, x%3=2 → ∃ b, p*b ≤ q*n+r ∧ Normal x n b)
    (block : ∀ x, x%3=2 → ∃ i b, 1 ≤ i ∧ i ≤ L ∧ p*b ≤ q*i ∧ Normal x i b)
    (n x : ℕ) (hx : x%3=2) : ∃ b, p*b ≤ q*n+r ∧ Normal x n b := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases lt : n < L
    · exact small n lt x hx
    obtain ⟨i,b,lo,hi,cb,y,py,hy⟩ := block x hx
    obtain ⟨c,cc,z,pz,hz⟩ := ih (n-i) (by omega) y hy
    have e : i + (n-i) = n := by omega
    have path := py.trans pz
    rw [e] at path
    refine ⟨b+c, ?_, z, path, hz⟩
    calc
      _ = p*b+p*c := mul_add ..
      _ ≤ q*i + (q*(n-i)+r) := Nat.add_le_add cb cc
      _ = q*n+r := by rw [← add_assoc, ← mul_add, e]

/-- The unconditional bound uses only the depth-six tree. -/
theorem third_prefix (n x : ℕ) (hx : x%3=2) :
    ∃ b, 3*b ≤ 5*n+14 ∧ Normal x n b := by
  refine assemble ?_ short6 n x hx
  intro k hk y hy
  obtain ⟨b,hb,p⟩ := fixed_pairs k y hy
  exact ⟨b, by omega, p⟩

/-- The only external input in the half-depth result. All four
quantifiers are bounded. A covered representative may use any length
from one through twenty-four. -/
def Finite24 : Prop :=
  ∀ x : ℕ, x < 3^25 → x%3=2 →
    ∃ i b y : ℕ, 1 ≤ i ∧ i ≤ 24 ∧ 8*b ≤ 9*i ∧ y < 2^51*3^25 ∧
      Path x y i b ∧ y%3 = 2

theorem half_prefix (table : Finite24) (n x : ℕ) (hx : x%3=2) :
    ∃ b, 8*b ≤ 9*n+137 ∧ Normal x n b := by
  refine assemble (L := 24) ?_ ?_ n x hx
  · intro k hk y hy
    obtain ⟨b,hb,p⟩ := third_prefix k y hy
    exact ⟨b, by omega, p⟩
  · intro a ha
    have h : (a % 3^25) % 3 = 2 := by
      rw [Nat.mod_mod_of_dvd a (by decide : 3 ∣ 3^25), ha]
    obtain ⟨i,b,y,lo,hi,cost,_,py,hy⟩ := table (a%3^25) (Nat.mod_lt _ (by decide)) h
    exact ⟨i,b,lo,hi,cost,Normal.extend ⟨y,py,hy⟩ rfl (by omega : i+1 ≤ 25)⟩

/-- Each representative carries an inverse path ending at the trit 2. -/
def Cell (d a b : ℕ) : Prop :=
  a < 3^d ∧ Normal (972*a+67) (d+4) b

theorem start_cell {d a b : ℕ} (ha : a < 3^d)
    (p : Normal (59+864*a) (d+2) b) : Cell d a (1+b) := by
  have first : Path 67 59 2 1 := by unfold Path; decide +kernel
  have pa : Path (972*a+67) (59+864*a) 2 1 := by
    convert first.shift (108*a) using 1 <;> ring
  obtain ⟨y,py,hy⟩ := p
  refine ⟨ha,y,?_,hy⟩
  have pp := pa.trans py
  rwa [show 2+(d+2)=d+4 by omega] at pp

private theorem move {d a b x : ℕ} (p : Path (972*a+67) x (d+4) b) (u : ℕ) :
    Path (972*(a+3^d*u)+67) (x+3*2^(d+4+b+2)*u) (d+4) b := by
  convert p.shift (12*u) using 1
  · rw [pow_add]; ring
  · rw [pow_add (2 : ℕ) (d+4+b) 2]; ring

private theorem trit {x : ℕ} (hx : x%3=2) (e r : ℕ) (hr : r=8 ∨ r=2) :
    ∃ u : ℕ, u < 3 ∧ (x+3*2^e*u)%9 = r := by
  have unit : 2^e % 3 ≠ 0 := by
    induction e with
    | zero => decide
    | succ e ih => rw [pow_succ]; omega
  have cases3 : (x+3*2^e*0)%9 = r ∨ (x+3*2^e*1)%9 = r ∨ (x+3*2^e*2)%9 = r := by
    have ax : x%9=2 ∨ x%9=5 ∨ x%9=8 := by omega
    have bx : 2^e%3=1 ∨ 2^e%3=2 := by omega
    rcases ax with a|a|a <;> rcases bx with b|b <;> rcases hr with c|c <;> omega
  rcases cases3 with h|h|h
  · exact ⟨0,by decide,h⟩
  · exact ⟨1,by decide,h⟩
  · exact ⟨2,by decide,h⟩

private theorem next_cell {d a b x u c : ℕ} (ha : a < 3^d)
    (p : Path (972*a+67) x (d+4) b) (hu : u < 3)
    (q : Normal (x+3*2^(d+4+b+2)*u) 1 c) :
    Cell (d+1) (a+3^d*u) (b+c) := by
  obtain ⟨y,py,hy⟩ := q
  refine ⟨?_,y,?_,hy⟩
  · have h := Nat.mul_le_mul_left (3^d) (show u+1 ≤ 3 from hu)
    rw [Nat.mul_add, Nat.mul_one] at h
    rw [pow_succ]; omega
  · have path := (move p u).trans py
    rwa [show d+4+1=d+1+4 by omega] at path

/-- The residues 8 and 2 modulo 9 cost respectively zero and one
new even departures. The two refined addresses are disjoint. -/
theorem Cell.split {d a b : ℕ} (h : Cell d a b) :
    ∃ l r, l ≠ r ∧ l%3^d=a ∧ r%3^d=a ∧ Cell (d+1) l b ∧ Cell (d+1) r (b+1) := by
  obtain ⟨ha,x,p,hx⟩ := h
  obtain ⟨u,hu,h8⟩ := trit hx (d+4+b+2) 8 (Or.inl rfl)
  obtain ⟨v,hv,h2⟩ := trit hx (d+4+b+2) 2 (Or.inr rfl)
  refine ⟨a+3^d*u,a+3^d*v,?_,?_,?_,?_,?_⟩
  · intro e
    have eq : u=v := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^d) (Nat.add_left_cancel e)
    rw [eq,h2] at h8
    contradiction
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · exact next_cell ha p hu (leaf 8 5 1 0 h8 (by unfold Path; decide +kernel))
  · exact next_cell ha p hv (leaf 2 2 1 1 h2 (by unfold Path; decide +kernel))

private theorem final_odd {x : ℕ} (hx : x%3=2) : ∃ y, 0 < y ∧ Path x y 1 0 := by
  have p : Path 2 1 1 0 := by unfold Path; decide +kernel
  have h := p.shift (x/3)
  have eq : 2+3^1*(x/3) = x := by omega
  rw [eq] at h
  exact ⟨1+2^(1+0)*(x/3), by positivity, h⟩

/-- Realization in Fits only uses the landed CRT lemma at full depth. -/
theorem Cell.realize {N a b : ℕ} (h : Cell N a b) :
    ∃ k, k%3^N=a ∧ Fits N k ∧ ∃ y, 0 < y ∧ Path (972*k+67) y (N+5) b := by
  obtain ⟨ha,x,p,hx⟩ := h
  obtain ⟨u,hu⟩ := SparseReverseBlocks.impose ha (le_refl N)
  have fit := hu 0 (by positivity)
  rw [mul_zero, add_zero] at fit
  have norma : (x+3*2^(N+4+b+2)*u)%3 = 2 := by
    rw [mul_assoc 3, Nat.add_mul_mod_self_left, hx]
  obtain ⟨y,hy,q⟩ := final_odd norma
  refine ⟨a+3^N*u,?_,fit,y,hy,?_⟩
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  · exact (move p u).trans q

private theorem reduce_address {d k a l : ℕ} (hk : k%3^(d+1) = l) (hl : l%3^d=a) :
    k%3^d = a := by
  rw [← hl, ← hk, Nat.mod_mod_of_dvd k (Nat.pow_dvd_pow 3 (by omega : d ≤ d+1))]

/-- Each one bit costs exactly one additional doubling. -/
theorem count_words (t : ℕ) {d a b N : ℕ} (room : d+t = N)
    (h : Cell d a b) (w : ℕ) :
    ∃ F : Finset ℕ, F.card = t.choose w ∧
      ∀ k ∈ F, k%3^d = a ∧ Fits N k ∧
        ∃ y, 0 < y ∧ Path (972*k+67) y (N+5) (b+w) := by
  induction t generalizing d a b w with
  | zero =>
    rw [add_zero] at room
    subst d
    cases w with
    | zero =>
      obtain ⟨k,hk⟩ := h.realize
      refine ⟨{k}, by simp, ?_⟩
      intro l hl
      rw [Finset.mem_singleton.mp hl]
      exact hk
    | succ w => exact ⟨∅, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨l,r,neq,hl,hr,cl,cr⟩ := h.split
    have room' : d+1+t=N := by omega
    cases w with
    | zero =>
      obtain ⟨L,lc,lm⟩ := ih room' cl 0
      refine ⟨L, by simpa using lc, ?_⟩
      intro k hk
      exact ⟨reduce_address (lm k hk).1 hl, (lm k hk).2⟩
    | succ w =>
      obtain ⟨L,lc,lm⟩ := ih room' cl (w+1)
      obtain ⟨R,rc,rm⟩ := ih room' cr w
      have dis : Disjoint R L := by
        refine Finset.disjoint_left.mpr ?_
        intro k kr kl
        exact neq ((lm k kl).1.symm.trans (rm k kr).1)
      refine ⟨R ∪ L, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint dis, rc, lc, Nat.choose_succ_succ]
      · intro k hk
        rcases Finset.mem_union.mp hk with kr|kl
        · refine ⟨reduce_address (rm k kr).1 hr, ?_⟩
          rw [show b+(w+1)=b+1+w by omega]
          exact (rm k kr).2
        · exact ⟨reduce_address (lm k kl).1 hl, (lm k kl).2⟩

/-- The integer price test with enough slack for all N ≥ 3200. -/
private theorem price {i b : ℕ} (budget : 53*(21+b) ≤ 31*i) :
    5308443 * 2^(i+b) ≤ 4 * 3^i := by
  have main : 2^(21+(i+b)) ≤ 3^i := by
    have higher : (2^(21+(i+b)))^53 ≤ ((3 : ℕ)^i)^53 := by
      calc
        _ = 2^((21+(i+b))*53) := (pow_mul ..).symm
        _ ≤ 2^(84*i) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2^84)^i := pow_mul ..
        _ ≤ (3^53)^i := Nat.pow_le_pow_left (by decide +kernel) _
        _ = (3^i)^53 := by rw [← pow_mul, ← pow_mul, mul_comm]
    apply Nat.le_of_not_gt
    intro rev
    exact (Nat.not_lt_of_le higher) (Nat.pow_lt_pow_left rev (by decide))
  calc
    _ ≤ 4 * 2^21 * 2^(i+b) := Nat.mul_le_mul_right _ (by decide)
    _ = 4 * 2^(21+(i+b)) := by rw [pow_add (2 : ℕ) 21, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left 4 main

/-- The clock and the slope are for the actual shortcut orbit. -/
def Paid (N k : ℕ) : Prop :=
  Fits N k ∧ ∃ y j, 0 < y ∧ shortcutStep^[j] y = 972*k+67 ∧
    shortcutOddCount j y = N+5 ∧ 5308443*2^j ≤ 4*shortcutSlope j y

/-- A single finite set witnesses the asserted number of distinct buyers. -/
def Across (N d a : ℕ) : Prop :=
  ∃ F : Finset ℕ, F.card = (N-d).choose (N/100) ∧
    ∀ k ∈ F, k%3^d = a ∧ Paid N k ∧ TriplingMersenneSupport.S (10+144*k)

theorem Cell.pay {N d a b : ℕ} (cell : Cell d a b) (room : d ≤ N)
    (budget : 53*(21+(b+N/100)) ≤ 31*(N+5)) : Across N d a := by
  obtain ⟨F,fc,fm⟩ := count_words (N-d) (show d+(N-d)=N by omega) cell (N/100)
  refine ⟨F,fc,?_⟩
  intro k hk
  obtain ⟨addr,fit,y,hy,py⟩ := fm k hk
  have sparse := FitsCylinderSparse.oorWitness_S (FitsCylinderSparse.fits_oorWitness fit)
  refine ⟨addr,⟨fit,y,_,hy,py.1,?_,?_⟩,sparse.2⟩
  · have eq := py.2
    rw [shortcutSlope_eq_three_pow] at eq
    exact Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp eq.le)
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp eq.ge)
  · rw [py.2]
    exact price budget

/-- Unconditional projection onto every address at a third of the depth. -/
theorem every_third {N a : ℕ} (hn : 3200 ≤ N) (ha : a < 3^(N/3)) :
    Across N (N/3) a := by
  obtain ⟨b,hb,p⟩ := third_prefix (N/3+2) (59+864*a) (by omega)
  exact (start_cell ha p).pay (N := N) (by omega) (by omega)

/-- Projection at half depth, conditional only on the finite block table. -/
theorem every_half (table : Finite24) {N a : ℕ} (hn : 3200 ≤ N)
    (ha : a < 3^(N/2)) : Across N (N/2) a := by
  obtain ⟨b,hb,p⟩ := half_prefix table (N/2+2) (59+864*a) (by omega)
  exact (start_cell ha p).pay (N := N) (by omega) (by omega)

private theorem invariant {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j x : ℕ) :
    P x ↔ P (shortcutStep^[j] x) := by
  induction j generalizing x with
  | zero => exact Iff.rfl
  | succ j ih =>
    rw [iterate_succ_apply]
    exact (hp x).trans (ih _)

private theorem high_arm (k : ℕ) :
    shortcutStep^[2] (9*(10+144*k)-1) = 972*k+67 := by
  rw [show 9*(10+144*k)-1 = 89+2^2*(324*k) by omega, shortcutIterate_add_pow,
    show shortcutStep^[2] 89 = 67 by decide +kernel,
    show shortcutSlope 2 89 = 3 by decide +kernel]
  omega

/-- Both labels are purchased at V from the actual sparse Below. -/
theorem paid_step : OneFamilyResidual.StepOn
    (fun B => ∃ N k, B = 10+144*k ∧ Paid N k) := by
  intro P hp B _ hs h below
  obtain ⟨N,k,rfl,fit,y,j,hy,hj,_,bound⟩ := h
  have small : 196609*y ≤ 10+144*k := by
    have base := shortcutSlope_mul_le_shortcutIterate j y
    rw [hj] at base
    have c : shortcutSlope j y * (27*(196609*y)) ≤
        shortcutSlope j y * (27*(10+144*k)) := by
      calc
        _ = 5308443 * (shortcutSlope j y * y) := by ring
        _ ≤ 5308443 * (2^j * (972*k+67)) := Nat.mul_le_mul_left _ base
        _ = (5308443*2^j)*(972*k+67) := by ring
        _ ≤ (4*shortcutSlope j y)*(972*k+67) := Nat.mul_le_mul_right _ bound
        _ = shortcutSlope j y * (4*(972*k+67)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have d := Nat.le_of_mul_le_mul_left c (shortcutSlope_pos j y)
    omega
  have hi := OneFamilyStepBridge.labels_of_sparse_below hp hs below hy small
  obtain ⟨pos,lt⟩ := SparseReverseClock.low (N := N) (k := k) fit
  have lo := OneFamilyStepBridge.labels_of_sparse_below hp hs below pos lt.le
  have join := invariant hp j y
  rw [hj] at join
  have up := invariant hp 2 (9*(10+144*k)-1)
  rw [high_arm] at up
  exact ((invariant hp 81 (10+144*k)).trans lo).trans
    ((hi.symm.trans join).trans up.symm)

end CollatzConjecture.FitsTernaryBuyers
