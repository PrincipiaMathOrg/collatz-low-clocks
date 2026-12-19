import Collatz.Community.Ledger.SignedAffinePairMerger

/-!
A finite signed comparison after the protected single-even exit.
p, n, z mean positive, negative, zero in the two signed coordinates.
The state (b,d) expresses 3^max(-b,0) X = 3^max(b,0) Y + d.
Discarding a transition makes no assertion of nonmeeting.
-/
namespace CollatzConjecture.SignedPairRenewal
open Function BalancedAlternatingDonors SignedAffinePairMerger
set_option autoImplicit false
set_option maxHeartbeats 3600000

inductive Node where
  | hit | dead
  | p1p2 | p1p1 | p2p2 | p2p1 | p2n1 | p1n1 | p1n2 | z0n1
  | n1n2 | n1n1 | n2n2 | n2n1 | n2p1 | n1p1 | n1p2 | z0p1

  deriving DecidableEq
open Node

def edge : Node → Bool → Node
  | hit, _ => hit
  | dead, _ => dead
  | p1p2, bit => if bit then p1p2 else p1p1
  | p1p1, bit => if bit then p2p2 else hit
  | p2p2, bit => if bit then p2n1 else p2p1
  | p2p1, bit => if bit then dead else p1n1
  | p2n1, bit => if bit then dead else p1n2
  | p1n1, bit => if bit then p2n1 else z0n1
  | p1n2, bit => if bit then dead else p1n1
  | z0n1, bit => if bit then p1n1 else n1n2
  | n1n2, bit => if bit then n1n2 else n1n1
  | n1n1, bit => if bit then hit else n2n2
  | n2n2, bit => if bit then n2p1 else n2n1
  | n2n1, bit => if bit then n1p1 else dead
  | n2p1, bit => if bit then n1p2 else dead
  | n1p1, bit => if bit then z0p1 else n2p1
  | n1p2, bit => if bit then dead else n1p1
  | z0p1, bit => if bit then p1p2 else n1p1

def valid (x y : ℕ) : Node → Prop
  | hit => x=y
  | dead => True
  | p1p2 => 1*x + 0 = 3*y + 2
  | p1p1 => 1*x + 0 = 3*y + 1
  | p2p2 => 1*x + 0 = 9*y + 2
  | p2p1 => 1*x + 0 = 9*y + 1
  | p2n1 => 1*x + 1 = 9*y + 0
  | p1n1 => 1*x + 1 = 3*y + 0
  | p1n2 => 1*x + 2 = 3*y + 0
  | z0n1 => 1*x + 1 = 1*y + 0
  | n1n2 => 3*x + 2 = 1*y + 0
  | n1n1 => 3*x + 1 = 1*y + 0
  | n2n2 => 9*x + 2 = 1*y + 0
  | n2n1 => 9*x + 1 = 1*y + 0
  | n2p1 => 9*x + 0 = 1*y + 1
  | n1p1 => 3*x + 0 = 1*y + 1
  | n1p2 => 3*x + 0 = 1*y + 2
  | z0p1 => 1*x + 0 = 1*y + 1

def oddBit (x : ℕ) : Bool := decide (¬Even x)

theorem edge_sound (s : Node) (x y : ℕ) (h : valid x y s) :
    valid (shortcutStep x) (shortcutStep y) (edge s (oddBit x)) := by
  cases s <;> simp only [oddBit, edge, valid, shortcutStep, Nat.even_iff,
    decide_eq_true_eq] at h ⊢ <;> split_ifs <;> try dsimp only [valid]
  all_goals omega

def walk : ℕ → Node → ℕ → Node
  | 0,s,_ => s
  | j+1,s,x => walk j (edge s (oddBit x)) (shortcutStep x)

theorem walk_sound (j x y : ℕ) (s : Node) (h : valid x y s) :
    valid (shortcutStep^[j] x) (shortcutStep^[j] y) (walk j s x) := by
  induction j generalizing s x y with
  | zero => exact h
  | succ j ih =>
    rw [walk,iterate_succ_apply,iterate_succ_apply]
    exact ih _ _ _ (edge_sound _ _ _ h)

def weight : Node → ℕ
  | hit => 37
  | dead => 0
  | p1p2 => 20
  | p1p1 => 20
  | p2p2 => 3
  | p2p1 => 4
  | p2n1 => 2
  | p1n1 => 8
  | p1n2 => 4
  | z0n1 => 14
  | n1n2 => 20
  | n1n1 => 20
  | n2n2 => 3
  | n2n1 => 4
  | n2p1 => 2
  | n1p1 => 8
  | n1p2 => 4
  | z0p1 => 14

def unpaid : Node → ℕ
  | hit | dead => 0
  | p1p2 => 34
  | p1p1 => 20
  | p2p2 => 25
  | p2p1 => 24
  | p2n1 => 15
  | p1n1 => 38
  | p1n2 => 24
  | z0n1 => 45
  | n1n2 => 34
  | n1n1 => 20
  | n2n2 => 25
  | n2n1 => 24
  | n2p1 => 15
  | n1p1 => 38
  | n1p2 => 24
  | z0p1 => 45

def paid (s : Node) : ℕ := if s = hit then 1 else 0

theorem balance (s : Node) :
    weight (edge s false) + weight (edge s true) = 2 * weight s := by
  cases s <;> decide

theorem contraction (s : Node) :
    5*(unpaid (edge s false) + unpaid (edge s true)) ≤ 8 * unpaid s := by
  cases s <;> decide

theorem sandwich (s : Node) :
    37*paid s ≤ weight s ∧ weight s ≤ 37*paid s + unpaid s := by
  cases s <;> decide

/-- The number of hits, or more generally the sum of a terminal weight,
over every member of an arithmetic progression of length 2^j. -/
def total (f : Node → ℕ) (j : ℕ) (s : Node) (x d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2^j), f (walk j s (x+d*i))

private theorem interleave (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range (2*n), f i) =
    (∑ i ∈ Finset.range n, f (2*i)) + (∑ i ∈ Finset.range n, f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      ih,Finset.sum_range_succ,Finset.sum_range_succ]
    omega

private theorem branch (f : Node → ℕ) (j : ℕ) (s : Node) (x d : ℕ) :
    (∑ i ∈ Finset.range (2^j), f (walk (j+1) s (x+2*(d*i)))) =
    total f j (edge s (oddBit x)) (shortcutStep x) ((if Even x then 1 else 3)*d) := by
  unfold total
  apply Finset.sum_congr rfl
  intro i hi
  have he : Even (x+2*(d*i)) ↔ Even x := by simp only [Nat.even_iff]; omega
  have hs : shortcutStep (x+2*(d*i)) =
      shortcutStep x + (if Even x then 1 else 3)*d*i := by
    simp only [shortcutStep,he]
    split_ifs <;> ring_nf <;> omega
  rw [walk,hs]
  simp only [oddBit,he]

/-- Every odd stride gives the same two children, in one of two orders. -/
theorem split_total (j : ℕ) (s : Node) (x d : ℕ) (hd : Odd d) :
    ∃ u v : ℕ, ∀ f : Node → ℕ,
      total f (j+1) s x d =
        total f j (edge s false) u d + total f j (edge s true) v (3*d) := by
  have h : ∀ f, total f (j+1) s x d =
      total f j (edge s (oddBit x)) (shortcutStep x) ((if Even x then 1 else 3)*d) +
      total f j (edge s (oddBit (x+d))) (shortcutStep (x+d)) ((if Even (x+d) then 1 else 3)*d) := by
    intro f
    rw [total,pow_succ',interleave,←branch,←branch]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [show x+d*(2*i)=x+2*(d*i) by ring]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [show x+d*(2*i+1)=x+d+2*(d*i) by ring]
  obtain ⟨k,hk⟩ := hd
  by_cases he : Even x
  · have ho : ¬Even (x+d) := by rw [Nat.even_iff] at he ⊢; omega
    refine ⟨shortcutStep x,shortcutStep (x+d),fun f => ?_⟩
    simpa only [oddBit,he,ho,ite_true,ite_false,one_mul,not_true_eq_false,
      not_false_eq_true,decide_true,decide_false] using h f
  · have ho : Even (x+d) := by rw [Nat.even_iff] at he ⊢; omega
    refine ⟨shortcutStep (x+d),shortcutStep x,fun f => ?_⟩
    rw [h,add_comm]
    simp [oddBit,he,ho]

theorem exact_total (j : ℕ) (s : Node) (x d : ℕ) (hd : Odd d) :
    total weight j s x d = 2^j * weight s := by
  induction j generalizing s x d with
  | zero => simp [total,walk]
  | succ j ih =>
    obtain ⟨u,v,h⟩ := split_total j s x d hd
    rw [h,ih _ _ _ hd,ih _ _ _ ((show Odd (3:ℕ) by decide).mul hd),
      ← Nat.mul_add,balance,pow_succ,Nat.mul_assoc]

theorem unpaid_bound (j : ℕ) (s : Node) (x d : ℕ) (hd : Odd d) :
    5^j * total unpaid j s x d ≤ 8^j * unpaid s := by
  induction j generalizing s x d with
  | zero => simp [total,walk]
  | succ j ih =>
    obtain ⟨u,v,h⟩ := split_total j s x d hd
    rw [h]
    have a := ih (edge s false) u d hd
    have b := ih (edge s true) v _ ((show Odd (3:ℕ) by decide).mul hd)
    rw [pow_succ,pow_succ]
    calc
      _ = 5*(5^j*total unpaid j (edge s false) u d +
           5^j*total unpaid j (edge s true) v (3*d)) := by ring
      _ ≤ 5*(8^j*unpaid (edge s false)+8^j*unpaid (edge s true)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add a b)
      _ = 8^j*(5*(unpaid (edge s false)+unpaid (edge s true))) := by ring
      _ ≤ 8^j*(8*unpaid s) := Nat.mul_le_mul_left _ (contraction s)
      _ = _ := by ring

/-- A deterministic estimate over any odd progression. -/
theorem frequency (j : ℕ) (s : Node) (x d : ℕ) (hd : Odd d) :
    37*total paid j s x d ≤ 2^j*weight s ∧
    5^j*(2^j*weight s) ≤ 5^j*(37*total paid j s x d) + 8^j*unpaid s := by
  have h1 : 37*total paid j s x d ≤ total weight j s x d := by
    unfold total
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => (sandwich _).1
  have h2 : total weight j s x d ≤ 37*total paid j s x d + total unpaid j s x d := by
    unfold total
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => (sandwich _).2
  rw [exact_total j s x d hd] at h1 h2
  refine ⟨h1,?_⟩
  have h3 := Nat.mul_le_mul_left (5^j) h2
  rw [Nat.mul_add] at h3
  exact h3.trans (Nat.add_le_add_left (unpaid_bound j s x d hd) _)

def source (t : ℕ) := 2^46*(8*(44+54*t)+3)-1
def smaller (t : ℕ) := 2^45*(8*(44+54*t)+3)-1
def start : ℕ := 9*((3^45*355-9)/16)+5

theorem entry (t : ℕ) :
    shortcutStep^[50] (source t) = start + 3^50*t ∧
    valid (start+3^50*t) (shortcutStep^[49] (smaller t)) p1n1 := by
  let u := 8*(44+54*t)+3
  let r := (3^45*355-9)/16 + 3^48*t
  have h0 : 3^45*u=16*r+9 := by unfold u r; omega
  have h1 : 3^46*u-1=48*r+26 := by omega
  have h2 : 3^45*u-1=16*r+8 := by omega
  have ex : shortcutStep^[4] (48*r+26)=9*r+5 := by
    have e1 : shortcutStep (48*r+26)=24*r+13 := by
      simp only [shortcutStep,Nat.even_iff]; split <;> omega
    have e2 : shortcutStep (24*r+13)=36*r+20 := by
      simp only [shortcutStep,Nat.even_iff]; split <;> omega
    have e3 : shortcutStep (36*r+20)=18*r+10 := by
      simp only [shortcutStep,Nat.even_iff]; split <;> omega
    change shortcutStep (shortcutStep (shortcutStep (shortcutStep _)))=_
    rw [e1,e2,e3]; simp only [shortcutStep,Nat.even_iff]; split <;> omega
  have ey : shortcutStep^[4] (16*r+8)=3*r+2 := by
    have e1 : shortcutStep (16*r+8)=8*r+4 := by
      simp only [shortcutStep,Nat.even_iff]; split <;> omega
    have e2 : shortcutStep (8*r+4)=4*r+2 := by
      simp only [shortcutStep,Nat.even_iff]; split <;> omega
    have e3 : shortcutStep (4*r+2)=2*r+1 := by
      simp only [shortcutStep,Nat.even_iff]; split <;> omega
    change shortcutStep (shortcutStep (shortcutStep (shortcutStep _)))=_
    rw [e1,e2,e3]; simp only [shortcutStep,Nat.even_iff]; split <;> omega
  have eu : 0<u := by unfold u; omega
  change shortcutStep^[4+46] (2^46*u-1) = _ ∧
    valid _ (shortcutStep^[4+45] (2^45*u-1)) p1n1
  rw [iterate_add_apply,iterate_add_apply,all_odd_prefix _ _ eu,
    all_odd_prefix _ _ eu,h1,h2,ex,ey,valid]
  unfold start r
  omega

theorem paid_meeting (j t : ℕ)
    (h : walk j p1n1 (start+3^50*t) = hit) :
    MixedShortcutCandidate (source t) ∧ MeetsSmaller (source t) := by
  obtain ⟨hx,hy⟩ := entry t
  have ha := walk_sound j _ _ _ hy
  rw [h,valid,←hx,←iterate_add_apply,←iterate_add_apply] at ha
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (j+50) (source t)
  obtain ⟨k,hk⟩ := exists_collatzIterate_eq_shortcutIterate (j+49) (smaller t)
  refine ⟨sector_candidate _ (by omega),smaller t,i,k,?_,?_,hi.trans (ha.trans hk.symm)⟩
  · unfold smaller; omega
  · unfold smaller source; omega

def covered (j : ℕ) : Finset ℕ :=
  (Finset.range (2^j)).filter fun t => walk j p1n1 (start+3^50*t) = hit

theorem covered_closed (j t : ℕ) (h : t ∈ covered j) :
    MixedShortcutCandidate (source t) ∧ MeetsSmaller (source t) :=
  paid_meeting j t (Finset.mem_filter.mp h).2

theorem protected_frequency (j : ℕ) :
    37*(covered j).card ≤ 2^j*8 ∧
    5^j*(2^j*8) ≤ 5^j*(37*(covered j).card) + 8^j*38 := by
  have h : (covered j).card = total paid j p1n1 start (3^50) := by
    simp only [covered,total,paid,Finset.sum_boole,Nat.cast_id]
  rw [h]
  exact frequency j p1n1 start (3^50) ((show Odd (3:ℕ) by decide).pow)

def number : ℕ → Node → ℕ
  | 0,s => paid s
  | j+1,s => number j (edge s false) + number j (edge s true)

theorem exact_count (j : ℕ) (s : Node) (x d : ℕ) (hd : Odd d) :
    total paid j s x d = number j s := by
  induction j generalizing s x d with
  | zero => simp [total,walk,number]
  | succ j ih =>
    obtain ⟨u,v,h⟩ := split_total j s x d hd
    rw [h,ih _ _ _ hd,ih _ _ _ ((show Odd (3:ℕ) by decide).mul hd),number]


private def push (f : Node → ℕ) (s : Node) := f (edge s false)+f (edge s true)

private theorem nsucc (j : ℕ) : number (j+1) = push (number j) := by
  funext s
  rfl

private def vec (z a b c d e f g h : ℕ) : Node → ℕ
  | hit => z
  | dead => 0
  | p1p2 | n1n2 => a
  | p1p1 | n1n1 => b
  | p2p2 | n2n2 => c
  | p2p1 | n2n1 => d
  | p2n1 | n2p1 => e
  | p1n1 | n1p1 => f
  | p1n2 | n1p2 => g
  | z0n1 | z0p1 => h

private theorem propagate (z a b c d e f g h : ℕ) :
    push (vec z a b c d e f g h) =
      vec (z+z) (b+a) (z+c) (d+e) (f+0) (g+0) (h+e) (f+0) (a+f) := by
  funext s
  cases s <;> simp [push,edge,vec,add_comm]

private theorem exact_blocks :
    number 16 p1n1 = 13702 ∧ number 13 p1n1 = 1647 ∧ number 11 p1n1 = 392 ∧
    number 10 p1n1 = 189 ∧ number 9 p1n1 = 90 ∧ number 8 p1n1 = 42 ∧
    number 6 p1n1 = 8 ∧ number 5 p1n1 = 3 := by
  have h0 : number 0 = vec 1 0 0 0 0 0 0 0 0 := by
    funext s
    cases s <;> rfl
  have h1 : number 1 = vec 2 0 1 0 0 0 0 0 0 := by
    rw [nsucc 0,h0,propagate]
  have h2 : number 2 = vec 4 1 2 0 0 0 0 0 0 := by
    rw [nsucc 1,h1,propagate]
  have h3 : number 3 = vec 8 3 4 0 0 0 0 0 1 := by
    rw [nsucc 2,h2,propagate]
  have h4 : number 4 = vec 16 7 8 0 0 0 1 0 3 := by
    rw [nsucc 3,h3,propagate]
  have h5 : number 5 = vec 32 15 16 0 1 0 3 1 8 := by
    rw [nsucc 4,h4,propagate]
  have h6 : number 6 = vec 64 31 32 1 3 1 8 3 18 := by
    rw [nsucc 5,h5,propagate]
  have h7 : number 7 = vec 128 63 65 4 8 3 19 8 39 := by
    rw [nsucc 6,h6,propagate]
  have h8 : number 8 = vec 256 128 132 11 19 8 42 19 82 := by
    rw [nsucc 7,h7,propagate]
  have h9 : number 9 = vec 512 260 267 27 42 19 90 42 170 := by
    rw [nsucc 8,h8,propagate]
  have h10 : number 10 = vec 1024 527 539 61 90 42 189 90 350 := by
    rw [nsucc 9,h9,propagate]
  have h11 : number 11 = vec 2048 1066 1085 132 189 90 392 189 716 := by
    rw [nsucc 10,h10,propagate]
  have h12 : number 12 = vec 4096 2151 2180 279 392 189 806 392 1458 := by
    rw [nsucc 11,h11,propagate]
  have h13 : number 13 = vec 8192 4331 4375 581 806 392 1647 806 2957 := by
    rw [nsucc 12,h12,propagate]
  have h14 : number 14 = vec 16384 8706 8773 1198 1647 806 3349 1647 5978 := by
    rw [nsucc 13,h13,propagate]
  have h15 : number 15 = vec 32768 17479 17582 2453 3349 1647 6784 3349 12055 := by
    rw [nsucc 14,h14,propagate]
  have h16 : number 16 = vec 65536 35061 35221 4996 6784 3349 13702 6784 24263 := by
    rw [nsucc 15,h15,propagate]

  simp only [h16,h13,h11,h10,h9,h8,h6,h5,vec,and_self]

theorem count_eq (j : ℕ) : (covered j).card = number j p1n1 := by
  have h : (covered j).card = total paid j p1n1 start (3^50) := by
    simp only [covered,total,paid,Finset.sum_boole,Nat.cast_id]
  exact h.trans (exact_count j p1n1 start _ ((show Odd (3:ℕ) by decide).pow))

theorem count16 : (covered 16).card = 13702 :=
  (count_eq 16).trans exact_blocks.1

private theorem paid_later (j l x : ℕ) (s : Node) :
    paid (walk j s x) ≤ paid (walk (j+l) s x) := by
  induction j generalizing x s with
  | zero =>
    rw [zero_add,walk]
    by_cases hs : s=hit
    · subst s
      have hx : ∀ a b, walk a hit b = hit := by
        intro a
        induction a with
        | zero => intro b; rfl
        | succ a ih => intro b; exact ih _
      rw [hx]
    · simp [paid,hs]
  | succ j ih =>
    rw [Nat.succ_add,walk,walk]
    exact ih _ _

def C (n : ℕ) :=
  ∑ t ∈ Finset.range n, paid (walk 16 p1n1 (start+3^50*t))

private theorem next_block (n j : ℕ) (hj : j≤16) :
    C n + number j p1n1 ≤ C (n+2^j) := by
  unfold C
  rw [Finset.sum_range_add]
  apply Nat.add_le_add_left
  rw [← exact_count j p1n1 (start+3^50*n) (3^50) ((show Odd (3:ℕ) by decide).pow)]
  unfold total
  apply Finset.sum_le_sum
  intro i hi
  rw [Nat.mul_add,← Nat.add_assoc]
  have h := paid_later j (16-j) (start+3^50*n+3^50*i) p1n1
  rw [Nat.add_sub_of_le hj] at h
  exact h

def bounded : Finset ℕ :=
  (Finset.range 77672).filter fun t => walk 16 p1n1 (start+3^50*t) = hit

private theorem block_estimate (G H : ℕ → ℕ)
    (inc : ∀ n j : ℕ, j≤16 → G n + H j ≤ G (n+2^j))
    (values : H 16=13702 ∧ H 13=1647 ∧ H 11=392 ∧ H 10=189 ∧ H 9=90 ∧
      H 8=42 ∧ H 6=8 ∧ H 5=3) : 16073 ≤ G 77672 := by
  obtain ⟨v16,v13,v11,v10,v9,v8,v6,v5⟩ := values
  have a := inc 0 16 (by decide)
  have b := inc 65536 13 (by decide)
  have c := inc 73728 11 (by decide)
  have d := inc 75776 10 (by decide)
  have e := inc 76800 9 (by decide)
  have f := inc 77312 8 (by decide)
  have g := inc 77568 6 (by decide)
  have h := inc 77632 5 (by decide)
  have i := inc 77664 3 (by decide)
  norm_num only [Nat.reducePow,Nat.reduceAdd] at a b c d e f g h i
  omega

private theorem card_C (n : ℕ) :
    C n = ((Finset.range n).filter fun t => walk 16 p1n1 (start+3^50*t) = hit).card := by
  simp only [C,paid,Finset.sum_boole,Nat.cast_id]

theorem bounded_count : 16073 ≤ bounded.card :=
  le_trans (block_estimate C (fun j => number j p1n1) next_block exact_blocks)
    (le_of_eq (card_C 77672))

theorem bounded_closed (t : ℕ) (h : t ∈ bounded) :
    source t < 2^71 ∧ MixedShortcutCandidate (source t) ∧ MeetsSmaller (source t) := by
  obtain ⟨hu,hp⟩ := Finset.mem_filter.mp h
  refine ⟨?_,paid_meeting 16 t hp⟩
  rw [Finset.mem_range] at hu
  unfold source
  omega

theorem source_injective : Function.Injective source := by
  intro i j heq
  unfold source at heq
  omega

theorem residual_count :
    ∃ S : Finset ℕ, 16073 ≤ S.card ∧ ∀ n ∈ S,
      0 < n ∧ n < 2^71 ∧ MixedShortcutCandidate n ∧ MeetsSmaller n := by
  refine ⟨bounded.image source,?_,?_⟩
  · rw [Finset.card_image_of_injective _ source_injective]
    exact bounded_count
  · intro n hn
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hn
    exact ⟨by unfold source; omega,bounded_closed t ht⟩

#print axioms count16
#print axioms residual_count
#print axioms exact_count
#print axioms edge_sound
#print axioms walk_sound
#print axioms frequency
#print axioms entry
#print axioms paid_meeting
#print axioms protected_frequency
end CollatzConjecture.SignedPairRenewal
