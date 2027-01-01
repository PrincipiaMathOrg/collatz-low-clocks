import Collatz.Community.Ledger.ShortcutBasics
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Affine rigidity for moving observations of a paired row

The graph argument from n-1dd0d8c588, extending n-932a06915c.
Theorem `synchronize` compares the times of two bounded-gap samplings.
Theorem `moving_cuts` classifies all positive finite affine libraries,
assuming every finite binary word occurs on the input row. Choices may
depend on the entire orbit. Neither the full-language assumption nor
the existence of the correspondence is asserted for general escapes.
-/

namespace CollatzConjecture.PairedChart

def count (y : ℕ) : ℕ := match y with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | _ => 3

def fee (y : ℕ) : ℕ := match y with
  | 0 => 0
  | 1 => 7
  | 2 => 2
  | 3 => 5
  | 4 => 4
  | 5 => 1
  | 6 => 10
  | _ => 19

def bit (b : Bool) : ℕ := if b then 1 else 0

def row (a d : Fin 64) (b : Bool) : ℕ := (128-d.val-a.val*bit b)%8

def high (a d : Fin 64) : Prop := ∀ b, 2 ≤ count (row a d b)
instance (a d : Fin 64) : Decidable (high a d) := by unfold high; infer_instance

/-- A periodic residue for a rational with odd denominator. -/
def Rep (x : ℚ) (r : Fin 64) : Prop :=
  ∃ n m : ℤ, m%2=1 ∧ x*m=n ∧ (n-m*(r.val:ℤ))%64=0

structure Graph (ι : Type) where
  A : ι → ℚ
  D : ι → ℚ
  next : ι → Bool → ι
  a : ι → Fin 64
  d : ι → Fin 64
  pos : ∀ i, 0 < A i
  odd : ∀ i, (a i).val%2=1
  repA : ∀ i, Rep (A i) (a i)
  repD : ∀ i, Rep (D i) (d i)
  slope : ∀ i b, 9*A (next i b) = 3^(count (row (a i) (d i) b))*A i
  offset : ∀ i b, 8*D (next i b) = 3^(count (row (a i) (d i) b))*D i +
    A (next i b)*(bit b:ℚ) - fee (row (a i) (d i) b)
  connected : ∀ S : ι → Prop, (∃ i, S i) → (∀ i b, S i → S (next i b)) → ∀ i, S i

variable {ι : Type}
def Graph.Minimal (g : Graph ι) (i : ι) := ∀ j, g.A i ≤ g.A j
def Graph.y (g : Graph ι) (i : ι) (b : Bool) := row (g.a i) (g.d i) b
def Graph.v (g : Graph ι) (i : ι) := (g.D i-1)/g.A i

end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart

variable {ι : Type}

private theorem correction {y : ℕ} (hy : y < 8) :
    0 ≤ 8 + (fee y : ℚ) - 3^count y ∧
    8 + (fee y : ℚ) - 3^count y ≤ 9 ∧
    (8 + (fee y : ℚ) - 3^count y = 0 → count y = 3) := by
  interval_cases y <;> norm_num [count, fee]

/-- The affine correction for one triple, normalized by its terminal slope. -/
theorem Graph.value_step (g : Graph ι) (i : ι) (b : Bool) :
    9*(g.v i + bit b) = 8*(g.v (g.next i b) + bit b) +
      (8 + (fee (g.y i b):ℚ) - 3^count (g.y i b))/g.A (g.next i b) := by
  have norm (k : ι) : g.A k * g.v k = g.D k - 1 := by
    exact mul_div_cancel₀ _ (g.pos k).ne'
  have hs : 9 * g.A (g.next i b) = 3^count (g.y i b) * g.A i := g.slope i b
  have hd : 8 * g.D (g.next i b) = 3^count (g.y i b) * g.D i +
      g.A (g.next i b) * (bit b : ℚ) - fee (g.y i b) := g.offset i b
  apply mul_left_cancel₀ (g.pos (g.next i b)).ne'
  rw [mul_add (g.A _) (8*_ ) _,mul_div_cancel₀ _ (g.pos _).ne']
  linarith only [hd, congrArg (fun x : ℚ => x * g.v i) hs,
    congrArg (fun x : ℚ => 3^count (g.y i b) * x) (norm i), norm (g.next i b)]

variable [Finite ι]

/-- A zero minimum would pass to another minimum with three times the slope. -/
theorem Graph.v_pos (g : Graph ι) (i : ι) : 0 < g.v i := by
  obtain ⟨k,_,hk⟩ := Set.exists_min_image Set.univ g.v (Set.finite_univ : (Set.univ : Set ι).Finite)
    ⟨i, Set.mem_univ _⟩
  obtain ⟨n,hn,maximal⟩ := Set.exists_max_image {l | g.v l = g.v k} g.A (Set.toFinite _)
    ⟨k,rfl⟩
  change g.v n = g.v k at hn
  have minimal (l : ι) : g.v n ≤ g.v l := hn.trans_le (hk l (Set.mem_univ _))
  apply lt_of_lt_of_le _ (minimal i)
  have hs := g.value_step n false
  simp only [bit, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, add_zero] at hs
  have hy : g.y n false < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨nonneg,_,zero⟩ := correction hy
  have pos := g.pos (g.next n false)
  have dn := div_nonneg nonneg pos.le
  have up := minimal (g.next n false)
  by_contra! neg
  have eq : g.v (g.next n false) = g.v k := by linarith only [neg,hs,dn,up,hn]
  have bound := maximal (g.next n false) eq
  have hcount : count (g.y n false) = 3 := by
    apply zero
    apply (div_eq_zero_iff.mp (show
      (8 + (fee (g.y n false):ℚ) - 3^count (g.y n false))/g.A (g.next n false) = 0
      by linarith only [neg,hs,dn,up])).resolve_right pos.ne'
  have slope : 9 * g.A (g.next n false) = 3^count (g.y n false) * g.A n := g.slope _ _
  rw [hcount] at slope
  linarith only [slope,bound,g.pos n]

/-- The maximum of v+1 is bounded on the 1-edge by the smallest slope. -/
theorem Graph.v_max (g : Graph ι) {i : ι} (m : g.Minimal i) (j : ι) :
    g.v j + 1 ≤ 9/g.A i := by
  obtain ⟨n,_,maximal⟩ := Set.exists_max_image Set.univ g.v (Set.finite_univ : (Set.univ : Set ι).Finite)
    ⟨j, Set.mem_univ _⟩
  have hs := g.value_step n true
  simp only [bit, ↓reduceIte, Nat.cast_one] at hs
  have hy : g.y n true < 8 := Nat.mod_lt _ (by decide)
  have upper := (correction hy).2.1
  have h := div_le_div₀ (show (0:ℚ) ≤ 9 by norm_num) upper (g.pos i) (m (g.next n true))
  linarith only [hs,h,maximal (g.next n true) (Set.mem_univ _), maximal j (Set.mem_univ _)]


end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def pair (a d : Fin 64) : ℕ × ℕ := (row a d false,row a d true)
def low (d : Fin 64) : Fin 64 := ⟨d.val%8,by omega⟩
def dest (a d : Fin 64) (b : Bool) : Fin 64 :=
  ⟨((9*d.val+64+a.val*bit b-fee (row a d b))/8)%8,by omega⟩

theorem reduce_high : ∀ a d, high a d → high a (low d) := by decide +kernel

/-- Only the two odd residue classes 1 and 7 could admit a triple of
three odd steps out of a minimum-slope state. -/
theorem first_pass : ∀ a d : Fin 64, a.val%2=1 → high a d →
    (a.val%8=1 → pair a d=(7,6)) ∧ (a.val%8=7 → pair a d=(6,7)) ∧
    (a.val%8≠1 → a.val%8≠7 → ∀ b, count (row a d b)=2) := by
  decide +kernel

/-- At fixed odd slope, the next two residues determine both triples. -/
def fixed (a : Fin 64) : ℕ × ℕ :=
  match a.val with
  | 3 | 27 | 43 => (1,6)
  | 5 | 29 | 45 => (3,6)
  | 19 | 35 | 59 => (6,3)
  | _ => (6,1)

theorem second_pass : ∀ a d : Fin 64, a.val%2=1 →
    (∀ b, count (row a d b)=2) → (∀ b, high a (dest a d b)) →
    pair a d = fixed a := by decide +kernel

theorem alternatives : ∀ a : Fin 64, fee (fixed a).1 < fee (fixed a).2 →
    fixed a = (1,6) ∨ fixed a = (3,6) := by decide +kernel

theorem fee_small : ∀ a d b, fee (row a d b) < 64 := by decide +kernel

theorem dest_eq {u a d : Fin 64} {b : Bool}
    (h : (8*u.val + fee (row a d b))%64=(9*d.val+a.val*bit b)%64) :
    dest a d b=low u := by
  apply Fin.ext
  change ((9*d.val+64+a.val*bit b-fee (row a d b))/8)%8 = u.val%8
  have := fee_small a d b
  omega

end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart

/-- An integral residue before reducing the representative to its canonical range. -/
private def Lift (x : ℚ) (r : ℤ) : Prop :=
  ∃ m k : ℤ, m%2=1 ∧ (m:ℚ)*(x-r)=64*k

private theorem toLift {x : ℚ} {u : Fin 64} (h : Rep x u) : Lift x (u.val:ℤ) := by
  obtain ⟨n,m,odd,eq,modulus⟩ := h
  obtain ⟨k,hk⟩ := Int.dvd_iff_emod_eq_zero.mpr modulus
  refine ⟨m,k,odd,?_⟩
  have hq : (n:ℚ)-m*(u.val:ℚ)=64*k := by exact_mod_cast hk
  push_cast
  linear_combination hq + eq

private theorem Lift.add {x y : ℚ} {r s : ℤ} (a : Lift x r) (b : Lift y s) :
    Lift (x+y) (r+s) := by
  obtain ⟨m,i,hm,h⟩ := a
  obtain ⟨n,j,hn,k⟩ := b
  refine ⟨m*n,n*i+m*j,by rw [Int.mul_emod,hm,hn]; decide,?_⟩
  push_cast
  linear_combination (n:ℚ)*h+(m:ℚ)*k

private theorem Lift.scale {x : ℚ} {r : ℤ} (h : Lift x r) (c : ℕ) :
    Lift ((c:ℚ)*x) ((c:ℤ)*r) := by
  obtain ⟨m,k,hm,eq⟩ := h
  refine ⟨m,c*k,hm,?_⟩
  push_cast
  linear_combination (c:ℚ)*eq

private theorem Lift.nat (c : ℕ) : Lift c c :=
  ⟨1,0,by decide,by simp⟩

private theorem Lift.congr {x : ℚ} {r s : ℤ} (a : Lift x r) (b : Lift x s) :
    r ≡ s [ZMOD 64] := by
  obtain ⟨m,i,hm,h⟩ := a
  obtain ⟨n,j,hn,k⟩ := b
  have odd : (m*n)%2=1 := by rw [Int.mul_emod,hm,hn]; decide
  have cop : IsCoprime (2:ℤ) (m*n) := ⟨-(m*n/2),1,by omega⟩
  have cp : IsCoprime (64:ℤ) (m*n) := (show IsCoprime ((2:ℤ)^6) (m*n) from cop.pow_left)
  apply Int.modEq_iff_dvd.mpr
  apply cp.dvd_of_dvd_mul_left
  refine ⟨n*i-m*j,?_⟩
  have z : ((m:ℚ)*n)*(s-r)=64*(n*i-m*j) := by linear_combination (n:ℚ)*h-(m:ℚ)*k
  exact_mod_cast z

theorem Rep.unique {x : ℚ} {u v : Fin 64} (h : Rep x u) (k : Rep x v) : u=v := by
  have eq := (toLift h).congr (toLift k)
  have num : u.val%64=v.val%64 := by exact_mod_cast eq
  apply Fin.ext
  simpa only [Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt] using num

theorem Graph.next_mod {ι : Type} (g : Graph ι) (i : ι) (b : Bool)
    (h : count (g.y i b)=2) :
    (8*(g.d (g.next i b)).val + fee (g.y i b))%64 =
      (9*(g.d i).val + (g.a i).val*bit b)%64 := by
  have slope := g.slope i b
  have offset := g.offset i b
  change 9*g.A (g.next i b)=3^(count (g.y i b))*g.A i at slope
  change 8*g.D (g.next i b)=3^(count (g.y i b))*g.D i+g.A (g.next i b)*(bit b:ℚ)-fee (g.y i b) at offset
  rw [h] at slope offset
  have eqA : g.A (g.next i b)=g.A i := by linarith only [slope]
  rw [eqA] at offset
  have aff : 8*g.D (g.next i b)+fee (g.y i b)=9*g.D i+(bit b:ℚ)*g.A i := by linarith only [offset]
  have left := ((toLift (g.repD (g.next i b))).scale 8).add (Lift.nat (fee (g.y i b)))
  have right := ((toLift (g.repD i)).scale 9).add ((toLift (g.repA i)).scale (bit b))
  change Lift (8*g.D (g.next i b)+fee (g.y i b)) _ at left
  rw [aff] at left
  have eq := left.congr right
  rw [Nat.mul_comm (g.a i).val]
  exact_mod_cast eq

end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart

private theorem rep_eq {x : ℚ} {r : Fin 64} (h : Rep x r) :
    ∃ m k : ℤ, m%2 = 1 ∧ (m:ℚ) * (x - r.val) = 64*k := by
  obtain ⟨p,m,odd,eq,congr⟩ := h
  obtain ⟨k,hk⟩ := Int.dvd_iff_emod_eq_zero.mpr congr
  refine ⟨m,k,odd,?_⟩
  have hq : (p:ℚ)-m*(r.val:ℚ)=64*k := by exact_mod_cast hk
  linear_combination eq + hq

/-- The normalized affine output begins its triple in the specified residue. -/
theorem actual_row {A D : ℚ} {a d : Fin 64} (ha : Rep A a) (hd : Rep D d)
    {W W' Y : ℕ} {b : Bool} (step : 8*W'=9*W+5*bit b)
    (h : (Y:ℚ)=A*((W:ℚ)/5)-D) : Y%8 = row a d b := by
  obtain ⟨m,i,hm,ea⟩ := rep_eq ha
  obtain ⟨n,j,hn,ed⟩ := rep_eq hd
  have odd : (5*m*n)%2=1 := by rw [Int.mul_emod,Int.mul_emod 5,hm,hn]; decide
  have cop : IsCoprime (2:ℤ) (5*m*n) := ⟨-(5*m*n/2),1,by omega⟩
  have cp : IsCoprime (8:ℤ) (5*m*n) := (show IsCoprime ((2:ℤ)^3) (5*m*n) from cop.pow_left)
  have div : (8:ℤ) ∣ Y + (d.val:ℤ) + (a.val:ℤ)*bit b := by
    apply cp.dvd_of_dvd_mul_left
    refine ⟨m*n*(a.val:ℤ)*((W':ℤ)-W)+8*n*i*W-40*m*j,?_⟩
    have st : 8*(W':ℚ) = 9*W+5*(bit b:ℚ) := by exact_mod_cast step
    have eq : (5*(m:ℚ)*n)*(Y + (d.val:ℚ) + (a.val:ℚ)*bit b) =
        8*(m*n*(a.val:ℚ)*((W':ℚ)-W)+8*n*i*W-40*m*j) := by
      linear_combination 5*(m:ℚ)*n*h + (n:ℚ)*W*ea - 5*(m:ℚ)*ed - (m:ℚ)*n*a.val*st
    exact_mod_cast eq
  obtain ⟨k,hk⟩ := div
  unfold row
  cases b <;> simp [bit] at hk ⊢ <;> omega


end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart

/-- In a finite recurrent deterministic presentation of the full binary
language, each state has occurrences of both outgoing labels. -/
theorem all_edges {ι : Type} [Finite ι] {s : ℕ → ι} {b : ℕ → Bool}
    (recurs : ∀ i k, ∃ n, k ≤ n ∧ s n = i)
    (full : ∀ w : ℕ → Bool, ∀ k : ℕ, ∃ n, ∀ t < k, b (n+t) = w t)
    (det : ∀ i j, s i=s j → b i=b j → s (i+1)=s (j+1))
    (i : ι) (a : Bool) : ∃ n, s n=i ∧ b n=a := by
  classical
  let := Fintype.ofFinite ι
  let starts (w : ℕ → Bool) (k : ℕ) : Finset ι :=
    Finset.univ.filter fun x => ∃ n, s n=x ∧ ∀ t<k, b (n+t)=w t
  have mem (x : ι) (w : ℕ → Bool) (k : ℕ) :
      x ∈ starts w k ↔ ∃ n, s n=x ∧ ∀ t<k, b (n+t)=w t := by simp [starts]
  let size (c : ℕ) := ∃ (w : ℕ → Bool) (k : ℕ), (starts w k).card=c
  have exists_size : ∃ c, size c := ⟨_,b,0,rfl⟩
  obtain ⟨w,k,least⟩ := Nat.find_spec exists_size
  obtain ⟨n,word⟩ := full w k
  obtain ⟨m,after,at_i⟩ := recurs i (n+k)
  let L := m-n
  have reach : n+L=m := by dsimp [L]; omega
  have whole : k≤L := by omega
  let ext (t : ℕ) := if t<L then b (n+t) else a
  have sub : starts ext (L+1) ⊆ starts w k := by
    intro x h
    obtain ⟨v,start,read⟩ := (mem x ext _).mp h
    refine (mem x w k).mpr ⟨v,start,fun t ht => ?_⟩
    have prefixWord := read t (by omega)
    simp only [ext,ite_eq_left (by omega : t<L)] at prefixWord
    exact prefixWord.trans (word t ht)
  have minSize : Nat.find exists_size ≤ (starts ext (L+1)).card :=
    Nat.find_min' exists_size ⟨ext,L+1,rfl⟩
  have eq := Finset.eq_of_subset_of_card_le sub (least ▸ minSize)
  have hstart : s n∈starts ext (L+1) := eq ▸ (mem (s n) w k).mpr ⟨n,rfl,word⟩
  obtain ⟨v,init,read⟩ := (mem _ ext _).mp hstart
  have same (t : ℕ) (bound : t≤L) : s (v+t)=s (n+t) := by
    induction t with
    | zero => simpa using init
    | succ t ih =>
      apply det (v+t) (n+t) (ih (by omega))
      have step := read t (by omega)
      simp only [ext,ite_eq_left (by omega : t<L)] at step
      exact step
  refine ⟨v+L,(same L le_rfl).trans (reach ▸ at_i),?_⟩
  simpa [ext] using read L (Nat.lt_succ_self L)

end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart.Graph

variable {ι : Type} (g : Graph ι)

theorem same (i : ι) (b : Bool) (h : count (g.y i b)=2) :
    g.A (g.next i b) = g.A i := by
  have a : 9*g.A (g.next i b) = 3^count (g.y i b)*g.A i := g.slope i b
  rw [h] at a
  linarith

theorem equal_index {i j : ι} (h : g.A i = g.A j) : g.a i = g.a j := by
  have a := g.repA i
  rw [h] at a
  exact Rep.unique a (g.repA j)

theorem min_high {i : ι} (h : g.Minimal i) : high (g.a i) (g.d i) := by
  intro b
  change 2 ≤ count (g.y i b)
  have a : 9*g.A (g.next i b) = 3^count (g.y i b)*g.A i := g.slope i b
  by_contra! bad
  have z : count (g.y i b)=0 ∨ count (g.y i b)=1 := by omega
  rcases z with z|z <;> rw [z] at a <;> linarith only [a,g.pos i,h (g.next i b)]

variable [Finite ι]

/-- A repeated 011 on the same input bit attains the extremal value.
Minimize v on the bottom level to avoid a limiting argument. -/
private theorem sharp (i : ι) {b : Bool}
    (keep : ∀ j, g.A j=g.A i → g.y j b=6) :
    9/g.A i ≤ g.v i + bit b := by
  obtain ⟨k,hk,bot⟩ := Set.exists_min_image {j | g.A j = g.A i} g.v
    (Set.toFinite _) ⟨i,rfl⟩
  change g.A k=g.A i at hk
  have rise := keep k hk
  have back := (g.same k b (by rw [rise]; rfl)).trans hk
  have s := g.value_step k b
  rw [rise,back] at s
  norm_num only [fee,count,Nat.cast_ofNat,show (8:ℚ)+10-3^2=9 by norm_num] at s
  linarith only [s,bot i rfl,bot (g.next k b) back]

theorem retained {i : ι} (m : g.Minimal i) (b : Bool) : count (g.y i b)=2 := by
  have pass (j : ι) (eq : g.A j=g.A i) :
      ((g.a i).val%8=1 → pair (g.a j) (g.d j)=(7,6)) ∧
      ((g.a i).val%8=7 → pair (g.a j) (g.d j)=(6,7)) ∧
      ((g.a i).val%8≠1 → (g.a i).val%8≠7 → ∀ t, count (g.y j t)=2) := by
    rw [←g.equal_index eq]
    exact first_pass _ _ (g.odd j) (g.min_high fun l => eq.trans_le (m l))
  by_cases p : (g.a i).val%8=1
  · have t := g.sharp i (b:=true) (fun j eq => congrArg Prod.snd ((pass j eq).1 p))
    have up := g.v_max m (g.next i false)
    have u : g.y i false=7 := congrArg Prod.fst ((pass i rfl).1 p)
    have s := g.value_step i false
    rw [u] at s
    norm_num [bit,fee,count] at t s
    linarith only [s,t,up,g.v_pos i]
  by_cases q : (g.a i).val%8=7
  · have t := g.sharp i (b:=false) (fun j eq => congrArg Prod.fst ((pass j eq).2.1 q))
    norm_num [bit] at t
    linarith only [t,g.v_max m i]
  exact (pass i rfl).2.2 p q b


theorem min_all (i : ι) : g.Minimal i := by
  obtain ⟨j,_,hj⟩ := Set.exists_min_image Set.univ g.A (Set.toFinite _) ⟨i,Set.mem_univ i⟩
  apply g.connected g.Minimal ⟨j,fun k => hj k (Set.mem_univ _)⟩ _ i
  intro k b m l
  exact (g.same k b (g.retained m b)).trans_le (m l)

theorem same_slope (i j : ι) : g.A i=g.A j :=
  le_antisymm (g.min_all i j) (g.min_all j i)

theorem chart_type (i : ι) : pair (g.a i) (g.d i) = fixed (g.a i) := by
  apply second_pass _ _ (g.odd i) (g.retained (g.min_all i))
  intro b
  have n := g.next_mod i b (g.retained (g.min_all i) b)
  have w := reduce_high _ _ (g.min_high (g.min_all (g.next i b)))
  rw [g.equal_index (g.same_slope (g.next i b) i)] at w
  rw [dest_eq (u:=g.d (g.next i b)) n]
  exact w

end CollatzConjecture.PairedChart.Graph

namespace CollatzConjecture.PairedChart.Graph
variable {ι : Type} [Finite ι] (g : Graph ι)

theorem same_pair (i j : ι) : pair (g.a i) (g.d i)=pair (g.a j) (g.d j) := by
  rw [g.chart_type i,g.chart_type j,g.equal_index (g.same_slope i j)]

/-- Each letter fixes one negative center on a finite constant-slope graph. -/
theorem center (i : ι) (b : Bool) : g.D i + g.A i*(bit b:ℚ) = fee (g.y i b) := by
  have step (j : ι) : 8*g.D (g.next j b) =
      9*g.D j + g.A i*(bit b:ℚ) - fee (g.y i b) := by
    have h := g.offset j b
    have eq : g.y j b = g.y i b := by
      cases b
      · exact congrArg Prod.fst (g.same_pair j i)
      · exact congrArg Prod.snd (g.same_pair j i)
    change 8*g.D (g.next j b) = 3^count (g.y j b)*g.D j +
      g.A (g.next j b)*(bit b:ℚ)-fee (g.y j b) at h
    rw [eq,g.retained (g.min_all i),g.same_slope (g.next j b) i] at h
    norm_num only [show (3:ℚ)^2 = 9 by norm_num] at h
    exact h
  obtain ⟨k,_,lo⟩ := Set.exists_min_image Set.univ g.D (Set.toFinite _) ⟨i,Set.mem_univ _⟩
  obtain ⟨l,_,hi⟩ := Set.exists_max_image Set.univ g.D (Set.toFinite _) ⟨i,Set.mem_univ _⟩
  apply le_antisymm
  · linarith only [hi i (Set.mem_univ _),hi (g.next l b) (Set.mem_univ _),step l]
  · linarith only [lo i (Set.mem_univ _),lo (g.next k b) (Set.mem_univ _),step k]

theorem rigid (i : ι) :
    (g.A i=3 ∧ g.D i=7 ∧ g.y i false=1 ∧ g.y i true=6) ∨
    (g.A i=5 ∧ g.D i=5 ∧ g.y i false=3 ∧ g.y i true=6) := by
  have base : g.D i = fee (g.y i false) := by simpa [bit] using g.center i false
  have endpt : g.D i + g.A i = fee (g.y i true) := by simpa [bit] using g.center i true
  have y0 : g.y i false=(fixed (g.a i)).1 := congrArg Prod.fst (g.chart_type i)
  have y1 : g.y i true=(fixed (g.a i)).2 := congrArg Prod.snd (g.chart_type i)
  have lt : fee (fixed (g.a i)).1 < fee (fixed (g.a i)).2 := by
    rw [← y0,← y1]
    have q : (fee (g.y i false):ℚ)<fee (g.y i true) := by linarith only [base,endpt,g.pos i]
    exact_mod_cast q
  rcases alternatives _ lt with u|u
  · rw [u] at y0 y1
    rw [y0] at base
    rw [y1] at endpt
    norm_num [fee] at base endpt
    exact .inl ⟨by linarith,base,y0,y1⟩
  · rw [u] at y0 y1
    rw [y0] at base
    rw [y1] at endpt
    norm_num [fee] at base endpt
    exact .inr ⟨by linarith,base,y0,y1⟩

theorem classification :
    (∀ i, g.A i=3 ∧ g.D i=7 ∧ g.y i false=1 ∧ g.y i true=6) ∨
    (∀ i, g.A i=5 ∧ g.D i=5 ∧ g.y i false=3 ∧ g.y i true=6) := by
  by_cases h : ∀ i, g.A i=3
  · left
    intro j
    exact (g.rigid j).resolve_right (fun v => by linarith only [h j,v.1])
  push Not at h
  obtain ⟨j,u⟩ := h
  exact .inr fun k => (g.rigid k).resolve_left fun v => u ((g.same_slope j k).trans v.1)

end CollatzConjecture.PairedChart.Graph

namespace CollatzConjecture.PairedChart
open Function
set_option maxHeartbeats 1000000

theorem physical (x : ℕ) :
    8*shortcutStep^[3] x=3^count (x%8)*x+fee (x%8) := by
  change 8*shortcutStep (shortcutStep (shortcutStep x))=_
  have b := Nat.mod_lt x (by decide : 0<8)
  generalize h : x%8=r at b ⊢
  interval_cases r <;> norm_num [count,fee,shortcutStep_eq_ite_mod] <;> split_ifs <;> omega

variable {ι : Type}

/-- Recurrent normalized part of a finite affine comparison. No constraint
on the count of odd steps in a triple. -/
structure Trace (ι : Type) where
  A : ι → ℚ
  D : ι → ℚ
  a : ι → Fin 64
  d : ι → Fin 64
  pos : ∀ i, 0 < A i
  odd : ∀ i, (a i).val%2=1
  repA : ∀ i, Rep (A i) (a i)
  repD : ∀ i, Rep (D i) (d i)
  distinct : ∀ i j, A i=A j → D i=D j → i=j
  W : ℕ → ℕ
  Y : ℕ → ℕ
  s : ℕ → ι
  b : ℕ → Bool
  base : 0 < W 0
  input : ∀ n, 8*W (n+1)=9*W n+5*bit (b n)
  walk : ∀ n, Y (n+1)=shortcutStep^[3] (Y n)
  observed : ∀ n, (Y n:ℚ)=A (s n)*((W n:ℚ)/5)-D (s n)
  visits : ∀ i k, ∃ n, k ≤ n ∧ s n = i
  recurs : ∀ n, ∃ k, n<k ∧ s n=s k ∧ b n=b k ∧ s (n+1)=s (k+1)
  full : ∀ w : ℕ → Bool, ∀ k : ℕ, ∃ n, ∀ t < k, b (n+t) = w t

namespace Trace

variable (T : Trace ι)

theorem grows : StrictMono T.W := by
  have pos (n : ℕ) : 0<T.W n := by
    induction n with
    | zero => exact T.base
    | succ n ih => have := T.input n; omega
  apply strictMono_nat_of_lt_succ
  intro n
  have := T.input n
  have := pos n
  omega

def tag (n : ℕ) := row (T.a (T.s n)) (T.d (T.s n)) (T.b n)

theorem residue (n : ℕ) : T.Y n%8=T.tag n :=
  actual_row (T.repA _) (T.repD _) (T.input n) (T.observed n)

theorem identity (n : ℕ) :
    (9*T.A (T.s (n+1))-3^count (T.tag n)*T.A (T.s n))*((T.W n:ℚ)/5) =
    8*T.D (T.s (n+1))-3^count (T.tag n)*T.D (T.s n) -
    T.A (T.s (n+1))*(bit (T.b n):ℚ)+fee (T.tag n) := by
  have h := physical (T.Y n)
  rw [T.residue,← T.walk] at h
  have u : 8*(T.Y (n+1):ℚ)=3^count (T.tag n)*T.Y n+fee (T.tag n) := by
    exact_mod_cast h
  rw [T.observed,T.observed] at u
  have w : 8*(T.W (n+1):ℚ)=9*T.W n+5*bit (T.b n) := by exact_mod_cast T.input n
  linear_combination u - (T.A (T.s (n+1))/5)*w

end Trace
end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart.Trace

variable {ι : Type} (T : Trace ι)

/-- Comparing the same observed arrow at two different W's forces
equality of slopes as well as of the affine corrections. -/
theorem edge (n : ℕ) :
    9*T.A (T.s (n+1))=3^count (T.tag n)*T.A (T.s n) ∧
    8*T.D (T.s (n+1))=3^count (T.tag n)*T.D (T.s n) +
      T.A (T.s (n+1))*(bit (T.b n):ℚ)-fee (T.tag n) := by
  obtain ⟨k,lt,src,u,dst⟩ := T.recurs n
  have a := T.identity n
  have w := T.identity k
  have t : T.tag k=T.tag n := by unfold tag; rw [src,u]
  rw [t,←src,←dst,←u] at w
  have ne : (T.W n:ℚ)/5 ≠ (T.W k:ℚ)/5 := by
    have cmp : (T.W n:ℚ) < T.W k := by exact_mod_cast T.grows lt
    linarith
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp (show
      (9*T.A (T.s (n+1))-3^count (T.tag n)*T.A (T.s n))*((T.W n:ℚ)/5-(T.W k:ℚ)/5)=0 by
      rw [mul_sub,a,w,sub_self])).resolve_right (sub_ne_zero.mpr ne))
  rw [eq,sub_self,zero_mul] at a
  exact ⟨eq,by linarith only [a]⟩

theorem deterministic (i j : ℕ) (src : T.s i=T.s j) (digit : T.b i=T.b j) :
    T.s (i+1)=T.s (j+1) := by
  have a := T.edge i
  have b := T.edge j
  have t : T.tag i=T.tag j := by unfold tag; rw [src,digit]
  rw [t,src,digit] at a
  have eq : T.A (T.s (i+1))=T.A (T.s (j+1)) := by linarith only [a.1,b.1]
  rw [eq] at a
  exact T.distinct _ _ eq (by linarith only [a.2,b.2])

variable [Finite ι]

theorem realize :
    ∃ g : Graph ι, g.A=T.A ∧ g.D=T.D ∧ g.a=T.a ∧ g.d=T.d := by
  choose index lab using all_edges T.visits T.full T.deterministic
  let next (i : ι) (b : Bool) := T.s (index i b+1)
  have walks (n : ℕ) : T.s (n+1) = next (T.s n) (T.b n) := by
    apply T.deterministic
    · exact (lab _ _).1.symm
    · exact (lab _ _).2.symm
  refine ⟨⟨T.A,T.D,next,T.a,T.d,T.pos,T.odd,T.repA,T.repD,?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · intro i b
    have h := (T.edge (index i b)).1
    unfold tag at h
    rw [(lab i b).1,(lab i b).2] at h
    exact h
  · intro i b
    have h := (T.edge (index i b)).2
    unfold tag at h
    rw [(lab i b).1,(lab i b).2] at h
    exact h
  rintro S ⟨i,h⟩ step j
  obtain ⟨n,_,hn⟩ := T.visits i 0
  obtain ⟨k,lt,hk⟩ := T.visits j n
  rw [←hk]
  clear hk
  induction k,lt using Nat.le_induction with
  | base => exact hn.symm ▸ h
  | succ k _ ih => rw [walks]; exact step _ _ ih

/-- On actual triples of a recurrent normalized comparison, the only
possible affine relations are the packet shift and the original. -/
theorem classification :
    (∀ n, 5*T.Y n + 35=3*T.W n ∧ T.Y n%8=if T.b n then 6 else 1) ∨
    (∀ n, T.Y n + 5=T.W n ∧ T.Y n%8=if T.b n then 6 else 3) := by
  obtain ⟨g,a,d,u,v⟩ := T.realize
  have phys (n : ℕ) : (T.Y n:ℚ)=g.A (T.s n)*((T.W n:ℚ)/5)-g.D (T.s n) := by
    rw [a,d]; exact T.observed n
  have par (n : ℕ) : T.Y n % 8 = g.y (T.s n) (T.b n) := by
    unfold Graph.y; rw [u,v]; exact T.residue n
  rcases g.classification with h|h
  · left
    intro n
    obtain ⟨ha,hd,c,e⟩ := h (T.s n)
    have p := phys n
    rw [ha,hd] at p
    constructor
    · exact_mod_cast (show 5*(T.Y n:ℚ)+35=3*T.W n by linarith only [p])
    rw [par]
    cases T.b n
    · exact c
    · exact e
  · right
    intro n
    obtain ⟨ha,hd,c,e⟩ := h (T.s n)
    have p := phys n
    rw [ha,hd] at p
    constructor
    · exact_mod_cast (show (T.Y n:ℚ)+5=T.W n by linarith only [p])
    rw [par]
    cases T.b n
    · exact c
    · exact e

end CollatzConjecture.PairedChart.Trace

namespace CollatzConjecture.PairedChart

/-- Beyond a single cutoff, each observed labelled edge occurs arbitrarily late. -/
theorem tail_recurrent {ι : Type} [Finite ι] (s : ℕ → ι) (b : ℕ → Bool) :
    ∃ k : ℕ, ∀ n ≥ k, ∀ N, ∃ j ≥ N, s j=s n ∧ b j=b n ∧ s (j+1)=s (n+1) := by
  classical
  let := Fintype.ofFinite ι
  let edge (n : ℕ) := (s n,b n,s (n+1))
  have cutoff (x : ι × Bool × ι) : ∃ k, ∀ n ≥ k, edge n=x →
      ∀ N, ∃ j ≥ N, edge j=x := by
    by_cases late : ∀ N, ∃ j ≥ N, edge j=x
    · exact ⟨0,fun _ _ _ => late⟩
    · push Not at late
      obtain ⟨k,absent⟩ := late
      exact ⟨k,fun n hn hit => (absent n hn hit).elim⟩
  choose cut local_bound using cutoff
  refine ⟨Finset.univ.sup cut,?_⟩
  intro n hn N
  have le := Finset.le_sup (f:=cut) (Finset.mem_univ (edge n))
  obtain ⟨j,hj,eq⟩ := local_bound (edge n) n (le.trans hn) rfl N
  obtain ⟨state,next⟩ := Prod.mk.inj eq
  exact ⟨j,hj,state,Prod.mk.inj next⟩

/-- Every finite word still occurs after removing any finite prefix. -/
theorem full_tail (b : ℕ → Bool)
    (full : ∀ w : ℕ → Bool, ∀ k : ℕ, ∃ n, ∀ t < k, b (n+t) = w t) (l : ℕ) :
    ∀ w : ℕ → Bool, ∀ k : ℕ, ∃ n, ∀ t < k, b (l+(n+t))=w t := by
  intro w k
  obtain ⟨n,read⟩ := full (fun t => w (t-l)) (l+k)
  refine ⟨n,?_⟩
  intro t ht
  have e := read (l+t) (by omega)
  simpa only [Nat.add_sub_cancel_left,Nat.add_left_comm] using e

end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart
def Rich (b : ℕ → Bool) := ∀ w : ℕ → Bool, ∀ k : ℕ, ∃ n, ∀ t < k, b (n+t) = w t

def Only (W Y : ℕ → ℕ) (b : ℕ → Bool) : Prop :=
  (∀ n, 5*Y n+35=3*W n ∧ Y n%8=if b n then 6 else 1) ∨
  (∀ n, Y n+5=W n ∧ Y n%8=if b n then 6 else 3)

variable {W Y : ℕ → ℕ} {b : ℕ → Bool}

theorem Wpos (base : 0<W 0) (input : ∀ i, 8*W (i+1)=9*W i+5*bit (b i))
    (n : ℕ) : 0<W n := by
  induction n with
  | zero => exact base
  | succ n ih => have := input n; omega

/-- Derive recurrence and determinism on a tail of any sequence of
affine choices. -/
theorem normalized {f : ℕ → ℚ × ℚ} (fin : (Set.range f).Finite)
    (base : 0<W 0) (input : ∀ i, 8*W (i+1)=9*W i+5*bit (b i))
    (walk : ∀ i, Y (i+1)=shortcutStep^[3] (Y i))
    (eq : ∀ i, (Y i:ℚ)=(f i).1*((W i:ℚ)/5)-(f i).2)
    (pos : ∀ i, 0 < (f i).1)
    (data : ∀ i, ∃ a d : Fin 64, a.val%2=1 ∧ Rep (f i).1 a ∧ Rep (f i).2 d)
    (full : Rich b) :
    ∃ k, Only (fun n => W (k+n)) (fun n => Y (k+n)) (fun n => b (k+n)) := by
  classical
  have := fin.to_subtype
  let g (n : ℕ) : Set.range f := ⟨f n,n,rfl⟩
  obtain ⟨k,late⟩ := tail_recurrent g b
  let u (n : ℕ) := f (k+n)
  have sub : Set.range u ⊆ Set.range f := by rintro _ ⟨n,rfl⟩; exact ⟨_,rfl⟩
  have := (fin.subset sub).to_subtype
  let s (n : ℕ) : Set.range u := ⟨u n,n,rfl⟩
  have occ (n N : ℕ) : ∃ j ≥ N, s j=s n ∧ b (k+j)=b (k+n) ∧ s (j+1)=s (n+1) := by
    obtain ⟨l,h,r,t,v⟩ := late (k+n) (by omega) (k+N)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ l by omega)
    refine ⟨j,by omega,Subtype.ext (congrArg (fun x : Set.range f => x.val) r),t,?_⟩
    exact Subtype.ext (congrArg (fun x : Set.range f => x.val) v)
  have facts (i : Set.range u) : 0 < i.val.1 ∧
      ∃ a d : Fin 64, a.val%2=1 ∧ Rep i.val.1 a ∧ Rep i.val.2 d := by
    obtain ⟨x,n,rfl⟩ := i
    exact ⟨pos (k+n),data (k+n)⟩
  choose a d sp using fun i => (facts i).2
  let T : Trace (Set.range u) := {
    A := fun i => i.val.1
    D := fun i => i.val.2
    a := a
    d := d
    pos := fun i => (facts i).1
    odd := fun i => (sp i).1
    repA := fun i => (sp i).2.1
    repD := fun i => (sp i).2.2
    distinct := fun i j v w => Subtype.ext (Prod.ext v w)
    W := fun n => W (k+n)
    Y := fun n => Y (k+n)
    s := s
    b := fun n => b (k+n)
    base := Wpos base input k
    input := fun n => input (k+n)
    walk := fun n => walk (k+n)
    observed := fun n => eq (k+n)
    visits := by
      rintro ⟨z,n,rfl⟩ N
      obtain ⟨j,t,w,_⟩ := occ n N
      exact ⟨j,t,w⟩
    recurs := by
      intro n
      obtain ⟨j,h,r,t,v⟩ := occ n (n+1)
      exact ⟨j,h,r.symm,t.symm,v.symm⟩
    full := full_tail b full k
  }
  exact ⟨k,T.classification⟩

end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart

def UnitSlope (a : ℚ) := ∃ r : Fin 64, Rep a r ∧ r.val%2=1

private theorem parity_mod64 {p m : ℤ} {r : Fin 64} (hm : m%2=1)
    (h : (p-m*(r.val:ℤ))%64=0) : p%2=(r.val:ℤ)%2 := by
  have h₂ : (p-m*(r.val:ℤ))%2=0 := by omega
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.mul_emod, hm, one_mul, Int.emod_emod] at h₂
  exact h₂

private theorem residue_of_odd_den {a : ℚ} {p m : ℤ}
    (hm : m%2=1) (eq : a*m=p) :
    ∃ r : Fin 64, Rep a r ∧ p%2=(r.val:ℤ)%2 := by
  have cop : IsCoprime (2:ℤ) m := ⟨-(m/2),1,by omega⟩
  have cp : IsCoprime (64:ℤ) m := (show IsCoprime ((2:ℤ)^6) m from cop.pow_left)
  obtain ⟨x,y,hxy⟩ := cp
  let r : Fin 64 := ⟨((y*p)%64).toNat,by omega⟩
  have hr : (r.val:ℤ) = (y*p)%64 := Int.toNat_of_nonneg (by omega)
  have mod64 : (p-m*(r.val:ℤ))%64=0 := by
    rw [hr, Int.dvd_iff_emod_eq_zero.symm]
    refine ⟨x*p + m*(y*p/64),?_⟩
    linear_combination m*(Int.emod_add_mul_ediv (y*p) 64).symm - p*hxy
  exact ⟨r,⟨p,m,hm,eq,mod64⟩,parity_mod64 hm mod64⟩

private theorem unit_of_odd {a : ℚ} {p m : ℤ}
    (hp : p%2=1) (hm : m%2=1) (eq : a*m=p) : UnitSlope a := by
  obtain ⟨r,rep,he⟩ := residue_of_odd_den hm eq
  exact ⟨r,rep,by omega⟩

private theorem odd_pow {x : ℤ} (hx : x%2=1) (k : ℕ) : (x^k)%2=1 := by
  induction k with
  | zero => rw [pow_zero]; decide
  | succ k ih => rw [pow_succ, Int.mul_emod, ih, hx]; decide

theorem unit_transfer {a a' : ℚ} {n : ℕ} (eq : 9*a'=3^n*a) (u : UnitSlope a) :
    UnitSlope a' := by
  obtain ⟨r,⟨p,m,hm,h,mod64⟩,hr⟩ := u
  have hp : p%2=1 := by rw [parity_mod64 hm mod64]; exact_mod_cast hr
  apply unit_of_odd (p := 3^n*p) (m := 9*m)
  · rw [Int.mul_emod,odd_pow (by decide) n,hp]; decide
  · rw [Int.mul_emod,hm]; decide
  push_cast
  linear_combination (m:ℚ)*eq + (3:ℚ)^n*h

/-- Remove the powers of two in the numerator and denominator by adjusting both clocks. -/
theorem unit_normalize {a : ℚ} (pos : 0<a) :
    ∃ h n : ℕ, UnitSlope (a*8^n/(9^n*2^h)) := by
  have hp := Rat.num_pos.mpr pos
  obtain ⟨k,p,hp',ep⟩ := Nat.exists_eq_two_pow_mul_odd (show a.num.toNat ≠ 0 by omega)
  obtain ⟨l,q,hq',eq⟩ := Nat.exists_eq_two_pow_mul_odd a.den_pos.ne'
  have en : a.num = (2:ℤ)^k*p := by
    rw [← Int.toNat_of_nonneg hp.le]
    exact_mod_cast ep
  have rel := a.mul_den_eq_num
  rw [en,eq] at rel
  push_cast at rel
  refine ⟨k+2*l,l,?_⟩
  apply unit_of_odd (p := p) (m := 9^l*q)
  · exact_mod_cast Nat.odd_iff.mp hp'
  · have hq : (q:ℤ)%2=1 := by exact_mod_cast Nat.odd_iff.mp hq'
    rw [Int.mul_emod,odd_pow (by decide) l,hq]; decide
  push_cast
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity),show (8:ℚ)=2^3 by norm_num,
    ← pow_mul,show 3*l=l+2*l by omega,pow_add,pow_add]
  linear_combination (9:ℚ)^l * 2^(2*l) * rel

theorem offset_rep {a d : ℚ} {y w : ℕ} (eq : (y:ℚ)=a*((w:ℚ)/5)-d)
    (u : UnitSlope a) : ∃ r, Rep d r := by
  obtain ⟨_,⟨p,m,hm,h,_⟩,_⟩ := u
  have den : (5*m)%2=1 := by rw [Int.mul_emod,hm]; decide
  have num : d*((5*m:ℤ):ℚ) = ((p*w-5*m*y:ℤ):ℚ) := by
    push_cast
    linear_combination 5*(m:ℚ)*eq + (w:ℚ)*h
  obtain ⟨r,rep,_⟩ := residue_of_odd_den den num
  exact ⟨r,rep⟩


end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart
open Function

/-- A finite library of rational affine laws has exact one-step slope
updates on a tail of a growing paired input. -/
theorem slope_eventually {W Y : ℕ → ℕ} {b : ℕ → Bool} {f : ℕ → ℚ × ℚ}
    (fin : (Set.range f).Finite) (base : 0 < W 0)
    (input : ∀ i, 8*W (i+1)=9*W i+5*bit (b i))
    (walk : ∀ i, Y (i+1)=shortcutStep^[3] (Y i))
    (eq : ∀ i, (Y i:ℚ)=(f i).1*((W i:ℚ)/5)-(f i).2) :
    ∃ k : ℕ, ∀ i ≥ k, 9*(f (i+1)).1 = 3^count (Y i%8)*(f i).1 := by
  have positive (i : ℕ) : 0<W i := by
    induction i with
    | zero => exact base
    | succ i ih => have h := input i; omega
  have grows : StrictMono W := by
    apply strictMono_nat_of_lt_succ
    intro i
    have h := input i
    have pos := positive i
    omega
  have affine (n : ℕ) :
      (9*(f (n+1)).1-3^count (Y n%8)*(f n).1)*((W n:ℚ)/5) =
      8*(f (n+1)).2-3^count (Y n%8)*(f n).2-(f (n+1)).1*(bit (b n):ℚ)+fee (Y n%8) := by
    have h := physical (Y n)
    rw [←walk] at h
    have y : 8*(Y (n+1):ℚ)=3^count (Y n%8)*Y n+fee (Y n%8) := by exact_mod_cast h
    have w : 8*(W (n+1):ℚ)=9*W n+5*bit (b n) := by exact_mod_cast input n
    have a := eq n
    have a' := eq (n+1)
    linear_combination y - ((f (n+1)).1/5)*w - 8*a' + 3^count (Y n%8)*a
  let := fin.fintype
  let state (n : ℕ) : Set.range f × Fin 8 := (⟨_,n,rfl⟩,⟨Y n%8,Nat.mod_lt _ (by decide)⟩)
  obtain ⟨k,recur⟩ := tail_recurrent state b
  refine ⟨k,?_⟩
  intro i hi
  obtain ⟨j,lt,src,digit,dst⟩ := recur i hi (i+1)
  have source : f j=f i := congrArg (fun z : Set.range f × Fin 8 => z.1.val) src
  have target : f (j+1)=f (i+1) := congrArg (fun z : Set.range f × Fin 8 => z.1.val) dst
  have residue : Y j%8=Y i%8 := congrArg (fun z : Set.range f × Fin 8 => z.2.val) src
  have later := affine j
  rw [source,target,residue,digit] at later
  have more : (W i:ℚ)<W j := by exact_mod_cast grows lt
  have nz : (W i:ℚ)/5-(W j:ℚ)/5≠0 := by linarith only [more]
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (9*(f (i+1)).1-3^count (Y i%8)*(f i).1)*
      ((W i:ℚ)/5-(W j:ℚ)/5)=0 by rw [mul_sub,affine,later,sub_self])).resolve_right nz

end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart
open Function

theorem combine {α β γ δ : Type} {f : α → β} {g : α → γ}
    (hf : (Set.range f).Finite) (hg : (Set.range g).Finite) (op : β → γ → δ) :
    (Set.range (fun i => op (f i) (g i))).Finite := by
  apply ((hf.prod hg).image (fun p => op p.1 p.2)).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨(f i,g i),⟨⟨i,rfl⟩,⟨i,rfl⟩⟩,rfl⟩

theorem after {α : Type} {f : ℕ → α} (h : (Set.range f).Finite) (l : ℕ → ℕ) :
    (Set.range (fun i => f (l i))).Finite :=
  h.subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩)

theorem mapped {α β γ : Type} {f : α → β} (h : (Set.range f).Finite) (l : β → γ) :
    (Set.range (fun i => l (f i))).Finite :=
  (h.image l).subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,rfl⟩)

theorem input_advance {W : ℕ → ℕ} {b : ℕ → Bool}
    (input : ∀ i, 8*W (i+1)=9*W i+5*bit (b i)) (n : ℕ) :
    ∃ v : ℕ → ℚ, (Set.range v).Finite ∧ ∀ i,
      (W i:ℚ)/5 = (8^n/9^n)*((W (i+n):ℚ)/5) - v i := by
  induction n with
  | zero => exact ⟨fun _ => 0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨v,fin,eq⟩ := ih
    let c := fun i => b (i+n)
    let L := fun (x : ℚ) (j : Bool) => x+(8:ℚ)^n/9^n*((bit j:ℚ)/9)
    refine ⟨_,combine fin (Set.toFinite (Set.range c)) L,?_⟩
    intro i
    have e : 8*(W (i+n+1):ℚ) = 9*W (i+n) + 5*bit (b (i+n)) := by
      exact_mod_cast input (i+n)
    rw [eq,←Nat.add_assoc i n 1,pow_succ,pow_succ]
    unfold L c
    linear_combination -(8:ℚ)^n/9^n/45 * e

theorem affine_tick (x : ℕ) :
    (shortcutStep x:ℚ)=(3^(x%2)*x+((x%2:ℕ):ℚ))/2 := by
  rw [shortcutStep_eq_ite_mod]
  have h := Nat.mod_lt x (by decide : 0<2)
  split
  · rename_i he
    have u : x = 2*(x/2) := by omega
    have v : (x:ℚ)=2*(x/2:ℕ) := by exact_mod_cast u
    rw [he]; norm_num; linarith
  · have he : x%2=1 := by omega
    have u : 3*x+1=2*((3*x+1)/2) := by omega
    have v : 3*(x:ℚ)+1=2*((3*x+1)/2:ℕ) := by exact_mod_cast u
    rw [he]; norm_num; linarith

theorem output_advance (h : ℕ) :
    ∃ v : ℕ → ℕ × ℚ, (Set.range v).Finite ∧ ∀ x,
      (shortcutStep^[h] x:ℚ)=(3^(v x).1*x+(v x).2)/2^h := by
  induction h with
  | zero => exact ⟨fun _ => (0,0),by simp,by simp⟩
  | succ h ih =>
    obtain ⟨v,fin,eq⟩ := ih
    let b (x : ℕ) : Fin 2 := ⟨shortcutStep^[h] x%2,by omega⟩
    let L (p : ℕ × ℚ) (j : Fin 2) : ℕ × ℚ :=
      (j.val+p.1,3^j.val*p.2+(2:ℚ)^h*j.val)
    refine ⟨_,combine fin (Set.toFinite (Set.range b)) L,?_⟩
    intro x
    rw [iterate_succ_apply',affine_tick,eq x]
    simp only [L,b,pow_add,pow_succ]
    field_simp
    ring

end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart
open Function
set_option maxHeartbeats 1400000

/-- The complete classification with synchronized clocks. Arbitrary
positive rational slopes are allowed, including half-integral ones. -/
theorem aligned {W Y : ℕ → ℕ} {b : ℕ → Bool} {f : ℕ → ℚ × ℚ}
    (fin : (Set.range f).Finite) (base : 0<W 0)
    (input : ∀ i, 8*W (i+1)=9*W i+5*bit (b i))
    (walk : ∀ i, Y (i+1)=shortcutStep^[3] (Y i))
    (eq : ∀ i, (Y i:ℚ)=(f i).1*((W i:ℚ)/5)-(f i).2)
    (pos : ∀ i, 0 < (f i).1) (full : Rich b) :
    ∃ k l h : ℕ, Only (fun i => W (k+i))
      (fun i => shortcutStep^[h] (Y (l+i))) (fun i => b (k+i)) := by
  obtain ⟨j,slope⟩ := slope_eventually fin base input walk eq
  obtain ⟨h,n,first⟩ := unit_normalize (pos j)
  obtain ⟨u,fu,eu⟩ := input_advance input n
  obtain ⟨v,fv,ev⟩ := output_advance h
  let X (i : ℕ) := W (j+n+i)
  let Z (i : ℕ) := shortcutStep^[h] (Y (j+i))
  let digits (i : ℕ) := b (j+n+i)
  let L (p : ℚ × ℚ) (q : ℚ) (t : ℕ × ℚ) : ℚ × ℚ :=
    (3^t.1*(p.1*8^n/(9^n*2^h)),(3^t.1*(p.1*q+p.2)-t.2)/2^h)
  let g (i : ℕ) := L (f (j+i)) (u (j+i)) (v (Y (j+i)))
  have fg : (Set.range g).Finite :=
    combine (combine (after fin (j+·)) (after fu (j+·)) Prod.mk)
      (after fv (fun i => Y (j+i))) (fun z t => L z.1 z.2 t)
  have pg (i : ℕ) : 0 < (g i).1 := by
    have a := pos (j+i)
    dsimp only [g,L]
    positivity
  have eg (i : ℕ) : (Z i:ℚ)=(g i).1*((X i:ℚ)/5)-(g i).2 := by
    dsimp only [Z,X,g,L]
    rw [ev,eq,eu,show j+n+i=j+i+n by omega]
    field_simp
    ring
  have ug (i : ℕ) : UnitSlope ((g i).1) := by
    have t (k : ℕ) : UnitSlope ((f (j+k)).1*8^n/(9^n*2^h)) := by
      induction k with
      | zero => exact first
      | succ k ih =>
        refine unit_transfer (n:=count (Y (j+k)%8)) ?_ ih
        rw [←Nat.add_assoc j k 1]
        linear_combination ((8:ℚ)^n/(9^n*2^h))*slope (j+k) (by omega)
    let w := (v (Y (j+i))).1
    refine unit_transfer (n:=w+2) ?_ (t i)
    change 9*(3^w*_)=_
    rw [pow_add]
    ring
  have data (i : ℕ) : ∃ a d : Fin 64, a.val%2=1 ∧ Rep (g i).1 a ∧ Rep (g i).2 d := by
    obtain ⟨d,p⟩ := offset_rep (eg i) (ug i)
    obtain ⟨a,r,o⟩ := ug i
    exact ⟨a,d,o,r,p⟩
  have tick (i : ℕ) : Z (i+1)=shortcutStep^[3] (Z i) := by
    unfold Z
    rw [← Nat.add_assoc,walk,← iterate_add_apply,← iterate_add_apply,Nat.add_comm h]
  obtain ⟨k,m⟩ := normalized (W:=X) (b:=digits) fg (Wpos base input (j+n))
    (fun i => input (j+n+i)) tick eg pg data (full_tail b full (j+n))
  refine ⟨j+n+k,j+k,h,?_⟩
  simpa only [X,Z,digits,Nat.add_assoc] using m

end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart
open Function
set_option maxHeartbeats 1400000

theorem bounded_range {k : ℕ → ℕ} {K : ℕ} (cap : ∀ i, k i ≤ K) :
    (Set.range k).Finite :=
  (Set.finite_Iic K).subset (by rintro _ ⟨i,rfl⟩; exact cap i)

theorem bounded_eval {α β : Type} {f : ℕ → α → β}
    (fin : ∀ n, (Set.range (f n)).Finite) {k : ℕ → ℕ} {K : ℕ}
    (cap : ∀ i, k i ≤ K) (x : ℕ → α) :
    (Set.range (fun i => f (k i) (x i))).Finite := by
  apply ((bounded_range cap).biUnion
    (fun n _ => fin n)).subset
  rintro _ ⟨i,rfl⟩
  exact Set.mem_biUnion ⟨i,rfl⟩ ⟨x i,rfl⟩

/-- Transport each affine chart forward through a bounded number of paired
blocks on the input and an independent bounded number of output steps. -/
theorem advance_forms {W I T k l : ℕ → ℕ} {b : ℕ → Bool} {y K L : ℕ}
    {f : ℕ → ℚ × ℚ} (fin : (Set.range f).Finite)
    (input : ∀ i, 8*W (i+1)=9*W i+5*bit (b i))
    (eq : ∀ i, (shortcutStep^[T i] y:ℚ)=(f i).1*((W (I i):ℚ)/5)-(f i).2)
    (pos : ∀ i, 0 < (f i).1) (ck : ∀ i, k i ≤ K) (cl : ∀ i, l i ≤ L) :
    ∃ g : ℕ → ℚ × ℚ, (Set.range g).Finite ∧ (∀ i, 0 < (g i).1) ∧
      (∀ i, (shortcutStep^[T i+l i] y:ℚ)=(g i).1*((W (I i+k i):ℚ)/5)-(g i).2) ∧
      ∀ i, ∃ o : ℕ, (g i).1=3^o*((f i).1*8^(k i)/(9^(k i)*2^(l i))) := by
  choose u fu eu using input_advance input
  choose v fv ev using output_advance
  let F (p : ℚ × ℚ) (k l : ℕ) (q : ℚ) (t : ℕ × ℚ) : ℚ × ℚ :=
    (3^t.1*(p.1*8^k/(9^k*2^l)),(3^t.1*(p.1*q+p.2)-t.2)/2^l)
  let g (i : ℕ) := F (f i) (k i) (l i) (u (k i) (I i)) (v (l i) (shortcutStep^[T i] y))
  refine ⟨g,?_,?_,?_,fun i => ⟨(v (l i) (shortcutStep^[T i] y)).1,rfl⟩⟩
  · exact combine (combine fin (combine (bounded_range ck) (bounded_range cl) Prod.mk) Prod.mk)
      (combine (bounded_eval fu ck I) (bounded_eval fv cl (fun i => shortcutStep^[T i] y)) Prod.mk)
      (fun a d => F a.1 a.2.1 a.2.2 d.1 d.2)
  · intro i
    have h := pos i
    dsimp only [g,F]
    positivity
  · intro i
    dsimp only [g,F]
    rw [Nat.add_comm (T i),iterate_add_apply,ev,eq,eu (k i) (I i)]
    field_simp
    ring

end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart

private theorem valuation_jump {a : ℚ} (pos : 0 < a) (o k l : ℕ) :
    padicValRat 2 (3^o*(a*8^k/(9^k*2^l))) = padicValRat 2 a + 3*k - l := by
  have v2 : padicValRat 2 2 = 1 := by
    exact_mod_cast padicValRat.self (show 1 < 2 by decide)
  have v3 : padicValRat 2 3 = 0 := by
    rw [show (3:ℚ) = ((3:ℕ):ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide), Nat.cast_zero]
  rw [padicValRat.mul (by positivity) (by positivity),
    padicValRat.div (by positivity) (by positivity),
    padicValRat.mul pos.ne' (by positivity), padicValRat.mul (by positivity) (by positivity),
    show (8:ℚ)=2^3 by norm_num, show (9:ℚ)=3^2 by norm_num]
  simp only [padicValRat.pow,v2,v3]
  ring

/-- The discrepancy between the clocks equals a constant minus the valuation
of the slope. A finite set of slopes therefore bounds that discrepancy. -/
theorem clock_bound {I T : ℕ → ℕ} {f : ℕ → ℚ × ℚ}
    (fin : (Set.range f).Finite) (pos : ∀ j, 0 < (f j).1)
    (monoI : StrictMono I) (monoT : StrictMono T) {J : ℕ}
    (slope : ∀ j ≥ J, ∃ o : ℕ, (f (j+1)).1 =
      3^o*((f j).1*8^(I (j+1)-I j)/(9^(I (j+1)-I j)*2^(T (j+1)-T j)))) :
    ∃ D : ℕ, ∀ j ≥ J, T j ≤ 3*I j+D ∧ 3*I j ≤ T j+D := by
  let C : ℤ := padicValRat 2 (f J).1 + T J - 3*I J
  have fixed (j : ℕ) (hj : J ≤ j) :
      padicValRat 2 (f j).1 + T j - 3*I j = C := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      obtain ⟨o,eq⟩ := slope j hj
      rw [eq,valuation_jump (pos j),Nat.cast_sub (monoI.monotone (Nat.le_succ j)),
        Nat.cast_sub (monoT.monotone (Nat.le_succ j))]
      simp only [Nat.succ_eq_add_one]
      omega
  obtain ⟨p,_,bound⟩ := Set.exists_max_image _ (fun x : ℚ × ℚ =>
    (C - padicValRat 2 x.1).natAbs) fin ⟨f J,J,rfl⟩
  refine ⟨(C - padicValRat 2 p.1).natAbs,?_⟩
  intro j hj
  have h := bound (f j) ⟨j,rfl⟩
  have e := fixed j hj
  omega


end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart

/-- On an increasing input, two finite libraries of affine forms agreeing
at every sampled value eventually use equal slopes at each sample. -/
theorem compare_forms {W I : ℕ → ℕ} {f g : ℕ → ℚ × ℚ}
    (inc : StrictMono W) (mi : StrictMono I)
    (ff : (Set.range f).Finite) (fg : (Set.range g).Finite)
    (eq : ∀ i, (f i).1*((W (I i):ℚ)/5)-(f i).2=(g i).1*((W (I i):ℚ)/5)-(g i).2) :
    ∃ J, ∀ i ≥ J, (f i).1 = (g i).1 := by
  let := ff.fintype
  let := fg.fintype
  let state (i : ℕ) : Set.range f × Set.range g := (⟨_,i,rfl⟩,⟨_,i,rfl⟩)
  obtain ⟨J,recur⟩ := tail_recurrent state (fun _ => false)
  refine ⟨J,?_⟩
  intro i hi
  obtain ⟨j,lt,same,_,_⟩ := recur i hi (i+1)
  have sameF : f j=f i := congrArg (fun z : Set.range f × Set.range g => z.1.val) same
  have sameG : g j=g i := congrArg (fun z : Set.range f × Set.range g => z.2.val) same
  have later := eq j
  rw [sameF,sameG] at later
  have bigger : (W (I i):ℚ)<W (I j) := by exact_mod_cast inc (mi lt)
  have nz : (W (I i):ℚ)/5-(W (I j):ℚ)/5≠0 := by linarith only [bigger]
  have product : ((f i).1-(g i).1)*((W (I i):ℚ)/5-(W (I j):ℚ)/5)=0 := by
    linear_combination eq i - later
  exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right nz)

end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart
open Function

theorem intervals {I : ℕ → ℕ} (mi : StrictMono I) (J i : ℕ) :
    ∃ j ≥ J, I j ≤ I J+i ∧ I J+i < I (j+1) := by
  induction i with
  | zero => exact ⟨J,le_rfl,le_rfl,mi (Nat.lt_succ_self J)⟩
  | succ i ih =>
    obtain ⟨j,hj,low,high⟩ := ih
    by_cases h : I J+i+1 < I (j+1)
    · exact ⟨j,hj,by omega,h⟩
    · have e : I (j+1) < I (j+1+1) := mi (Nat.lt_succ_self (j+1))
      exact ⟨j+1,by omega,by omega,by omega⟩

/-- A finite affine correspondence along two bounded-gap sequences of
observations forces their clocks to track one another. No language
condition is required in this step. -/
theorem synchronize {W I T : ℕ → ℕ} {b : ℕ → Bool} {y K L : ℕ}
    {f : ℕ → ℚ × ℚ} (fin : (Set.range f).Finite) (base : 0<W 0)
    (input : ∀ i, 8*W (i+1)=9*W i+5*bit (b i))
    (mi : StrictMono I) (mt : StrictMono T)
    (ci : ∀ j, I (j+1)-I j ≤ K) (ct : ∀ j, T (j+1)-T j ≤ L)
    (eq : ∀ i, (shortcutStep^[T i] y:ℚ)=(f i).1*((W (I i):ℚ)/5)-(f i).2)
    (pos : ∀ i, 0 < (f i).1) :
    ∃ J D : ℕ, ∀ j ≥ J, T j ≤ 3*I j+D ∧ 3*I j ≤ T j+D := by
  obtain ⟨g,fg,_,eg,sg⟩ := advance_forms fin input eq pos
    (k:=fun j => I (j+1)-I j) (l:=fun j => T (j+1)-T j) ci ct
  have grows : StrictMono W := by
    apply strictMono_nat_of_lt_succ
    intro j
    have x := input j
    have p := Wpos base input j
    omega
  have e (i : ℕ) : (f (i+1)).1*((W (I (i+1)):ℚ)/5)-(f (i+1)).2 =
      (g i).1*((W (I (i+1)):ℚ)/5)-(g i).2 := by
    have a := eg i
    rw [Nat.add_sub_of_le (mt.monotone (Nat.le_succ i)),
      Nat.add_sub_of_le (mi.monotone (Nat.le_succ i)),eq] at a
    exact a
  obtain ⟨J,s⟩ := compare_forms grows
    (I:=fun i => I (i+1)) (fun _ _ h => mi (Nat.succ_lt_succ h))
    (after fin (·+1)) fg e
  refine ⟨J,clock_bound fin pos mi mt ?_⟩
  intro i hi
  rw [s i hi]
  exact sg i

/-- Finite positive rational affine switching with arbitrary bounded gaps
along an actual shortcut orbit. Under the full-language hypothesis only
the two indicated tails are possible, even after moving cuts. -/
theorem moving_cuts {W I T : ℕ → ℕ} {b : ℕ → Bool} {y K L : ℕ}
    {f : ℕ → ℚ × ℚ} (fin : (Set.range f).Finite) (base : 0<W 0)
    (input : ∀ i, 8*W (i+1)=9*W i+5*bit (b i))
    (mi : StrictMono I) (mt : StrictMono T)
    (ci : ∀ j, I (j+1)-I j ≤ K) (ct : ∀ j, T (j+1)-T j ≤ L)
    (eq : ∀ i, (shortcutStep^[T i] y:ℚ)=(f i).1*((W (I i):ℚ)/5)-(f i).2)
    (pos : ∀ i, 0 < (f i).1) (full : Rich b) :
    ∃ k l : ℕ, Only (fun i => W (k+i))
      (fun i => shortcutStep^[l+3*i] y) (fun i => b (k+i)) := by
  obtain ⟨J,D,bounds⟩ := synchronize fin base input mi mt ci ct eq pos
  choose j hj lo hi using intervals mi J
  let k i := I J+i-I (j i)
  let l i := 3*(I J+i)+D-T (j i)
  have ck (i : ℕ) : k i ≤ K := by
    have := ci (j i)
    have := hi i
    unfold k
    omega
  have cl (i : ℕ) : l i ≤ 3*K+2*D := by
    have := bounds (j i) (hj i)
    have h := ck i
    unfold k at h
    unfold l
    omega
  obtain ⟨g,fg,pg,eg,_⟩ := advance_forms (after fin j) input
    (I:=fun i => I (j i)) (T:=fun i => T (j i))
    (fun i => eq (j i)) (fun i => pos (j i)) ck cl
  let Y (i : ℕ) := shortcutStep^[3*(I J+i)+D] y
  have e (i : ℕ) : (Y i:ℚ)=(g i).1*((W (I J+i):ℚ)/5)-(g i).2 := by
    have h := eg i
    have := bounds (j i) (hj i)
    have a := lo i
    unfold k l at h
    rw [Nat.add_sub_of_le (show T (j i) ≤ 3*(I J+i)+D by omega),Nat.add_sub_of_le a] at h
    exact h
  have tick (i : ℕ) : Y (i+1)=shortcutStep^[3] (Y i) := by
    unfold Y
    rw [← iterate_add_apply]
    congr 1
    omega
  obtain ⟨u,v,h,r⟩ := aligned (W:=fun i => W (I J+i)) (b:=fun i => b (I J+i))
    fg (Wpos base input (I J)) (fun i => input (I J+i)) tick e pg (full_tail b full (I J))
  refine ⟨I J+u,h+(3*(I J+v)+D),?_⟩
  have a : (fun i => shortcutStep^[h] (Y (v+i))) =
      (fun i => shortcutStep^[h+(3*(I J+v)+D)+3*i] y) := by
    funext i
    unfold Y
    rw [← iterate_add_apply]
    congr 1
    omega
  rw [a] at r
  simpa only [Nat.add_assoc] using r

end CollatzConjecture.PairedChart

namespace CollatzConjecture.PairedChart
open Function

/-- When the first paired coordinate is prime to 5, switching leaves
only the original alternative. -/
theorem merge_of_coprime {W Y : ℕ → ℕ} {b : ℕ → Bool}
    (input : ∀ i, 8*W (i+1)=9*W i+5*bit (b i)) (h5 : W 0 % 5 ≠ 0)
    {k : ℕ} (c : Only (fun i => W (k+i)) Y (fun i => b (k+i))) :
    ∀ i, Y i + 5 = W (k+i) := by
  have nonzero (i : ℕ) : W i % 5 ≠ 0 := by
    induction i with
    | zero => exact h5
    | succ i ih => have := input i; omega
  rcases c with p|p
  · have e : 5*Y 0+35 = 3*W (k+0) := (p 0).1
    have := nonzero (k+0)
    omega
  · exact fun i => (p i).1

end CollatzConjecture.PairedChart
