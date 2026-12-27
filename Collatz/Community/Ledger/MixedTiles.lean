import Collatz.Ledger.HLPriority
import Collatz.Community.Ledger.PairClockApplications

/-!
# An affine visitor removing a family with both 11 and 55

For n-713e0c7973 prove the full disjoint dictionary. Arbitrary
concatenations of 1, 511111, 5511111 give legal gaps 1, 211222, 2115312
on an actual escaping visitor with aperiodic parity. The affine ratio
is 167/729 on the shifted marks, with no assumption modulo five.
The four-flat overlap extension is separate.
-/

namespace CollatzConjecture.AffineTiles

def ticks (w : List ℕ) := w.sum

def pulse : List ℕ → ℕ
  | [] => 0
  | e :: w => 3^w.length * (2^e - 2) + 2^e * pulse w

def legal : List ℕ → ℕ → ℕ → Prop
  | [], u, v => u = v ∧ Even u ∧ 0 < u
  | e :: w, u, v => 0 < e ∧ Even u ∧ 0 < u ∧
      ∃ z, 2^e*z = 3*u+(2^e-2) ∧ legal w z v

private theorem combine {e u v : ℕ} {w : List ℕ} :
    2^(e::w).sum * v = 3^(e::w).length * u + pulse (e::w) ↔
    2^e*(2^w.sum*v) = 3^w.length*(3*u+(2^e-2))+2^e*pulse w := by
  simp only [List.sum_cons,List.length_cons,pulse,pow_add,pow_succ]
  constructor <;> intro h <;> nlinarith only [h]

private theorem head_even {e u z : ℕ} (pos : 0<e) (edge : 2^e*z = 3*u+(2^e-2)) :
    Even u := by
  cases e with
  | zero => omega
  | succ n =>
    rw [pow_succ',Nat.mul_assoc] at edge
    exact Nat.even_iff.mpr (by omega)

theorem legal_iff {w : List ℕ} {u v : ℕ} (hw : ∀ e ∈ w, 0 < e) (hu : 0 < u)
    (hv : 0 < v) (hev : Even v) :
    legal w u v ↔ 2^w.sum * v = 3^w.length * u + pulse w := by
  induction w generalizing u with
  | nil =>
    simp only [legal,List.sum_nil,List.length_nil,pulse,pow_zero,one_mul,add_zero]
    exact ⟨fun h => h.1.symm,fun h => ⟨h.symm,h ▸ hev,h ▸ hv⟩⟩
  | cons e w ih =>
    have pe := hw e (.head _)
    have tail : ∀ t ∈ w, 0<t := fun t ht => hw t (.tail _ ht)
    rw [combine]
    constructor
    · rintro ⟨_,_,_,z,edge,path⟩
      have pz : 0<z := by
        by_contra! hz
        rw [show z=0 by omega,mul_zero] at edge
        omega
      have suffix := (ih tail pz).mp path
      rw [suffix,←edge]; ring
    · intro all
      have cp : Nat.Coprime (2^e) (3^w.length) :=
        ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
      have both : 2^e ∣ 3^w.length*(3*u+(2^e-2))+2^e*pulse w := ⟨_,all.symm⟩
      have div : 2^e ∣ 3*u+(2^e-2) := cp.dvd_of_dvd_mul_left
        (by simpa using Nat.dvd_sub both (dvd_mul_right (2^e) (pulse w)))
      obtain ⟨z,edge⟩ := div
      have pz : 0<z := by
        by_contra! hz
        rw [show z=0 by omega,mul_zero] at edge
        omega
      refine ⟨pe,head_even pe edge.symm,hu,z,edge.symm,(ih tail pz).mpr ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e)
      rw [all,edge]; ring

#print axioms legal_iff
end CollatzConjecture.AffineTiles

namespace CollatzConjecture.AffineTiles

/-- Undo the shift by one along a legal packet, including both endpoints. -/
private theorem trace {w : List ℕ} {u v : ℕ} (path : legal w u v) :
    ∃ g : ℕ → ℕ, g 0 + 1 = u ∧ g w.length + 1 = v ∧
      ∀ k, k < w.length → 0 < w[k]! ∧ 2^(w[k]!)*g (k+1) = 3*g k+1 := by
  induction w generalizing u with
  | nil =>
    obtain ⟨rfl,_,pv⟩ := path
    refine ⟨fun _ => u-1,by change u-1+1=u; omega,by change u-1+1=u; omega,?_⟩
    simp
  | cons e w ih =>
    obtain ⟨pe,_,pu,z,edge,suffix⟩ := path
    obtain ⟨tail,head,last,run⟩ := ih suffix
    let g : ℕ → ℕ | 0 => u-1 | n+1 => tail n
    refine ⟨g,by dsimp [g]; omega,last,?_⟩
    intro k hk
    cases k with
    | zero =>
      change 0<e ∧ 2^e*tail 0=3*(u-1)+1
      refine ⟨pe,?_⟩
      rw [←head,Nat.mul_add,mul_one] at edge
      have large : 2≤2^e := by
        exact Nat.le_of_dvd (Nat.two_pow_pos e) (dvd_pow_self 2 (by omega))
      omega
    | succ k =>
      have hk' : k<w.length := by simpa using hk
      simpa [g] using run k hk'

/-- Concatenating legal words of positive length gives one infinite
unshifted orbit with the prescribed exponents and boundary values. -/
theorem splice {W : ℕ → List ℕ} {s v : ℕ → ℕ} (hz : s 0 = 0) (hs : StrictMono s)
    (hl : ∀ i, s (i+1) = s i + (W i).length)
    (hut : ∀ i, legal (W i) (v i) (v (i+1))) :
    ∃ y f : ℕ → ℕ, (∀ i, 0 < f i) ∧ (∀ i, 2^(f i)*y (i+1) = 3*y i+1) ∧
      (∀ i, y (s i)+1 = v i) ∧ ∀ i k, k < (W i).length → f (s i+k) = (W i)[k]! := by
  classical
  choose g head last run using fun i => trace (hut i)
  have nonempty (i : ℕ) : 0 < (W i).length := by
    have grow := hs (Nat.lt_succ_self i)
    rw [hl] at grow
    omega
  have cover (n : ℕ) : ∃ i k, n = s i+k ∧ k < (W i).length := by
    induction n with
    | zero => exact ⟨0,0,by rw [hz],nonempty 0⟩
    | succ n ih =>
      obtain ⟨i,k,rfl,hk⟩ := ih
      by_cases next : k+1 < (W i).length
      · exact ⟨i,k+1,rfl,next⟩
      · exact ⟨i+1,0,by rw [hl]; omega,nonempty _⟩
  have lookup := cover
  choose block offset atPoint inside using lookup
  have unique (i k : ℕ) (hk : k < (W i).length) :
      block (s i+k)=i ∧ offset (s i+k)=k := by
    let j := block (s i+k)
    have eq : s i+k = s j+offset (s i+k) := atPoint _
    have hj : offset (s i+k) < (W j).length := inside _
    have same : j=i := by
      rcases lt_trichotomy j i with ji | ji | ij
      · have le := hs.monotone (Nat.succ_le_of_lt ji)
        rw [hl] at le
        omega
      · exact ji
      · have le := hs.monotone (Nat.succ_le_of_lt ij)
        rw [hl] at le
        omega
    rw [same] at eq
    exact ⟨same,by omega⟩
  let y (n : ℕ) := g (block n) (offset n)
  let f (n : ℕ) := (W (block n))[offset n]!
  have local_y (i k : ℕ) (hk : k<(W i).length) : y (s i+k)=g i k := by
    obtain ⟨b,d⟩ := unique i k hk
    simp only [y,b,d]
  have local_f (i k : ℕ) (hk : k<(W i).length) : f (s i+k)=(W i)[k]! := by
    obtain ⟨b,d⟩ := unique i k hk
    simp only [f,b,d]
  have start (i : ℕ) : y (s i)+1=v i := by
    have sy : y (s i) = g i 0 := by simpa using local_y i 0 (nonempty i)
    rw [sy,head]
  refine ⟨y,f,fun n => (run (block n) _ (inside n)).1,?_,start,local_f⟩
  intro n
  obtain ⟨i,k,rfl,hk⟩ := cover n
  rw [local_f i k hk,local_y i k hk]
  have edge := (run i k hk).2
  by_cases next : k+1 < (W i).length
  · rw [Nat.add_assoc,local_y i (k+1) next]
    exact edge
  · have endk : k+1=(W i).length := by omega
    have eq : s i+k+1=s (i+1) := by rw [hl]; omega
    have same : y (s (i+1)) = g i (k+1) := by
      have left := start (i+1)
      have right := last i
      rw [endk]; omega
    rw [eq,same]; exact edge

#print axioms splice
end CollatzConjecture.AffineTiles

/-!
# Periodicity under decoding at marker boundaries

The entire suffix at a boundary determines its tag, and the tag determines
the distance to the next boundary. Repeated suffixes therefore synchronize
all later boundaries, even when block lengths vary. If the same tag also
specifies the corresponding source block, periodicity transfers back to
the source.
-/

namespace CollatzConjecture.AffineTiles

private theorem boundary_repeat {b s : ℕ → ℕ} (hs : StrictMono s)
    (hp : ∃ n d : ℕ, 0 < d ∧ ∀ i ≥ n, b (i+d) = b i) :
    ∃ i j, i < j ∧ ∀ k : ℕ, b (s i+k) = b (s j+k) := by
  obtain ⟨n,d,hd,per⟩ := hp
  have periods (a : ℕ) (ha : n ≤ a) (r : ℕ) : b (a+d*r) = b a := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, per (a+d*r) (by omega), ih]
  obtain ⟨u,v,hne,eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun z : ℕ => (⟨s (n+z) % d, Nat.mod_lt _ hd⟩ : Fin d))
  have hm : s (n+u) % d = s (n+v) % d := congrArg Fin.val eq
  have same (k : ℕ) : b (s (n+u)+k) = b (s (n+v)+k) := by
    have hu : n+u ≤ s (n+u) := hs.id_le (n+u)
    have hv : n+v ≤ s (n+v) := hs.id_le (n+v)
    have add : s (n+u)+k+d*(s (n+v)/d) = s (n+v)+k+d*(s (n+u)/d) := by
      have ru := Nat.mod_add_div (s (n+u)) d
      have rv := Nat.mod_add_div (s (n+v)) d
      omega
    rw [← periods (s (n+u)+k) (by omega) (s (n+v)/d), add,
      periods (s (n+v)+k) (by omega)]
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨n+u,n+v,by omega,same⟩
  · exact ⟨n+v,n+u,by omega,fun k => (same k).symm⟩

theorem decode_period {b : ℕ → ℕ} {s : ℕ → ℕ} {tag : ℕ → ℕ} {len : ℕ → ℕ}
    {read : (ℕ → ℕ) → ℕ} (hs : StrictMono s)
    (hl : ∀ i, s (i+1) = s i + len (tag i))
    (hr : ∀ i, read (fun k => b (s i + k)) = tag i)
    (hp : ∃ n d : ℕ, 0 < d ∧ ∀ i ≥ n, b (i+d) = b i) :
    ∃ i j, i < j ∧ ∀ k : ℕ, tag (i+k) = tag (j+k) := by
  have decode (i j : ℕ) (he : ∀ k : ℕ, b (s i+k) = b (s j+k)) :
      tag i = tag j := by
    rw [← hr i, ← hr j]
    exact congrArg read (funext he)
  obtain ⟨i,j,hij,base⟩ := boundary_repeat hs hp
  have sync (k : ℕ) : ∀ r : ℕ, b (s (i+k)+r) = b (s (j+k)+r) := by
    induction k with
    | zero => exact base
    | succ k ih =>
      intro r
      rw [Nat.add_succ, Nat.add_succ j, hl, hl, decode _ _ ih,
        Nat.add_assoc, Nat.add_assoc]
      exact ih _
  exact ⟨i,j,hij,fun k => decode _ _ (sync k)⟩

theorem decode_orig {b : ℕ → ℕ} {s : ℕ → ℕ} {tag : ℕ → ℕ} {len : ℕ → ℕ}
    {read : (ℕ → ℕ) → ℕ} {src : ℕ → ℕ} (hs : StrictMono s)
    (hl : ∀ i, s (i+1) = s i + len (tag i))
    (hr : ∀ i, read (fun k => b (s i + k)) = tag i)
    (hp : ∃ n d : ℕ, 0 < d ∧ ∀ i ≥ n, b (i+d) = b i)
    (hsrc : ∀ i j, tag i = tag j → ∀ k < len (tag i), src (s i + k) = src (s j + k)) :
    ∃ i j, i < j ∧ ∀ k : ℕ, src (i+k) = src (j+k) := by
  obtain ⟨i,j,hij,tags⟩ := decode_period hs hl hr hp
  have blocks (r k : ℕ) : src (s (i+k)+r) = src (s (j+k)+r) := by
    induction r using Nat.strong_induction_on generalizing k with
    | ind r ih =>
      by_cases h : r < len (tag (i+k))
      · exact hsrc _ _ (tags k) r h
      have pos := hs (Nat.lt_succ_self (i+k))
      rw [hl] at pos
      have cut : len (tag (i+k)) + (r-len (tag (i+k))) = r :=
        Nat.add_sub_of_le (le_of_not_gt h)
      have tail := ih (r-len (tag (i+k))) (by omega) (k+1)
      rw [← Nat.add_assoc i k, ← Nat.add_assoc j k, hl, hl, ← tags k,
        Nat.add_assoc, Nat.add_assoc, cut] at tail
      exact tail
  exact ⟨s i,s j,hs hij,fun k => blocks k 0⟩

#print axioms decode_period
#print axioms decode_orig

end CollatzConjecture.AffineTiles

/-!
# Decoding the three tiles from output parity

At a boundary, an odd first symbol identifies the singleton tile. The
other two tiles start with an even symbol and have opposite parities at
the fourth symbol. Thus the output parity determines the source block
and its full length.
-/

namespace CollatzConjecture.AffineTiles

def src (a : ℕ) : List ℕ :=
  if a = 1 then [5,1,1,1,1,1] else if a = 2 then [5,5,1,1,1,1,1] else [1]

def dst (a : ℕ) : List ℕ :=
  if a = 1 then [2,1,1,2,2,2] else if a = 2 then [2,1,1,5,3,1,2] else [1]

theorem same_length (a : ℕ) : (dst a).length = (src a).length := by
  unfold dst src
  split
  · rfl
  split <;> rfl

private def readParity (z : ℕ → ℕ) : ℕ :=
  if z 0 = 1 then 0 else if z 3 = 0 then 1 else 2

theorem decode_tiles {s tag e f : ℕ → ℕ} (hs : StrictMono s)
    (hl : ∀ i, s (i+1) = s i + (src (tag i)).length)
    (ht : ∀ i, tag i ≤ 2)
    (hx : ∀ i k, k < (src (tag i)).length → e (s i+k) = (src (tag i))[k]!)
    (hy : ∀ i k, k < (dst (tag i)).length → f (s i+k) = (dst (tag i))[k]!)
    (hp : ∃ n d : ℕ, 0 < d ∧ ∀ i ≥ n, f (i+d)%2 = f i%2) :
    ∃ i j, i < j ∧ ∀ k : ℕ, e (i+k) = e (j+k) := by
  refine decode_orig (b := fun i => f i % 2) (tag := tag)
    (len := fun a => (src a).length) (read := readParity) hs hl ?_ hp ?_
  · intro i
    have bound := ht i
    dsimp only [readParity]
    rcases (show tag i = 0 ∨ tag i = 1 ∨ tag i = 2 by omega) with h|h|h
    · have h0 := hy i 0 (by rw [h]; decide)
      rw [h] at h0
      simp only [h,h0]
      rfl
    · have h0 := hy i 0 (by rw [h]; decide)
      have h3 := hy i 3 (by rw [h]; decide)
      rw [h] at h0 h3
      simp only [h,h0,h3]
      rfl
    · have h0 := hy i 0 (by rw [h]; decide)
      have h3 := hy i 3 (by rw [h]; decide)
      rw [h] at h0 h3
      simp only [h,h0,h3]
      rfl
  · intro i j he k hk
    rw [hx i k hk, hx j k (by rw [← he]; exact hk), he]

#print axioms same_length
#print axioms decode_tiles

end CollatzConjecture.AffineTiles

namespace CollatzConjecture.AffineTiles

variable {x e s tag : ℕ → ℕ}

theorem block_affine (pos : ∀ i, 0 < e i) (step : ∀ i, 2^(e i)*x (i+1)=3*x i+1)
    (w : List ℕ) (n : ℕ) (bits : ∀ k, k < w.length → e (n+k) = w[k]!) :
    2^w.sum * (x (n+w.length)+1) = 3^w.length * (x n+1) + pulse w := by
  induction w generalizing n with
  | nil => simp [pulse]
  | cons a w ih =>
    have eq : e n = a := bits 0 (by simp)
    have hp : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1 ≤ a by rw [← eq]; exact pos n)
    have hs := step n
    rw [eq] at hs
    have hj := ih (n+1) (by
      intro k hk
      rw [show n+1+k=n+(k+1) by omega]
      exact bits (k+1) (by simpa using hk))
    have ha : 2^a*(x (n+1)+1) = 3*(x n+1)+(2^a-2) := by
      rw [Nat.mul_add]; omega
    rw [List.sum_cons,List.length_cons,pow_add,pulse,pow_succ,show n+(w.length+1)=n+1+w.length by omega,
      Nat.mul_assoc,hj,mul_add,mul_left_comm (2^a) (3^w.length),ha]
    ring

theorem entry {a u v : ℕ} (ha : a = 1 ∨ a = 2)
    (h : 2^(src a).sum * v = 3^(src a).length * u + pulse (src a)) : 729 ∣ v := by
  rcases ha with rfl|rfl
  · change 1024 * v = 729 * u + 7290 at h
    omega
  · change 32768 * v = 2187 * u + 255150 at h
    omega

theorem carry {a u v : ℕ} (ht : a ≤ 2) (hu : 729 ∣ u)
    (h : 2^(src a).sum * v = 3^(src a).length * u + pulse (src a)) : 729 ∣ v := by
  by_cases h0 : a=0
  · subst a
    change 2 * v = 3 * u + 0 at h
    omega
  exact entry (by omega) h

def scale (u : ℕ) := 167 * (u / 729)

theorem scale_eq {u : ℕ} (hu : 729 ∣ u) : 729*scale u=167*u := by
  unfold scale
  have := Nat.mul_div_cancel' hu
  omega

private theorem scale_block {a u v : ℕ} (ha : a ≤ 2) (hu : 729 ∣ u) (hv : 729 ∣ v)
    (pu : 0 < u) (pv : 0 < v) (ev : Even v)
    (h : 2^(src a).sum * v = 3^(src a).length * u + pulse (src a)) :
    legal (dst a) (scale u) (scale v) := by
  have su := scale_eq hu
  have sv := scale_eq hv
  apply (legal_iff (by interval_cases a <;> decide) (by omega) (by omega)
    (Nat.even_iff.mpr (by rw [Nat.even_iff] at ev; omega))).mpr
  interval_cases a
  · change 2 * v = 3 * u + 0 at h
    change 2 * scale v = 3 * scale u + 0
    omega
  · change 1024 * v = 729 * u + 7290 at h
    change 1024 * scale v = 729 * scale u + 1670
    omega
  · change 32768 * v = 2187 * u + 255150 at h
    change 32768 * scale v = 2187 * scale u + 58450
    omega

def Mixed (e s tag : ℕ → ℕ) : Prop :=
  s 0 = 0 ∧ StrictMono s ∧ (∀ i, s (i+1)=s i+(src (tag i)).length) ∧
  (∀ i, tag i ≤ 2) ∧ ∀ i k, k < (src (tag i)).length → e (s i+k) = (src (tag i))[k]!

def NoPeriod (e : ℕ → ℕ) : Prop :=
  ¬ ∃ n d : ℕ, 0 < d ∧ ∀ i ≥ n, e (i+d)%2 = e i%2

theorem transform (pos : ∀ i, 0 < e i) (step : ∀ i, 2^(e i)*x (i+1)=3*x i+1)
    (free : ∀ i j, (∀ k : ℕ, e (i+k) = e (j+k)) → i=j)
    (h : Mixed e s tag) (init : 729 ∣ x 0+1) :
    ∃ y f : ℕ → ℕ, (∀ i, 0 < f i) ∧ (∀ i, 2^(f i)*y (i+1)=3*y i+1) ∧
      (∀ i, 729*(y (s i)+1)=167*(x (s i)+1)) ∧ NoPeriod f := by
  obtain ⟨hz,hs,hl,ht,hx⟩ := h
  let u (i : ℕ) := x (s i)+1
  have eq (i : ℕ) : 2^(src (tag i)).sum * u (i+1) =
      3^(src (tag i)).length * u i + pulse (src (tag i)) := by
    unfold u
    rw [hl]
    exact block_affine pos step _ _ (hx i)
  have hd (i : ℕ) : 729 ∣ u i := by
    induction i with
    | zero => simpa [u,hz] using init
    | succ i ih => exact carry (ht i) ih (eq i)
  have ev (i : ℕ) : Even (u i) := by
    have a := step (s i)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (pos (s i)).ne'
    rw [hk,pow_succ',mul_assoc] at a
    unfold u; rw [Nat.even_iff]; omega
  have path (i : ℕ) : legal (dst (tag i)) (scale (u i)) (scale (u (i+1))) :=
    scale_block (ht i) (hd i) (hd (i+1)) (Nat.succ_pos _) (Nat.succ_pos _) (ev (i+1)) (eq i)
  obtain ⟨y,f,yp,ys,hb,hy⟩ := splice (W := fun i => dst (tag i)) (v := fun i => scale (u i))
    hz hs (fun i => by rw [same_length]; exact hl i) path
  refine ⟨y,f,yp,ys,fun i => by rw [hb]; exact scale_eq (hd i),?_⟩
  intro hp
  obtain ⟨i,j,lt,rep⟩ := decode_tiles hs hl ht hx hy hp
  exact lt.ne (free i j rep)

#print axioms transform
end CollatzConjecture.AffineTiles

namespace CollatzConjecture.AffineTiles

variable {x e s tag : ℕ → ℕ}

theorem Mixed.restart (h : Mixed e s tag) (j : ℕ) : Mixed (fun n => e (s j+n))
    (fun i => s (j+i)-s j) (fun i => tag (j+i)) := by
  obtain ⟨_,hs,hl,ht,hx⟩ := h
  have lo (i : ℕ) : s j ≤ s (j+i) := hs.monotone (by omega)
  refine ⟨by simp,?_,?_,fun i => ht _,?_⟩
  · intro a b ab
    have := hs (show j+a < j+b by omega)
    have := lo a
    dsimp; omega
  · intro i
    dsimp
    rw [← Nat.add_assoc,hl]
    have := lo i
    omega
  · intro i k hk
    have := lo i
    dsimp
    rw [show s j+(s (j+i)-s j+k)=s (j+i)+k by omega]
    exact hx _ _ hk

theorem Mixed.odd (h : Mixed e s tag) (n : ℕ) : e n%2 = 1 := by
  obtain ⟨hz,hs,hl,ht,hx⟩ := h
  have cover (n : ℕ) : ∃ i k, n = s i+k ∧ k < (src (tag i)).length := by
    have nonempty (i : ℕ) : 0 < (src (tag i)).length := by
      have a := hs (Nat.lt_succ_self i)
      rw [hl] at a; omega
    induction n with
    | zero => exact ⟨0,0,by rw [hz],nonempty 0⟩
    | succ n ih =>
      obtain ⟨i,k,rfl,hk⟩ := ih
      by_cases next : k+1 < (src (tag i)).length
      · exact ⟨i,k+1,rfl,next⟩
      · exact ⟨i+1,0,by rw [hl]; omega,nonempty _⟩
  obtain ⟨i,k,rfl,hk⟩ := cover n
  rw [hx i k hk]
  have t := ht i
  generalize tag i = a at *
  interval_cases a
  · change k < 1 at hk; interval_cases k; rfl
  · change k < 6 at hk; interval_cases k <;> rfl
  · change k < 7 at hk; interval_cases k <;> rfl

theorem full_transform (pos : ∀ i, 0 < e i) (step : ∀ i, 2^(e i)*x (i+1)=3*x i+1)
    (free : ∀ i j, (∀ k : ℕ, e (i+k) = e (j+k)) → i=j)
    (h : Mixed e s tag) :
    ∃ (y f r : ℕ → ℕ) (j : ℕ), (∀ i, 0 < f i) ∧ (∀ i, 2^(f i)*y (i+1)=3*y i+1) ∧
      (∀ i, 729*(y (r i)+1)=167*(x (s (j+i))+1)) ∧ NoPeriod f := by
  obtain ⟨hz,hs,hl,ht,hx⟩ := h
  have hit : ∃ i, tag i ≠ 0 := by
    by_contra! flat
    have a (i : ℕ) : s i = i := by
      induction i with
      | zero => exact hz
      | succ i ih => rw [hl,ih,flat]; rfl
    have b (i : ℕ) : e i = 1 := by
      have v := hx i 0 (by rw [flat]; decide)
      rw [a,flat] at v
      exact v
    have := free 0 1 (fun k => by rw [b,b])
    omega
  obtain ⟨i,hit⟩ := hit
  let j := i+1
  have ha := block_affine pos step _ _ (hx i)
  rw [← hl] at ha
  have hi := ht i
  have init : 729 ∣ x (s j)+1 := entry (by omega) ha
  have reset := Mixed.restart (e:=e) (s:=s) (tag:=tag) ⟨hz,hs,hl,ht,hx⟩ j
  obtain ⟨y,f,p,r,b,d⟩ := transform (x := fun n => x (s j+n)) (e:=fun n => e (s j+n))
    (fun k => pos _) (fun k => step (s j+k)) (by
      intro a b eq
      refine Nat.add_left_cancel (show s j + a = s j + b from ?_)
      exact free _ _ (fun k => by rw [Nat.add_assoc,Nat.add_assoc]; exact eq k))
    reset init
  refine ⟨y,f,fun n => s (j+n)-s j,j,p,r,?_,d⟩
  exact fun k => by
    have v := b k
    rwa [Nat.add_sub_of_le (hs.monotone (Nat.le_add_right _ _))] at v

#print axioms full_transform
end CollatzConjecture.AffineTiles

namespace CollatzConjecture.AffineTiles

variable {e f s tag : ℕ → ℕ}

private theorem modpower (a : ℕ) : (2 : ZMod 3)^(a%2) = 2^a := by
  have h : (2:ZMod 3)^2 = 1 := by decide
  conv => rhs; arg 2; rw [← Nat.mod_add_div a 2]
  rw [pow_add,pow_mul,h,one_pow,mul_one]

private theorem par {a b : ℕ} (v : (2 : ZMod 3)^a = 2^b) : a%2 = b%2 := by
  rw [← modpower a, ← modpower b] at v
  have ha := Nat.mod_lt a (by decide : 0 < 2)
  have hb := Nat.mod_lt b (by decide : 0 < 2)
  generalize a%2 = u at *
  generalize b%2 = w at *
  interval_cases u <;> interval_cases w <;> first | rfl | revert v; decide

theorem free_power (d : ℕ → ℕ) (rec : ∀ n, d (n+1) = d n + f n)
    (h : NoPeriod f) (i j : ℕ) (rep : ∀ k, (2:ZMod 3)^d (i+k) = 2^d (j+k)) : i=j := by
  have aux (a b : ℕ) (lt : a < b) (eq : ∀ k, (2:ZMod 3)^d (a+k) = 2^d (b+k)) : False := by
    apply h
    refine ⟨a,b-a,by omega,?_⟩
    intro n hn
    have r := par (eq (n-a))
    have r' := par (eq (n-a+1))
    rw [show a+(n-a)=n by omega,show b+(n-a)=n+(b-a) by omega] at r
    rw [show a+(n-a+1)=n+1 by omega,show b+(n-a+1)=n+(b-a)+1 by omega,rec,rec] at r'
    omega
  exact le_antisymm (le_of_not_gt (fun t => aux j i t (fun k => (rep k).symm)))
    (le_of_not_gt (fun t => aux i j t rep))

theorem repeat_power (h : Mixed e s tag) (d : ℕ → ℕ) (rec : ∀ n, d (n+1) = d n + e n)
    (k : ℕ) : (2:ZMod 3)^d k = 2^d (k+2) := by
  rw [← modpower (d k),← modpower (d (k+2)),rec (k+1),rec k]
  have := h.odd k
  have := h.odd (k+1)
  congr 1
  omega

#print axioms free_power
#print axioms repeat_power

end CollatzConjecture.AffineTiles
namespace CollatzConjecture.AffineTiles

open HLScopeFilter HLPriority

/-- Definitionally HLResidue.Aperiodic 3. Avoid importing the two
separate SignedPower files into the combined Community environment. -/
def FreeThree (a : ℕ → ℕ) : Prop :=
  ∀ i j : ℕ, (∀ n, (2 : ZMod 3)^date a (i+n) = 2^date a (j+n)) → i=j

variable {x e s tag : ℕ → ℕ}

theorem flat_residue (h : Mixed e s tag) : ¬ FreeThree e := by
  intro a
  have eq := a 0 2 (fun n => by
    rw [Nat.zero_add,Nat.add_comm 2 n]
    exact repeat_power h (date e) (fun i => by rw [date]) n)
  omega

/-- The first nontrivial tile pays the entry factor. There is no residue
condition on the initial odd mark, in particular no condition modulo 5. -/
theorem visitor (hx : Marks x e) (hu : HasUnboundedOrbit (x 0))
    (h : Mixed e s tag) : Available FreeThree := by
  obtain ⟨y,f,r,j,yp,ys,hb,hf⟩ :=
    full_transform hx.pos hx.step (fun _ _ => HLScopeLift.distinct hx hu) h
  have hy : Marks y f := ⟨yp,ys⟩
  refine ⟨y,f,hy,?_,free_power (date f) (fun i => by rw [date]) hf⟩
  intro B
  have esc : ∀ N, ∃ k, N < shortcutStep^[k] (x 0) := by
    by_contra! bad
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp hu)
      ((hasBoundedOrbit_iff_shortcutBound _).mpr bad)
  obtain ⟨l,_,hl⟩ := exists_last_visit_of_unbounded (le_max_left (x 0) (729*(B+1))) esc
  let i := l+1
  have lo : l < date e (s (j+i)) :=
    lt_of_lt_of_le (show l < j+i by unfold i; omega)
      ((h.2.1.id_le _).trans (hx.inc.id_le _))
  have hi := hl _ lo
  rw [hx.hit] at hi
  have big := lt_of_le_of_lt (le_max_right _ _) hi
  have u := hb i
  obtain ⟨t,ht⟩ := exists_collatzIterate_eq_shortcutIterate (date f (r i)) (y 0)
  exact ⟨t,by rw [ht,hy.hit]; omega⟩

/-- Applies at any suffix of an escape preferring the mod-3 flag first. -/
theorem excluded (hx : Marks x e) (hu : HasUnboundedOrbit (x 0))
    (hp : Available FreeThree → FreeThree e) (k : ℕ) :
    ¬ Mixed (fun n => e (k+n)) s tag := by
  intro h
  have a := visitor (HLScopeCommon.shift hx k) (HLScopeCommon.unb_shift hx hu k) h
  have date_step (n : ℕ) : date e (k+(n+1)) = date e (k+n)+e (k+n) := by
    rw [← Nat.add_assoc,date]
  have eq := hp a k (k+2) (fun n => by
    have m := repeat_power h (fun r => date e (k+r)) date_step n
    rw [show k+2+n=k+(n+2) by omega]
    exact m)
  omega

/-- This particular choice of escaping root is unconditional given escape.
Any additional preference inside its eligible class keeps the exclusion. -/
theorem reduction {m : ℕ} (hm : 0 < m) (hu : HasUnboundedOrbit m) :
    ∃ x e, Marks x e ∧ HasUnboundedOrbit (x 0) ∧
      (Available FreeThree → FreeThree e) ∧
      ∀ k s tag, ¬ Mixed (fun n => e (k+n)) s tag := by
  by_cases a : Available FreeThree
  · obtain ⟨x,e,hx,u,v⟩ := a
    exact ⟨x,e,hx,u,fun _ => v,fun k _ _ => excluded hx u (fun _ => v) k⟩
  obtain ⟨x,e,b⟩ := HLPriority.choose_first [] hm hu
  exact ⟨x,e,b.marks,b.escapes,fun t => (a t).elim,
    fun k _ _ => excluded b.marks b.escapes (fun t => (a t).elim) k⟩

#print axioms flat_residue
#print axioms visitor
#print axioms excluded
#print axioms reduction

end CollatzConjecture.AffineTiles
