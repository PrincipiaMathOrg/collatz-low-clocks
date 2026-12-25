import Collatz.Ledger.HLForcedReset

/-!
# An integer bound on divisibility following high pauses

For all positive p,q such that q divides p times the next odd mark
after every sufficiently large gap, bound W(q) by M times W(p).
Here W is any positive completely multiplicative weight. A change
b·y=a·x with W(a)<W(b) improves the optimal bound. No spacing
hypothesis is used in this comparison.
-/

namespace CollatzConjecture.HLMarkMinimum

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLAlign HLForcedReset HLRestartAffine

variable {x y e f s : Seq} {D : ℕ → ℤ} {a b p q j m n i r C z : ℕ}
variable {L : List Test}

private theorem start_le (hx : Marks x e) (hy : Marks y e) : x 0 ≤ y 0 := by
  let k := x 0
  have d : 2^date e k ∣ 3^k*(x 0-y 0) := by
    have v := Nat.dvd_sub (dvd_mul_right (2^date e k) (x k))
      (dvd_mul_right (2^date e k) (y k))
    rw [offset_eq hx,offset_eq hy] at v
    rw [Nat.mul_sub]
    exact (show 3^k*x 0-3^k*y 0 =
       3^k*x 0+offset e k-(3^k*y 0+offset e k) by omega).symm ▸ v
  have u := ((show (2:ℕ).Coprime 3 by decide).pow_right k |>.pow_left
    (date e k)).dvd_of_dvd_mul_left d
  by_contra! w
  have t := Nat.le_of_dvd (Nat.sub_pos_of_lt w) u
  have t' : x 0 < 2^date e k := (hx.inc.id_le k).trans_lt (Nat.lt_two_pow_self (n:=_))
  omega

theorem unique (hx : Marks x e) (hy : Marks y e) : x=y := by
  funext i
  have v := le_antisymm (start_le (HLScopeCommon.shift hx i) (HLScopeCommon.shift hy i))
    (start_le (HLScopeCommon.shift hy i) (HLScopeCommon.shift hx i))
  simpa using v

structure Weight where
  val : ℕ → ℕ
  pos : ∀ i, 0 < i → 0 < val i
  mul : ∀ i j, 0 < i → 0 < j → val (i*j) = val i*val j

def ordinary : Weight := ⟨id,fun _ h => h,fun _ _ _ _ => rfl⟩

variable {W : Weight}

def Clears (x e : Seq) (p q : ℕ) : Prop :=
  ∃ B, ∀ i, B < e i → q ∣ p*x (i+1)

def Bound (W : Weight) (x e : Seq) (n : ℕ) : Prop :=
  ∀ p q, 0<p → 0<q → Clears x e p q → W.val q ≤ n*W.val p

theorem Bound.mono (h : Bound W x e n) (v : n ≤ m) : Bound W x e m :=
  fun p q u w t => (h p q u w t).trans (Nat.mul_le_mul_right _ v)

theorem Clears.tail (h : Clears x e p q) (j : ℕ) :
    Clears (drop x j) (drop e j) p q := by
  obtain ⟨B,u⟩ := h
  refine ⟨B,fun i v => ?_⟩
  rw [drop,←Nat.add_assoc]
  exact u (j+i) v

theorem Clears.pre (h : Clears (drop x j) (drop e j) p q) : Clears x e p q := by
  obtain ⟨B,u⟩ := h
  let M := (Finset.range j).sup e
  refine ⟨max B M,?_⟩
  intro i v
  have w : j ≤ i := by
    by_contra! t
    have z : e i ≤ M := Finset.le_sup (f:=e) (Finset.mem_range.mpr t)
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le w
  rw [Nat.add_assoc]
  exact u i (show B<e (j+i) by omega)

theorem Bound.tail (h : Bound W x e n) (j : ℕ) :
    Bound W (drop x j) (drop e j) n :=
  fun p q u w t => h p q u w t.pre

theorem Bound.pre (h : Bound W (drop x j) (drop e j) n) : Bound W x e n :=
  fun p q u w t => h p q u w (t.tail j)

#print axioms unique

def Best (W : Weight) (e : Seq) : Prop :=
  ∀ i x, Marks x (drop e i) →
    ∀ {y f n}, Marks y f → HasUnboundedOrbit (y 0) → Bound W y f n → Bound W x (drop e i) n

theorem Best.tail (h : Best W e) (j : ℕ) : Best W (drop e j) := by
  intro i
  rw [drop_add]
  exact h _

theorem Best.pre (h : Best W e) (j : ℕ) : Best W (cons j e) := by
  have t (i : ℕ) : drop (cons j e) (i+1)=drop e i := by
    funext k
    rw [drop,show i+1+k=i+k+1 by omega,cons]
    rfl
  intro i
  rcases i with _|i
  · intro x hx y f n hy u v
    apply Bound.pre (j:=1)
    have m : Marks (drop x 1) (drop (drop (cons j e) 0) 1) :=
      HLScopeCommon.shift hx 1
    rw [drop_add,t] at m ⊢
    exact h 0 _ m hy u v
  rw [t]
  exact h _

theorem Best.apply (h : Best W e) (hx : Marks x e)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0)) (v : Bound W y f n) :
    Bound W x e n := by
  have eq : drop e 0=e := by funext i; simp [drop]
  have t := h 0
  rw [eq] at t
  exact t x hx hy u v

def test (W : Weight) := HLUnboundedGaps.test (Best W) (fun p i => p.tail i)

theorem stable (W : Weight) : Prefix (test W) :=
  HLUnboundedGaps.stable _ _ (fun p j => p.pre j)

theorem accepts (W : Weight) : Accepts (test W) := HLUnboundedGaps.accepts _ _

theorem available (W : Weight) (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) :
    Available (test W).holds := by
  classical
  let P (n : ℕ) := ∃ y f, Marks y f ∧ HasUnboundedOrbit (y 0) ∧ Bound W y f n
  by_cases v : ∃ n, P n
  · obtain ⟨y,f,hy,w,t⟩ := Nat.find_spec v
    refine ⟨y,f,hy,w,Or.inr ?_⟩
    intro i z hz z' g n hz' uz r
    have eq : z=drop y i := unique hz (HLScopeCommon.shift hy i)
    rw [eq]
    exact (t.mono (Nat.find_min' v ⟨z',g,hz',uz,r⟩)).tail i
  refine ⟨x,e,hx,u,Or.inr ?_⟩
  intro i z hz y f n hy w t
  exact absurd ⟨n,y,f,hy,w,t⟩ v

theorem selected (h : Preferred (test W) L x e) (m : test W ∈ L)
    (p : keep (tests L) e f) (q : ¬Bounded f) : Best W f :=
  (p (test W) (by simp [tests,m]) (h.priority (available W h.min.marks h.min.escapes))).resolve_left q

#print axioms stable
#print axioms accepts
#print axioms available
#print axioms selected

theorem Weight.unit (W : Weight) : W.val 1=1 := by
  have u := W.pos 1 (by decide)
  apply Nat.eq_of_mul_eq_mul_left u
  simpa only [one_mul,mul_one] using (W.mul 1 1 (by decide) (by decide)).symm

/-- Reduce denominators before applying an integer bound. -/
theorem of_integer (h : ∀ d, 0<d → Clears x e 1 d → W.val d ≤ n) :
    Bound W x e n := by
  intro p q hp hq u
  let g := Nat.gcd p q
  have hg : 0<g := Nat.gcd_pos_of_pos_left q hp
  have pp : g*(p/g)=p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have qq : g*(q/g)=q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have v : 0<p/g := by
    by_contra! r
    rw [Nat.eq_zero_of_le_zero r,mul_zero] at pp
    omega
  have w : 0<q/g := by
    by_contra! r
    rw [Nat.eq_zero_of_le_zero r,mul_zero] at qq
    omega
  have c : Nat.Coprime (p/g) (q/g) := Nat.coprime_div_gcd_div_gcd hg
  have z : Clears x e 1 (q/g) := by
    obtain ⟨B,v⟩ := u
    refine ⟨B,fun i t => ?_⟩
    rw [one_mul]
    apply c.symm.dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left hg).mp
    rw [qq,←mul_assoc,pp]
    exact v i t
  calc
    W.val q = W.val g * W.val (q/g) := by rw [← W.mul g _ hg w,qq]
    _ ≤ W.val g * n := Nat.mul_le_mul_left _ (h _ w z)
    _ = n * W.val g := Nat.mul_comm _ _
    _ ≤ n * W.val p := Nat.mul_le_mul_left _ (by
      simpa only [← W.mul g (p/g) hg v,pp] using
        Nat.le_mul_of_pos_right (W.val g) (W.pos _ v))

theorem Bound.descend (h : Bound W x e n) (v : Dominated e f)
    (au : 0<a) (bu : 0<b) (lt : W.val a < W.val b)
    (l : ∃ C, ∀ i, C<e i → b*y (i+1)=a*x (i+1)) :
    ∃ m<n, Bound W y f m := by
  have one := h 1 1 (by decide) (by decide) ⟨0,fun _ _ => one_dvd _⟩
  rw [W.unit,mul_one] at one
  refine ⟨n-1,by omega,of_integer ?_⟩
  rintro d dp ⟨B,t⟩
  obtain ⟨C,u⟩ := l
  obtain ⟨E,o⟩ := v B
  have z : Clears x e a (b*d) := by
    refine ⟨max C E,fun i p => ?_⟩
    rw [←u i (by omega)]
    have s := t i (o i (by omega))
    rw [one_mul] at s
    exact Nat.mul_dvd_mul_left _ s
  have w := h a (b*d) au (Nat.mul_pos bu dp) z
  rw [W.mul _ _ bu dp] at w
  by_contra! m
  have y := (Nat.mul_lt_mul_of_pos_right lt (W.pos d dp)).trans_le w
  rw [Nat.mul_comm n] at y
  exact (not_lt_of_ge (Nat.mul_le_mul_left (W.val a) (by omega : n ≤ W.val d))) y

#print axioms of_integer
#print axioms Bound.descend

theorem Best.blocks (h : Best W e) (hx : Marks x e) (q : ∃ n, Bound W x e n)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0)) (v : Dominated e f)
    (au : 0<a) (bu : 0<b) (lt : W.val a < W.val b)
    (l : ∃ C, ∀ i, C<e i → b*y (i+1)=a*x (i+1)) : False := by
  classical
  obtain ⟨m,w,t⟩ := (Nat.find_spec q).descend v au bu lt l
  exact Nat.find_min q w (h.apply hx hy u t)

theorem no_path (best : Best W e) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (q : ∃ n, Bound W x e n) (lt : W.val a < W.val b)
    (h : Path e f s D a b r C) (start : At (node a b r s D 0) (x 0) z) : False := by
  obtain ⟨y,hy,w,_,t⟩ := h.visitor hx u start
  obtain ⟨B,_,_,v⟩ := h.contacts hx hy t
  exact best.blocks hx q hy w h.dom h.oa.pos h.ob.pos lt ⟨B,fun i p => (v i p).2⟩

theorem ordinary_of_low (hx : Marks x e) (v : HLPairMinimum.Low e n) :
    Bound ordinary x e n := by
  apply of_integer
  rintro d dp ⟨B,w⟩
  obtain ⟨i,k,p,q,r,t⟩ := v B
  have a := w i q
  have b := w (i+k) r
  rw [one_mul] at a b
  rw [show i+k+1=i+1+k by omega] at b
  have g : 2^date (drop e (i+1)) k*x (i+1+k) =
      3^k*x (i+1)+offset (drop e (i+1)) k :=
    offset_eq (HLScopeCommon.shift hx (i+1)) k
  have y := dvd_mul_of_dvd_right b (2^date (drop e (i+1)) k)
  rw [g] at y
  have z := (Nat.dvd_add_right (dvd_mul_of_dvd_right a (3^k))).mp y
  exact (Nat.le_of_dvd (offset_pos _ p) z).trans t

theorem ordinary_of_tall (hx : Marks x e) (v : ∃ d, TallPairs e d) :
    ∃ n, Bound ordinary x e n := by
  obtain ⟨n,h⟩ := HLPairMinimum.low_of_tall v
  exact ⟨n,ordinary_of_low hx h⟩

#print axioms Best.blocks
#print axioms no_path
#print axioms ordinary_of_tall

end CollatzConjecture.HLMarkMinimum
