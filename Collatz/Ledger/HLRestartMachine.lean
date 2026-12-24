import Collatz.Ledger.HLRestartAffine

/-!
# Finite affine machines on consecutive odd gaps

Each state carries a positive slope and a signed offset with a common
denominator. For denominators supported on 2 and 3, the output is
automatically integral after deleting a prefix. A finite state decoder
of output residues suffices to activate the simultaneous primary.
-/

namespace CollatzConjecture.HLRestartMachine

open HLScopeFilter HLPriority HLPrimePacket HLGridBound
open HLRestartDyadic HLRestartDecode

variable {x e f w : Seq} {b r s k : ℕ}

theorem twos (p : ∀ i, 0<f i) (step : ∀ i, 2^f i*w (i+1)=3*w i+b)
    (d : 2^r ∣ b) (i : ℕ) : 2^r ∣ w i := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    have d' := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ r)) d
    have t : 2^(r+1) ∣ 2^f i*w (i+1) := by
      rw [pow_succ']
      exact Nat.mul_dvd_mul (dvd_pow_self 2 (p i).ne') (ih d' _)
    rw [step] at t
    have h := Nat.dvd_sub t d
    rw [Nat.add_sub_cancel] at h
    exact ((show (2:ℕ).Coprime 3 by decide).pow_left _).dvd_of_dvd_mul_left h

theorem threes (step : ∀ i, 2^f i*w (i+1)=3*w i+b)
    (d : 3^s ∣ b) (i : ℕ) : 3^s ∣ w (s+i) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have d' := dvd_trans (Nat.pow_dvd_pow 3 (Nat.le_succ s)) d
    have t : 3^(s+1) ∣ 2^f (s+i)*w (s+i+1) := by
      rw [step]
      apply dvd_add _ d
      rw [pow_succ']
      exact Nat.mul_dvd_mul dvd_rfl (ih d')
    rw [show s.succ+i=s+i+1 by omega]
    exact ((show (3:ℕ).Coprime 2 by decide).pow_left _ |>.pow_right _).dvd_of_dvd_mul_left t

theorem normalize (p : ∀ i, 0<f i) (step : ∀ i, 2^f i*w (i+1)=3*w i+b)
    (h : b = 2^r*3^s) :
    ∃ y, Marks y (drop f s) ∧ ∀ i, b*y i=w (s+i) := by
  have integral (i : ℕ) : b ∣ w (s+i) := by
    have a := twos p step (r:=r) (by rw [h]; exact dvd_mul_right _ _) (s+i)
    have c := threes step (s:=s) (by rw [h]; exact dvd_mul_left _ _) i
    rw [h]
    exact ((show (2:ℕ).Coprime 3 by decide).pow_left _ |>.pow_right _).mul_dvd_of_dvd_of_dvd a c
  let y (i : ℕ) := w (s+i)/b
  have eq (i : ℕ) : b*y i=w (s+i) := Nat.mul_div_cancel' (integral i)
  refine ⟨y,⟨fun _ => p _,?_⟩,eq⟩
  intro i
  apply Nat.eq_of_mul_eq_mul_left (show 0<b by rw [h]; positivity)
  rw [mul_left_comm,eq,← Nat.add_assoc,mul_add,mul_left_comm b 3,eq,mul_one]
  exact step _

structure Row (Q : Type) where
  input : ℕ
  output : ℕ
  next : Q
  deriving DecidableEq

structure Machine (Q : Type) where
  denom : ℕ
  slope : Q → ℕ
  shift : Q → ℤ
  rows : Q → List (Row Q)

variable {Q : Type} {D : Machine Q} {q : ℕ → Q}

/-- Each edge transports its signed chart, and residues decode the
next edge from the current state. -/
def Valid (D : Machine Q) (k : ℕ) : Prop :=
  ∀ t : Q, 0<D.slope t ∧ ∀ v ∈ D.rows t,
    0<v.input ∧ 0<v.output ∧
    2^v.output*D.slope v.next = D.slope t*2^v.input ∧
    (2:ℤ)^v.output*D.shift v.next+D.slope t=3*D.shift t+D.denom ∧
    ∀ u ∈ D.rows t, u.output % 2^(k+1)=v.output % 2^(k+1) → u=v

def Run (D : Machine Q) (q : ℕ → Q) (e f : Seq) : Prop :=
  ∀ i, (⟨e i,f i,q (i+1)⟩ : Row Q) ∈ D.rows (q i)

theorem Valid.decode (h : Valid D k) (a : Run D q e f) :
    Decode q e (fun i => f i % 2^(k+1)) := by
  intro i j n left _ obs
  have step (d : ℕ) (m : d<n) (v : q (i+d)=q (j+d)) :
      e (i+d)=e (j+d) ∧ q (i+d+1)=q (j+d+1) := by
    have p := a (i+d)
    rw [v] at p
    have t := ((h _).2 _ (a (j+d))).2.2.2.2 _ p (obs d m)
    exact ⟨congrArg Row.input t,congrArg Row.next t⟩
  have s (d : ℕ) (m : d ≤ n) : q (i+d)=q (j+d) := by
    induction d with
    | zero => exact left
    | succ d ih => exact (step d m (ih (by omega))).2
  exact fun d m => (step d m (s d m.le)).1

def raw (D : Machine Q) (q : ℕ → Q) (x : Seq) (i : ℕ) : ℤ :=
  (D.slope (q i):ℤ)*x i + D.shift (q i)

theorem Valid.identity (h : Valid D k) (a : Run D q e f) (hx : Marks x e) (i : ℕ) :
    (2:ℤ)^f i * raw D q x (i+1) = 3*raw D q x i + D.denom := by
  obtain ⟨_,_,r,c,_⟩ := (h _).2 _ (a i)
  have p : (2:ℤ)^f i*D.slope (q (i+1)) = (D.slope (q i):ℤ)*2^e i := by
    exact_mod_cast r
  have v : (2:ℤ)^e i*x (i+1) = 3*(x i:ℤ)+1 := by exact_mod_cast hx.step i
  dsimp only at c
  unfold raw
  linear_combination (x (i+1):ℤ)*p + (D.slope (q i):ℤ)*v + c

theorem Valid.eventual [Finite Q] (h : Valid D k) (q : ℕ → Q) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) : ∃ n, ∀ i, 0 ≤ raw D q x (n+i) := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  let B := Finset.univ.sup (fun t => (D.shift t).natAbs)
  have esc : ∀ n, ∃ k, n < shortcutStep^[k] (x 0) := by
    by_contra! bad
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp u)
      ((hasBoundedOrbit_iff_shortcutBound _).mpr bad)
  obtain ⟨j,_,v⟩ := exists_last_visit_of_unbounded (le_max_left (x 0) B) esc
  refine ⟨j+1,?_⟩
  intro i
  have large := v (date e (j+1+i))
    (lt_of_lt_of_le (by omega : j<j+1+i) (hx.inc.id_le _))
  rw [hx.hit] at large
  have c : (D.shift (q (j+1+i))).natAbs ≤ B :=
    Finset.le_sup (f:=fun t => (D.shift t).natAbs) (Finset.mem_univ _)
  have d := Nat.le_mul_of_pos_left (x (j+1+i)) (h (q (j+1+i))).1
  unfold raw
  omega

theorem Valid.visitor [Finite Q] (h : Valid D k) (a : Run D q e f)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (b : D.denom=2^r*3^s) :
    ∃ n y, Marks y (drop f n) := by
  obtain ⟨n,pos⟩ := h.eventual q hx u
  let w (i : ℕ) := (raw D q x (n+i)).toNat
  have step (i : ℕ) : 2^drop f n i*w (i+1) = 3*w i+D.denom := by
    apply Int.ofNat_inj.mp
    dsimp only [drop,w]
    push_cast
    rw [Int.toNat_of_nonneg (pos _),Int.toNat_of_nonneg (pos _)]
    exact h.identity a hx (n+i)
  have p (i : ℕ) : 0 < drop f n i := ((h _).2 _ (a (n+i))).2.1
  obtain ⟨y,hy,_⟩ := normalize p step b
  exact ⟨n+s,y,by rwa [drop_add] at hy⟩

theorem Valid.entry [Finite Q] (h : Valid D k) (a : Run D q e f)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (b : D.denom=2^r*3^s) :
    Available (Good k) := by
  obtain ⟨n,y,hy⟩ := h.visitor a hx u b
  have free := HLRestartDecode.free (h:=e) (fun _ _ => HLScopeLift.distinct hx u) (h.decode a)
  have t : Good k (drop f n) := free.tail n
  exact ⟨y,drop f n,hy,unbounded hy t,t⟩

theorem Valid.impossible [Finite Q] {L : List Test} {m g : Seq}
    (h : Valid D k) (a : Run D q e f) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (b : D.denom=2^r*3^s) (z : Preferred chain L m g)
    (t : chain ∈ L) (w : keep (tests L) g e) (bad : ¬ Good k e) : False :=
  bad (retained z t w (h.entry a hx u b))

#print axioms twos
#print axioms threes
#print axioms normalize
#print axioms Valid.decode
#print axioms Valid.identity
#print axioms Valid.eventual
#print axioms Valid.visitor
#print axioms Valid.entry
#print axioms Valid.impossible

/-- Read a finite source word, with arbitrary output choices. -/
inductive Reads (D : Machine Q) : Q → List ℕ → Q → Prop where
  | nil (t : Q) : Reads D t [] t
  | cons {t v u : Q} {a b : ℕ} {l : List ℕ}
      (edge : (⟨a,b,v⟩ : Row Q) ∈ D.rows t) (tail : Reads D v l u) :
      Reads D t (a :: l) u

theorem Reads.append {t v u : Q} {l r : List ℕ}
    (a : Reads D t l v) (b : Reads D v r u) : Reads D t (l++r) u := by
  induction a with
  | nil => exact b
  | cons edge _ ih => exact .cons edge (ih b)

theorem Reads.loop {t : Q} {a b : ℕ}
    (edge : (⟨a,b,t⟩ : Row Q) ∈ D.rows t) (n : ℕ) :
    Reads D t (List.replicate n a) t := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons edge ih

def WordAt (e : Seq) (i : ℕ) (v : List ℕ) : Prop :=
  ∀ j (lt : j < v.length), e (i+j) = v[j]

/-- The explicit cuts may have arbitrary positive spacings. -/
def Concatenation (P : List ℕ → Prop) (e : Seq) : Prop :=
  ∃ c : Seq, c 0 = 0 ∧ ∀ i, ∃ v, P v ∧ 0<v.length ∧
    WordAt e (c i) v ∧ c (i+1) = c i + v.length

theorem run_of_live (U : ℕ → Q → Prop) {t : Q} (start : U 0 t)
    (next : ∀ i v, U i v → ∃ d w,
      (⟨e i,d,w⟩ : Row Q) ∈ D.rows v ∧ U (i+1) w) :
    ∃ q f, Run D q e f := by
  classical
  let T (i : ℕ) := {v : Q // U i v}
  have a (i : ℕ) (v : T i) : ∃ d, ∃ w : T (i+1),
      (⟨e i,d,w.val⟩ : Row Q) ∈ D.rows v.val := by
    obtain ⟨d,w,h,p⟩ := next i v.val v.property
    exact ⟨d,⟨w,p⟩,h⟩
  choose output step edge using a
  let state (i : ℕ) : T i := Nat.rec (motive := T) ⟨t,start⟩ step i
  exact ⟨fun i => (state i).val,fun i => output i (state i),
    fun i => edge i (state i)⟩

theorem Concatenation.run {P : List ℕ → Prop} (h : Concatenation P e)
    {t : Q} (read : ∀ v, P v → Reads D t v t) : ∃ q f, Run D q e f := by
  obtain ⟨c,z,block⟩ := h
  let U (i : ℕ) (s : Q) := ∃ v j,
    Reads D s v t ∧ WordAt e i v ∧ c j = i+v.length
  have start : U 0 t := ⟨[],0,.nil _,by simp [WordAt],z⟩
  apply run_of_live U start
  intro i s a
  obtain ⟨b,l,j,p,w,g⟩ : ∃ b l j, Reads D s (b::l) t ∧
      WordAt e i (b::l) ∧ c j = i+(b::l).length := by
    obtain ⟨v,j,p,w,g⟩ := a
    cases v with
    | cons b l => exact ⟨b,l,j,p,w,g⟩
    | nil =>
      cases p
      simp only [List.length_nil,Nat.add_zero] at g
      obtain ⟨v,m,u,r,h⟩ := block j
      rw [g] at r h
      cases v with
      | nil => simp at u
      | cons b l => exact ⟨b,l,j+1,read _ m,r,h⟩
  cases p with
  | cons edge tail =>
    have v := w 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at v
    rw [← v] at edge
    refine ⟨_,_,edge,l,j,tail,?_,?_⟩
    · intro n hn
      have q := w (n+1) (by simpa using hn)
      simpa only [List.getElem_cons_succ, show i+(n+1)=i+1+n by omega] using q
    rw [g,List.length_cons]
    omega

#print axioms Reads.append
#print axioms Reads.loop
#print axioms run_of_live
#print axioms Concatenation.run

end CollatzConjecture.HLRestartMachine
