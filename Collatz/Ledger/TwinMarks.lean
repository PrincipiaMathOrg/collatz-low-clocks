import Collatz.Reduction

/-!
# Two marked shifts on the even clock

The block code is 10 and 1110. The ten-block delay cancels the residue
modulo five. We use the comparison at a later mark so that the extra
factor three at the start is harmless.
-/

namespace CollatzConjecture.TwinMarks

variable {m : ℕ} {Y u : ℕ → ℕ}

def count (u : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => count u i n + u (i+n)

theorem count_slide (u : ℕ → ℕ) (i n : ℕ) :
    count u (i+1) n + u i = count u i n + u (i+n) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count, count, show i+1+n=i+(n+1) by omega]
    omega

/-- Y i is one plus the even state before block i.
The mark u i is one on 1110 and zero on 10. -/
structure Track (m : ℕ) (Y u : ℕ → ℕ) : Prop where
  least : ∀ i, 2*m+1 ≤ Y i
  first : Y 0 = 2*m+1
  mark : u 0 = 1
  odd : ∀ i, Y i % 2 = 1
  bit : ∀ i, u i = 0 ∨ u i = 1
  step : ∀ i, 2^(2+2*u i)*Y (i+1) = 3^(1+2*u i)*(Y i+1)
  marks : ∀ i, count u i 10 = 3 ∨ count u i 10 = 4
  here : ∀ i, u i = 1 → count u i 10 = 4
  there : ∀ i, u (i+10) = 1 → count u i 10 = 3

variable (t : Track m Y u)
include t

theorem Track.edge (i : ℕ) :
    (u i = 0 ∧ 4 * Y (i+1) = 3*(Y i+1)) ∨
    (u i = 1 ∧ 16 * Y (i+1) = 27*(Y i+1)) := by
  have h := t.step i
  rcases t.bit i with a|a
  · exact .inl ⟨a, by simpa [a] using h⟩
  · exact .inr ⟨a, by simpa [a] using h⟩

/-- A small check on the first six blocks, independent of leastness. -/
private def legal : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,x =>
    if x%32=15 then legal n (27*(x+1)/16)
    else if x%8=3 then legal n (3*(x+1)/4)
    else false

omit t in
private theorem short : ∀ n : Fin 32, legal 6 (32*n.val+15) = false := by
  decide

private theorem Track.prefix_ok (i n : ℕ) : legal n (Y i) = true := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have a := t.odd (i+1)
    rw [legal]
    rcases t.edge i with ⟨_,b⟩|⟨_,b⟩
    · have c : Y i%8=3 := by omega
      have d : Y i%32≠15 := by omega
      rw [ite_eq_right d,ite_eq_left c,show 3*(Y i+1)/4=Y (i+1) by omega]
      exact ih (i+1)
    · have e : 27 ∣ 16*Y (i+1) := ⟨_,b⟩
      obtain ⟨z,hz⟩ := (show Nat.Coprime 27 16 by decide).dvd_of_dvd_mul_left e
      have g : Y i%32=15 := by
        have : Y i+1=16*z := by omega
        have : z=2*(z/2)+1 := by omega
        omega
      rw [ite_eq_left g,show 27*(Y i+1)/16=Y (i+1) by omega]
      exact ih (i+1)

theorem Track.base : 512 ≤ m := by
  have a := t.odd 1
  have b : 16*Y 1=27*(Y 0+1) := by simpa [t.mark] using t.step 0
  have e : 27 ∣ 16*Y 1 := ⟨Y 0+1,b⟩
  obtain ⟨z,hz⟩ := (show Nat.Coprime 27 16 by decide).dvd_of_dvd_mul_left e
  have c := t.first
  have f : Y 0+1=16*z := by omega
  have g : z=2*(z/2)+1 := by omega
  have l : Y 0=32*(z/2)+15 := by omega
  by_contra! lt
  have h := t.prefix_ok 0 6
  rw [l] at h
  have z₀ : legal 6 (32*(z/2)+15) = false := short ⟨z/2,by omega⟩
  simp [z₀] at h

theorem Track.input (i : ℕ) : Y i % 4 = 3 ∧ (u i = 0 → Y i % 8 = 3) := by
  have := t.odd (i+1)
  rcases t.edge i with h|h <;> omega

theorem Track.trit (i : ℕ) (hi : 0 < i) : Y i % 3 = 0 := by
  obtain _|j := i
  · omega
  · rcases t.edge j with h|h <;> omega

theorem Track.five (i : ℕ) : (Y (i+1)+3) % 5 = (2*Y i) % 5 := by
  rcases t.edge i with h|h <;> omega

theorem Track.move_five (i : ℕ) : Y (i+1) % 5 = (2*(Y i % 5)+2)%5 := by
  have h := t.five i
  rw [Nat.add_mod,Nat.mul_mod] at h
  have a : Y i % 5 < 5 := Nat.mod_lt _ (by decide)
  have b : Y (i+1) % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases Y i % 5 <;> interval_cases Y (i+1) % 5 <;> norm_num at h <;> norm_num

theorem Track.ten (i : ℕ) : (Y i+Y (i+10)) % 5 = 1 := by
  rw [Nat.add_mod, t.move_five (i+9), t.move_five (i+8), t.move_five (i+7), t.move_five (i+6), t.move_five (i+5), t.move_five (i+4), t.move_five (i+3), t.move_five (i+2), t.move_five (i+1), t.move_five i]
  have a : Y i % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases Y i % 5 <;> norm_num

theorem Track.options (i : ℕ) :
    (u i=0 ∧ u (i+10)=0 ∧ (count u i 10=3 ∨ count u i 10=4)) ∨
    (u i=1 ∧ u (i+10)=0 ∧ count u i 10=4) ∨
    (u i=0 ∧ u (i+10)=1 ∧ count u i 10=3) := by
  have := t.here i
  have := t.there i
  have := t.bit i
  have := t.bit (i+10)
  have := t.marks i
  omega

def q (u : ℕ → ℕ) (i : ℕ) := if count u i 10 = 3 then 9 else 4
def w (u : ℕ → ℕ) (i : ℕ) := u i + u (i+10)
def J (Y u : ℕ → ℕ) (i : ℕ) := 49 * Y i + q u i * Y (i+10) - (27 + 3 * q u i)
def V (Y u : ℕ → ℕ) (i : ℕ) := J Y u i / (40 + 20*w u i)

/-- At most one of the two opposing rays fires. -/
theorem Track.bitw (i : ℕ) : w u i = 0 ∨ w u i = 1 := by
  unfold w
  have := t.options i
  omega

theorem Track.factor5 (i : ℕ) : 5 ∣ J Y u i := by
  have h := t.ten i
  have := t.least i
  have := t.base
  unfold J q
  split
  · exact ⟨8*Y i+9*((Y i+Y (i+10))/5)-9, by omega⟩
  · exact ⟨9*Y i+4*((Y i+Y (i+10))/5)-7, by omega⟩

theorem Track.factor3 (i : ℕ) (hi : 0 < i) : 3 ∣ J Y u i := by
  have a := t.trit i hi
  have b := t.trit (i+10) (by omega)
  have := t.least i
  have := t.base
  refine ⟨49*(Y i/3)+q u i*(Y (i+10)/3)-(9+q u i), ?_⟩
  unfold J q
  split <;> omega

theorem Track.factor4 (i : ℕ) : 4 ∣ J Y u i := by
  have a := (t.input i).1
  have b := (t.input (i+10)).1
  refine ⟨49*(Y i/4)+q u i*(Y (i+10)/4)+30, ?_⟩
  unfold J q
  split <;> omega

theorem Track.factor8 (i : ℕ) (h : w u i = 0) : 8 ∣ J Y u i := by
  unfold w at h
  have a := (t.input i).2 (by omega)
  have b := (t.input (i+10)).2 (by omega)
  refine ⟨49*(Y i/8)+q u i*(Y (i+10)/8)+15, ?_⟩
  unfold J q
  split <;> omega

theorem Track.valid (i : ℕ) (hi : 0 < i) :
    (40+20*w u i)*V Y u i = J Y u i ∧ 2*Y i ≤ 3*V Y u i := by
  have d : 40+20*w u i ∣ J Y u i := by
    rcases t.bitw i with h|h
    · rw [h]
      exact (show Nat.Coprime 5 8 by decide).mul_dvd_of_dvd_of_dvd
        (t.factor5 i) (t.factor8 i h)
    · rw [h]
      exact (show Nat.Coprime 5 12 by decide).mul_dvd_of_dvd_of_dvd
        (t.factor5 i) ((show Nat.Coprime 3 4 by decide).mul_dvd_of_dvd_of_dvd
          (t.factor3 i hi) (t.factor4 i))
  have he : (40+20*w u i)*V Y u i = J Y u i := Nat.mul_div_cancel' d
  refine ⟨he,?_⟩
  have := t.least i
  have := t.least (i+10)
  have := t.base
  unfold J q at he
  rcases t.bitw i with h|h <;> rw [h] at he <;> split at he <;> omega

theorem Track.push (i : ℕ) :
    2^(2+2*u i) * J Y u (i+1) = 3^(1+2*u i)*(J Y u i+40+20*w u i) := by
  have a := t.edge i
  have b := t.edge (i+10)
  rw [show i+10+1=i+1+10 by omega] at b
  have l := t.least i
  have l' := t.least (i+1)
  have e := t.base
  have r := count_slide u i 10
  have h : (u i = 0 ∧ u (i+10) = 0 ∧ count u i 10 = 3 ∧ count u (i+1) 10 = 3) ∨
           (u i = 0 ∧ u (i+10) = 0 ∧ count u i 10 = 4 ∧ count u (i+1) 10 = 4) ∨
           (u i = 1 ∧ u (i+10) = 0 ∧ count u i 10 = 4 ∧ count u (i+1) 10 = 3) ∨
           (u i = 0 ∧ u (i+10) = 1 ∧ count u i 10 = 3 ∧ count u (i+1) 10 = 4) := by
    have := t.options i
    omega
  unfold J q w
  rcases h with ⟨f,g,j,k⟩|⟨f,g,j,k⟩|⟨f,g,j,k⟩|⟨f,g,j,k⟩ <;>
    norm_num [f,g,j,k] <;> omega

def gap (u : ℕ → ℕ) (i : ℕ) := 1+2*u i+w u i-w u (i+1)

theorem Track.gap_bound (i : ℕ) : gap u i ≤ 4 := by
  unfold gap
  have := t.bit i
  have := t.bitw i
  omega

theorem Track.next (i : ℕ) (hi : 0 < i) :
    2^(gap u i+1) * V Y u (i+1) = 3^(gap u i)*(V Y u i+1) := by
  have a := (t.valid i hi).1
  have b := (t.valid (i+1) (by omega)).1
  have c := t.push i
  unfold gap
  rcases t.bit i with e|e <;> rcases t.bitw i with f|f <;>
    rcases t.bitw (i+1) with g|g <;>
    norm_num [e,f,g] at a b c ⊢ <;> omega

theorem Track.large (i : ℕ) (hi : 0 < i) : 4 < V Y u i := by
  have := (t.valid i hi).2
  have := t.least i
  have := t.base
  omega

theorem Track.odd_out (i : ℕ) (hi : 0 < i) : V Y u i % 2 = 1 := by
  have h := t.next i hi
  have hx := t.gap_bound i
  interval_cases gap u i <;> norm_num at h <;> omega

/-- The smaller point need not be available at the first mark.
One may wait on the original orbit to obtain the trit. -/
theorem Track.seek (i n : ℕ) (h : 0 < count u i n) :
    ∃ j, i ≤ j ∧ u j = 1 ∧ Y j ≤ Y i := by
  induction n generalizing i with
  | zero => simp [count] at h
  | succ n ih =>
    rcases t.edge i with a|a
    · have b := count_slide u i n
      rw [count] at h
      obtain ⟨j,hj,h₁,h₂⟩ := ih (i+1) (by omega)
      have := t.least i
      have := t.base
      exact ⟨j,by omega,h₁,by omega⟩
    · exact ⟨i,le_rfl,a.1,le_rfl⟩

theorem Track.grow_one (i : ℕ) :
    2050 * 4^(u i) * Y (i+1) ≤ 1539 * 9^(u i) * Y i := by
  have := t.least i
  have := t.base
  rcases t.edge i with ⟨e,h⟩|⟨e,h⟩ <;> rw [e] <;> norm_num <;> omega

theorem Track.grow (i n : ℕ) :
    2050^n * 4^(count u i n) * Y (i+n) ≤ 1539^n * 9^(count u i n) * Y i := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,pow_succ,pow_add,pow_succ,pow_add,show i+(n+1)=i+n+1 by omega]
    calc
      _ = (2050^n * 4^(count u i n)) * (2050 * 4^(u (i+n)) * Y (i+n+1)) := by ring
      _ ≤ (2050^n * 4^(count u i n)) * (1539 * 9^(u (i+n)) * Y (i+n)) :=
        Nat.mul_le_mul_left _ (t.grow_one (i+n))
      _ = (1539 * 9^(u (i+n))) * (2050^n * 4^(count u i n) * Y (i+n)) := by ring
      _ ≤ (1539 * 9^(u (i+n))) * (1539^n * 9^(count u i n) * Y i) :=
        Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem Track.price :
    ∃ d, 11 ≤ d ∧ u d = 1 ∧ V Y u d < 2*m+1 := by
  have h₀ := t.here 0 t.mark
  have a : u (0+10)=0 := by have := t.options 0; omega
  have b : count u 0 11 = 4 := by rw [count,h₀,a]
  have h := t.grow 0 11
  rw [b,Nat.zero_add,t.first] at h
  obtain ⟨d,h₁,h₂,h₃⟩ := t.seek 11 10 (by have := t.marks 11; omega)
  have g := t.grow d 10
  have z := t.here d h₂
  rw [z] at g
  have he := (t.valid d (by omega)).1
  have l : u (d+10)=0 := by have := t.options d; omega
  unfold J q w at he
  norm_num [h₂,l,z] at he
  have k := t.least d
  have p := t.base
  norm_num at h g
  refine ⟨d,h₁,h₂,?_⟩
  have he' : 60 * V Y u d ≤ 49 * Y d + 4 * Y (d+10) := by omega
  linarith only [h,g,h₃,he',p]

omit t in
private theorem run {a b g : ℕ} (h : 2^g*(b+1) = 3^g*(a+1)) :
    collatzStep^[2*g] a = b := by
  induction g generalizing a with
  | zero => simpa using h.symm
  | succ g ih =>
    have he : ¬Even a := by
      have m : 3^(g+1)%2=1 := by
        rw [Nat.pow_mod]
        norm_num
      have r := congrArg (· % 2) h
      rw [pow_succ',Nat.mul_assoc,Nat.mul_mod (3^(g+1)),m] at r
      rw [Nat.even_iff]
      omega
    have hd : (3*a+1)%2=0 := by rw [Nat.even_iff] at he; omega
    have clk : collatzStep^[2] a = (3*a+1)/2 := by
      change collatzStep (collatzStep a) = _
      have h₀ : collatzStep a = 3*a+1 := by rw [collatzStep,ite_eq_right he]
      rw [h₀,collatzStep,ite_eq_left (Nat.even_iff.mpr hd)]
    rw [Nat.mul_succ,Function.iterate_add_apply,clk]
    apply ih
    rw [pow_succ',pow_succ, Nat.mul_assoc, Nat.mul_assoc] at h
    rw [show 3*(a+1)=2*((3*a+1)/2+1) by omega,
      ← Nat.mul_assoc (3^g), Nat.mul_comm (3^g) 2, Nat.mul_assoc] at h
    omega

omit t in
theorem follow {A B g : ℕ} (a : A%2=1) (b : 0 < B)
    (h : 2^(g+1)*B=3^g*(A+1)) :
    collatzStep^[2*g+1] (A-1) = B-1 := by
  rw [Function.iterate_succ_apply,collatzStep,ite_eq_left (Nat.even_iff.mpr (by omega))]
  apply run
  rw [Nat.sub_add_cancel b]
  rw [pow_succ',Nat.mul_assoc,show A+1=2*((A-1)/2+1) by omega,
    ← Nat.mul_assoc (3^g),Nat.mul_comm (3^g) 2,Nat.mul_assoc] at h
  omega

/-- A sequence of states one larger than actual Collatz inputs, with
positive elapsed times along the ordinary map. -/
def Walk (A : ℕ → ℕ) (lo : ℕ) : Prop :=
  ∀ i, lo ≤ i → ∃ p : ℕ, 0 < p ∧ collatzStep^[p] (A i-1) = A (i+1)-1

omit t in
theorem Walk.jump {A : ℕ → ℕ} {lo i : ℕ} (a : Walk A lo) (hi : lo ≤ i) (j : ℕ) :
    ∃ p, j ≤ p ∧ collatzStep^[p] (A i-1) = A (i+j)-1 := by
  induction j with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ j ih =>
    obtain ⟨p,hp,r⟩ := ih
    obtain ⟨q,hq,s⟩ := a (i+j) (by omega)
    exact ⟨q+p,by omega,by rw [Function.iterate_add_apply,r,s,show i+(j+1)=i+j+1 by omega]⟩

theorem Track.walk_in : Walk Y 0 := by
  intro i _
  refine ⟨2*(1+2*u i)+1,by omega,?_⟩
  apply follow (t.odd i) (by have := t.least (i+1); omega)
  rw [show 1+2*u i+1=2+2*u i by omega]
  exact t.step i

theorem Track.walk : Walk (V Y u) 1 := by
  intro i hi
  refine ⟨2*gap u i+1,by omega,?_⟩
  apply follow (t.odd_out i hi) (by have := t.large (i+1) (by omega); omega)
  exact t.next i hi

theorem Track.paid :
    ∃ d b, 11 ≤ d ∧ 4 < b ∧ b < m ∧ 2*b = V Y u d-1 ∧ collatzStep (V Y u d-1)=b := by
  obtain ⟨d,a,_,z⟩ := t.price
  have := t.odd_out d (by omega)
  have := (t.valid d (by omega)).2
  have := t.base
  have := t.least d
  refine ⟨d,(V Y u d-1)/2,a,by omega,by omega,by omega,?_⟩
  rw [collatzStep,ite_eq_left (Nat.even_iff.mpr (by omega))]

/-- If m is the least positive start missing one, the marked pattern
cannot occur on this orbit. No assumption on m modulo three. -/
theorem Track.excludes (small : ∀ b, 0 < b → b < m → ∃ n, collatzStep^[n] b = 1) :
    False := by
  obtain ⟨d,b,hd,hb,bm,_,c⟩ := t.paid
  obtain ⟨j,r⟩ := small b (by omega) bm
  obtain ⟨k,hk,z⟩ := t.walk.jump (i:=d) (by omega) (j+1)
  rw [show k=(k-(j+1))+(j+1) by omega, Function.iterate_add_apply,
    Function.iterate_succ_apply,c,r] at z
  have := iterate_one_mem (k-(j+1))
  have := (t.valid (d+(j+1)) (by omega)).2
  have := t.base
  have := t.least (d+(j+1))
  omega

def Bounded (b : ℕ) := ∃ B, ∀ n, collatzStep^[n] b ≤ B

omit t in
private theorem bounded_return {a n p : ℕ} (hp : 0 < p)
    (h : collatzStep^[p] (collatzStep^[n] a) = collatzStep^[n] a) : Bounded a := by
  refine ⟨(Finset.range (n+p)).sup (fun j => collatzStep^[j] a),?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases b : j < n+p
    · exact Finset.le_sup (f:=fun j => collatzStep^[j] a) (Finset.mem_range.mpr b)
    have eq : collatzStep^[j] a = collatzStep^[j-p] a := by
      calc
        _ = collatzStep^[j-(p+n)] (collatzStep^[p] (collatzStep^[n] a)) := by
          rw [← Function.iterate_add_apply,← Function.iterate_add_apply,
            Nat.add_assoc,Nat.sub_add_cancel (by omega : p+n ≤ j)]
        _ = collatzStep^[j-p] a := by
          rw [h,← Function.iterate_add_apply,show j-(p+n)+n=j-p by omega]
    rw [eq]
    exact ih _ (by omega)

omit t in
private theorem bounded_trace {A : ℕ → ℕ} (a : Walk A 0) {d B : ℕ}
    (h : ∀ j, A (d+j) ≤ B) : Bounded (A 0 - 1) := by
  let f : ℕ → Fin (B+1) := fun j => ⟨A (d+j),Nat.lt_succ_of_le (h j)⟩
  obtain ⟨b,c,hbc,r⟩ := Finite.exists_ne_map_eq_of_infinite f
  have eq : A (d+b) = A (d+c) := congrArg Fin.val r
  obtain ⟨i,j,lt,he⟩ : ∃ i j, i < j ∧ A i=A j := by
    rcases lt_or_gt_of_ne hbc with e|e
    · exact ⟨d+b,d+c,by omega,eq⟩
    · exact ⟨d+c,d+b,by omega,eq.symm⟩
  obtain ⟨n,_,q⟩ := a.jump (i:=0) le_rfl i
  obtain ⟨p,hp,s⟩ := a.jump (i:=i) (Nat.zero_le _) (j-i)
  rw [Nat.zero_add] at q
  rw [Nat.add_sub_of_le lt.le,← he] at s
  exact bounded_return (n:=n) (p:=p) (by omega) (by rw [q]; exact s)

/-- If all smaller positive starts have bounded ordinary orbits,
the marked input also has a bounded ordinary orbit. -/
theorem Track.bounded (small : ∀ b, 0 < b → b < m → Bounded b) : Bounded m := by
  obtain ⟨d,b,hd,hb,bm,hz,c⟩ := t.paid
  obtain ⟨B,p⟩ := small b (by omega) bm
  have tr : ∀ j, Y (d+j) ≤ 3*(B+V Y u d+1) := by
    intro j
    obtain ⟨n,hn,eq⟩ := t.walk.jump (i:=d) (by omega) j
    have := (t.valid (d+j) (by omega)).2
    cases n with
    | zero => simp only [Function.iterate_zero_apply] at eq; omega
    | succ n =>
      rw [Function.iterate_succ_apply,c] at eq
      have := p n
      omega
  obtain ⟨D,q⟩ := bounded_trace t.walk_in tr
  refine ⟨D,fun n => ?_⟩
  have r := q (n+1)
  rw [Function.iterate_succ_apply,t.first, Nat.add_sub_cancel,
      collatzStep,ite_eq_left (Nat.even_iff.mpr (by omega)),
      show 2*m/2=m by omega] at r
  exact r

/-- On a periodic track, the cheaper point is itself periodic. -/
theorem Track.cycle {p : ℕ} (hp : 0 < p) (cy : ∀ i, Y (i+p)=Y i) :
    ∃ b k, 4 < b ∧ b < m ∧ 0 < k ∧ collatzStep^[k] b=b := by
  have cu (i : ℕ) : u (i+p) = u i := by
    have a := t.edge i
    have b := t.edge (i+p)
    rw [show i+p+1=i+1+p by omega,cy,cy] at b
    omega
  have cc (i n : ℕ) : count u (i+p) n = count u i n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [count, count,ih,show i+p+n=i+n+p by omega,cu]
  obtain ⟨d,b,hd,hb,bm,_,c⟩ := t.paid
  have v : V Y u (d+p) = V Y u d := by
    unfold V J q w
    rw [show d+p+10=d+10+p by omega,cy,cy,cc,cu,cu]
  obtain ⟨k,hk,a⟩ := t.walk.jump (i:=d) (by omega) p
  rw [v] at a
  refine ⟨b,k,hb,bm,by omega,?_⟩
  rw [← c, ← Function.iterate_succ_apply, Function.iterate_succ_apply', a]

/-- The jth marker is at D j, with consecutive marker distances measured
in blocks. Any three successive distances total < 10, any four > 10. -/
structure Spaced (u D : ℕ → ℕ) : Prop where
  start : D 0 = 0
  inc : StrictMono D
  bit : ∀ i, u i = 0 ∨ u i = 1
  at_mark : ∀ i, u i = 1 ↔ ∃ j, D j=i
  three : ∀ j, D (j+3) < D j + 10
  four : ∀ j, D j + 10 < D (j+4)

omit t in
theorem count_join (u : ℕ → ℕ) (i n : ℕ) :
    count u 0 (i+n) = count u 0 i + count u i n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [← Nat.add_assoc, count, count, Nat.zero_add, ih, Nat.add_assoc]

omit t
variable {D : ℕ → ℕ} (s : Spaced u D)
include s

theorem Spaced.cut (i : ℕ) :
    i ≤ D (count u 0 i) ∧ ∀ j, j < count u 0 i → D j < i := by
  induction i with
  | zero => simp [count,s.start]
  | succ i ih =>
    rw [count,Nat.zero_add]
    rcases s.bit i with h|h
    · have ne : D (count u 0 i) ≠ i := fun e => by
        have := (s.at_mark i).mpr ⟨_,e⟩
        omega
      simp only [h,Nat.add_zero]
      exact ⟨by omega, fun j hj => Nat.lt_succ_of_lt (ih.2 j hj)⟩
    · obtain ⟨j,hj⟩ := (s.at_mark i).mp h
      have e : D (count u 0 i) = i := by
        have a : count u 0 i ≤ j := by
          by_contra! b
          have := ih.2 j b
          omega
        have := s.inc.monotone a
        omega
      rw [h]
      constructor
      · have := s.inc (show count u 0 i < count u 0 i + 1 by omega)
        omega
      · intro l hl
        have := s.inc.monotone (Nat.le_of_lt_succ hl)
        omega

theorem Spaced.index (i : ℕ) (h : u i=1) : D (count u 0 i)=i := by
  obtain ⟨j,e⟩ := (s.at_mark i).mp h
  have a : count u 0 i ≤ j := by
    by_contra! b
    have := (s.cut i).2 j b
    omega
  have := s.inc.monotone a
  have := (s.cut i).1
  omega

theorem Spaced.window (i : ℕ) :
    (count u i 10=3 ∨ count u i 10=4) ∧ (u i=1 → count u i 10=4) ∧
    (u (i+10)=1 → count u i 10=3) := by
  let j := count u 0 i
  have h : i ≤ D j := (s.cut i).1
  have a : D (j+2) < i+10 := by
    by_cases e : j=0
    · rw [e]
      have b := s.inc (show 0+2 < 0+3 by decide)
      have c := s.three 0
      have d := s.start
      omega
    have k := (s.cut i).2 (j-1) (show j-1 < j by omega)
    have b := s.three (j-1)
    rw [show j-1+3=j+2 by omega] at b
    omega
  have b := s.four j
  have c := s.cut (i+10)
  rw [count_join] at c
  change i+10 ≤ D (j + count u i 10) ∧ ∀ l, l < j + count u i 10 → D l < i+10 at c
  have r : 3 ≤ count u i 10 := by
    by_contra! bad
    have := s.inc.monotone (show j + count u i 10 ≤ j+2 by omega)
    omega
  have z : count u i 10 ≤ 4 := by
    by_contra! bad
    have := c.2 (j+4) (by omega)
    omega
  refine ⟨by omega,?_,?_⟩
  · intro m₀
    have e : D j = i := s.index i m₀
    have := s.three j
    have h₄ : count u i 10 ≠ 3 := by
      intro f
      rw [f] at c
      omega
    omega
  · intro m₀
    have e := s.index (i+10) m₀
    rw [count_join] at e
    change D (j + count u i 10) = i+10 at e
    have h₃ : count u i 10 ≠ 4 := by
      intro f
      rw [f] at e
      omega
    omega

theorem Spaced.track (least : ∀ i, 2*m+1 ≤ Y i) (first : Y 0 = 2*m+1)
    (odd : ∀ i, Y i % 2 = 1)
    (step : ∀ i, 2^(2+2*u i)*Y (i+1) = 3^(1+2*u i)*(Y i+1)) :
    Track m Y u :=
  ⟨least,first,(s.at_mark 0).mpr ⟨0,s.start⟩,odd,s.bit,step,fun i => (s.window i).1,
    fun i => (s.window i).2.1,fun i => (s.window i).2.2⟩

#print axioms Track.base
#print axioms Spaced.track
#print axioms Track.cycle
#print axioms Track.bounded
#print axioms Track.excludes
#print axioms Track.walk_in
#print axioms Track.walk
#print axioms Track.price
#print axioms Track.next
#print axioms Track.odd_out
#print axioms Track.valid

end CollatzConjecture.TwinMarks
