import Collatz.Community.Ledger.KeptPairTile
namespace CollatzConjecture.KeptPairLanguage
open Function KeptPairTile
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

def bits : List Tile → ℕ
  | [] => 0
  | t::ts => t.j+bits ts

def Fits : List Tile → ℕ → Prop
  | [], _ => True
  | t::ts, x => ∃ u, x=t.r+2^t.j*u ∧ Fits ts (t.b+t.s*u)

theorem digit (a s j t : ℕ) (hs : Odd s) (ht : t < 2^j) :
    ∃ r, r < 2^j ∧ ∃ u, a+s*r=t+2^j*u := by
  by_cases hj : j=0
  · subst j
    simp only [pow_zero] at ht ⊢
    exact ⟨0,by decide,a,by omega⟩
  let M:=2^j
  have gt : 1 < M := Nat.one_lt_pow hj (by decide)
  have cp : Nat.Coprime s M := ((Nat.coprime_two_left.mpr hs).pow_left _).symm
  obtain ⟨z,_,hz⟩:=Nat.exists_mul_mod_eq_one_of_coprime cp gt
  have hz' : s*z ≡ 1 [MOD M] := by unfold Nat.ModEq;rw [hz,Nat.mod_eq_of_lt gt]
  let w:=M-a%M+t
  let r:=z*w%M
  have am : a%M<M := Nat.mod_lt _ (by omega)
  have aux : a+w=t+M*(a/M+1) := by
    have eq:=Nat.mod_add_div a M
    unfold w
    rw [mul_add,mul_one];omega
  have eq : a+s*r ≡ t [MOD M] := by
    have f : r ≡ z*w [MOD M] := Nat.mod_modEq .. 
    have g:=(f.mul_left s).trans (by rw [←Nat.mul_assoc];exact hz'.mul_right w : s*(z*w) ≡ 1*w [MOD M])
    rw [one_mul] at g
    apply (g.add_left a).trans
    rw [aux];exact Nat.modEq_of_dvd (by simp)
  have e : (a+s*r)%M=t := Eq.trans eq (Nat.mod_eq_of_lt ht)
  have u:=Nat.mod_add_div (a+s*r) M
  rw [e] at u
  exact ⟨r,Nat.mod_lt _ (by omega : 0<M),(a+s*r)/M,u.symm⟩

def Regular (ts : List Tile) := ∀ t∈ts, t.r<2^t.j ∧ Odd t.s

theorem lift (ts : List Tile) (reg : Regular ts) (a s : ℕ) (hs : Odd s) :
    ∃ r, r < 2^bits ts ∧ ∀ i : ℕ, Fits ts (a+s*(r+2^bits ts*i)) := by
  induction ts generalizing a s with
  | nil => exact ⟨0,by decide,fun _ => trivial⟩
  | cons t ts ih =>
    obtain ⟨rt,st⟩:=reg t List.mem_cons_self
    obtain ⟨p,hp,u,eq⟩:=digit a s t.j t.r hs rt
    obtain ⟨q,hq,ih⟩:=ih (fun _ h => reg _ (List.mem_cons_of_mem _ h)) (t.b+t.s*u)
      (t.s*s) (st.mul hs)
    refine ⟨p+2^t.j*q,?_,?_⟩
    · rw [bits,pow_add]
      calc
        _ < 2^t.j*(q+1) := by rw [mul_add,mul_one];omega
        _ ≤ _ := Nat.mul_le_mul_left _ hq
    intro i
    rw [bits,pow_add]
    refine ⟨u+s*(q+2^bits ts*i),?_,?_⟩
    · linear_combination eq
    rw [show t.b+t.s*(u+s*(q+2^bits ts*i))=t.b+t.s*u+t.s*s*(q+2^bits ts*i) by ring]
    exact ih i

def Word (e : Tile) (w : List Tile) (f : Tile) :=
  e∈entries ∧ (∀ t∈w, t∈loops) ∧ f∈exits

theorem regular {e w f} (h : Word e w f) : Regular (e::(w++[f])) := by
  have get {a b c : ℕ} {t : Tile} (v : valid a b c t=true) : t.r<2^t.j ∧ Odd t.s := by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
    exact ⟨v.1.1,Nat.odd_iff.mpr v.1.2.1⟩
  intro t ht
  simp at ht
  rcases ht with rfl|m|rfl
  · exact get (entries_ok h.1).1
  · exact get (loops_ok (h.2.1 t m)).1
  exact get (exits_ok h.2.2).1

theorem consecutive {w : List Tile} {f : Tile} (hw : ∀ t∈w, t∈loops) (hf : f∈exits)
    {x : ℕ} (fit : Fits (w++[f]) x) :
    ∃ y, Path x (x+1) (bits (w++[f])) y y := by
  induction w generalizing x with
  | nil =>
    obtain ⟨u,rfl,_⟩:=fit
    refine ⟨f.b+f.s*u,?_⟩
    simpa [bits] using run (exits_ok hf).1 u
  | cons t ts ih =>
    obtain ⟨u,rfl,nxt⟩:=fit
    obtain ⟨y,hy⟩:=ih (fun _ h => hw _ (List.mem_cons_of_mem _ h)) nxt
    have r:=run (loops_ok (hw t List.mem_cons_self)).1 u
    rw [one_mul] at r
    exact ⟨y,r.join hy⟩

theorem terminal {e w f} (h : Word e w f) {v : ℕ} (fit : Fits (e::(w++[f])) v) :
    v%4=0 ∧ 16≤bits (e::(w++[f])) ∧ ∃ y, Path v (3*v+2) (bits (e::(w++[f]))) y y := by
  obtain ⟨u,rfl,nxt⟩:=fit
  obtain ⟨y,hy⟩:=consecutive h.2.1 h.2.2 nxt
  obtain ⟨test,sm,md⟩:=entries_ok h.1
  refine ⟨?_,?_,y,(run test u).join hy⟩
  · have dvd : 4 ∣ 2^e.j := Nat.pow_dvd_pow 2 (show 2≤e.j by omega)
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_add (Nat.dvd_of_mod_eq_zero md) (dvd_mul_of_dvd_left dvd _))
  have sz (l : List Tile) : f.j≤bits (l++[f]) := by
    induction l with
    | nil => simp [bits]
    | cons t ts ih => simp only [List.cons_append,bits];omega
  have := sz w
  have := (exits_ok h.2.2).2.1
  rw [bits];omega

#print axioms terminal
#print axioms regular
#print axioms lift
end CollatzConjecture.KeptPairLanguage
