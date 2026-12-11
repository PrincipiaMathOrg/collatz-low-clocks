import Collatz.Community.Ledger.ShortTowerClockPopulation

/-!
# Addresses of finite sequences of ordinary tower relays

A six- or seven-step prefix followed by an odd run transforms a canonical
tower comparison into another adjacent one. The inputs on which a specified
list of relays ends in the closing phase form exactly one dyadic class.
Different lists have disjoint classes, including when their total clocks agree.
-/
namespace CollatzConjecture.RelayTowerWords

open ShortTowerClockPopulation (affine_residue count_residue members)

inductive Head | six | seven deriving DecidableEq, Repr

structure Hop where
  head : Head
  run : ℕ
  deriving DecidableEq, Repr

def Head.width : Head → ℕ | .six => 6 | .seven => 7
def Head.left : Head → ℕ | .six => 1 | .seven => 9
def Head.bias : Head → ℕ | .six => 7 | .seven => 43
def Head.rise : Head → ℕ | .six => 2 | .seven => 1
def Hop.clock (h : Hop) := h.run+h.head.width
def Hop.output (h : Hop) := 3^(h.run+h.head.rise)

def elapsed : List Hop → ℕ
  | [] => 0
  | h::hs => h.clock+elapsed hs

/-- A list ends when the new adjacent tower is in the phase which closes
in two steps. Every quotient is an actual positive natural number. -/
def Accept : List Hop → ℕ → Prop
  | [], c => c%4=3
  | h::hs, c => ∃ v : ℕ, 0<v ∧ h.head.left*c+h.head.bias=2^h.clock*v ∧
      Accept hs (h.output*v)

theorem head_residue {h : Hop} {hs : List Hop} {c : ℕ} (hit : Accept (h::hs) c) :
    c%8=match h.head with | .six => 1 | .seven => 5 := by
  obtain ⟨v,_,eqn,_⟩ := hit
  obtain ⟨hd,n⟩ := h
  cases hd <;> dsimp [Hop.clock,Head.width,Head.left,Head.bias] at eqn ⊢
  · rw [pow_add,show (2:ℕ)^6=64 by decide,show 2^n*64*v=64*(2^n*v) by ring] at eqn
    omega
  · rw [pow_add,show (2:ℕ)^7=128 by decide,show 2^n*128*v=128*(2^n*v) by ring] at eqn
    omega

theorem source_phase {h : Hop} {hs : List Hop} {c : ℕ} (hit : Accept (h::hs) c) : c%4=1 := by
  have e:=head_residue hit
  cases eq:h.head with
  | six => rw [eq] at e;change c%8=1 at e;omega
  | seven => rw [eq] at e;change c%8=5 at e;omega

theorem odd_source {hs : List Hop} {c : ℕ} (hit : Accept hs c) : c%2=1 := by
  cases hs with
  | nil => change c%4=3 at hit;omega
  | cons h t => have e:=source_phase hit;omega

private theorem exponents {i j x y : ℕ} (xo : x%2=1) (yo : y%2=1)
    (eqn : 2^i*x=2^j*y) : i=j := by
  have order {a b t u : ℕ} (h : a<b) (odd : t%2=1) (e : 2^a*t=2^b*u) : False := by
    let f:=b-a-1
    have d : b=a+(f+1) := by dsimp only [f];omega
    have scaled : 2^a*t=2^a*(2*(2^f*u)) := by
      calc 2^a*t=2^b*u := e
           _=2^a*(2*(2^f*u)) := by rw [d,pow_add,pow_succ];ring
    have force:=Nat.eq_of_mul_eq_mul_left (by positivity) scaled
    omega
  exact le_antisymm (Nat.le_of_not_gt (fun h => order h yo eqn.symm))
    (Nat.le_of_not_gt (fun h => order h xo eqn))

private theorem quotient_odd {hs : List Hop} {h : Hop} {v : ℕ} (hit : Accept hs (h.output*v)) :
    v%2=1 := by
  have e:=odd_source hit
  have p : h.output%2=1 := by simp [Hop.output,Nat.pow_mod]
  rw [Nat.mul_mod,p] at e
  simpa using e

/-- An accepted input has exactly one finite relay list. -/
theorem unique {xs ys : List Hop} {c : ℕ} (x : Accept xs c) (y : Accept ys c) : xs=ys := by
  induction xs generalizing c ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => have h:=source_phase y;change c%4=3 at x;omega
  | cons a as ih =>
    cases ys with
    | nil => have h:=source_phase x;change c%4=3 at y;omega
    | cons b bs =>
      have ra:=head_residue x
      have rb:=head_residue y
      have same : a.head=b.head := by
        cases e:a.head <;> cases f:b.head <;> simp_all
      obtain ⟨v,_,ev,ax⟩:=x
      obtain ⟨u,_,eu,byy⟩:=y
      have e : 2^a.clock*v=2^b.clock*u := by rw [←ev,←eu,same]
      have times:=exponents (quotient_odd ax) (quotient_odd byy) e
      have heads : a=b := by
        obtain ⟨h,n⟩:=a
        obtain ⟨k,m⟩:=b
        dsimp only at same
        subst k
        dsimp only [Hop.clock] at times
        have : n=m := by omega
        subst m;rfl
      subst b
      have vu:=Nat.eq_of_mul_eq_mul_left (by positivity) e
      subst u
      exact congrArg (a::·) (ih ax byy)

private theorem lift_class {a b d m t z : ℕ} (bp : 0<b) (dp : 0<d) (mp : 0 < m)
    (cp : m.Coprime z) (left : (d*m).Coprime a) :
    ∃ r<d*m, ∀ c, (∃ v : ℕ, 0<v ∧ a*c+b=d*v ∧ z*v ≡ t [MOD m]) ↔
      c ≡ r [MOD d*m] := by
  obtain ⟨s,_,pre⟩:=affine_residue (b:=0) (t:=t) mp cp
  have val (v : ℕ) : z*v ≡ t [MOD m] ↔ v ≡ s [MOD m] := by simpa only [Nat.zero_add] using pre v
  obtain ⟨r,rp,ind⟩:=affine_residue (b:=b) (t:=d*s) (Nat.mul_pos dp mp) left
  refine ⟨r,rp,fun c => ?_⟩
  rw [←ind]
  constructor
  · rintro ⟨v,_,ev,ph⟩
    rw [Nat.add_comm b,ev]
    exact ((val v).mp ph).mul_left' d
  · intro h
    rw [Nat.add_comm b] at h
    obtain ⟨v,ev⟩:=Nat.modEq_zero_iff_dvd.mp ((h.of_dvd (dvd_mul_right d m)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d s)))
    have eqv : v ≡ s [MOD m] := Nat.ModEq.mul_left_cancel' dp.ne' (ev ▸ h)
    refine ⟨v,?_,ev,(val v).mpr eqv⟩
    by_contra! hv
    have : v=0 := by omega
    simp [this] at ev
    omega

/-- A whole finite itinerary occupies one class modulo two to its exact
ordinary meeting time. This includes arbitrarily many distinct relays. -/
theorem single_class (xs : List Hop) :
    ∃ r<2^(elapsed xs+2), ∀ c, Accept xs c ↔ c ≡ r [MOD 2^(elapsed xs+2)] := by
  induction xs with
  | nil => exact ⟨3,by decide,fun _ => Iff.rfl⟩
  | cons h hs ih =>
    obtain ⟨s,_,last⟩:=ih
    have lc : (2^h.clock*2^(elapsed hs+2)).Coprime h.head.left := by
      rw [←pow_add]
      cases hh:h.head <;> simp only [Head.left]
      · simp
      · exact (by decide : Nat.Coprime 2 9).pow_left _
    have oc : (2^(elapsed hs+2)).Coprime h.output :=
      (by decide : Nat.Coprime 2 3).pow _ _
    have bp : 0<h.head.bias := by cases h.head <;> decide
    obtain ⟨r,rp,pre⟩:=lift_class (t:=s) bp (by positivity) (by positivity) oc lc
    have scale : 2^(elapsed (h::hs)+2)=2^h.clock*2^(elapsed hs+2) := by
      simp only [elapsed,Nat.add_assoc,pow_add (2:ℕ) h.clock]
    rw [scale]
    refine ⟨r,rp,fun c => ?_⟩
    rw [←pre]
    exact ⟨fun ⟨v,p,e,t⟩ => ⟨v,p,e,(last _).mp t⟩,
      fun ⟨v,p,e,t⟩ => ⟨v,p,e,(last _).mpr t⟩⟩

/-- On every fixed-grade nonfree cofactor ray, the class has period
2^elapsed; the ray already supplies the two low bits of the crest. -/
theorem ray_class {xs : List Hop} (nonempty : xs≠[]) (g W : ℕ) (ph : (3^g*W)%4=1) :
    ∃ r<2^elapsed xs, ∀ j, Accept xs (3^g*(W+12*j)) ↔ j ≡ r [MOD 2^elapsed xs] := by
  obtain ⟨s,_,spec⟩:=single_class xs
  have sphase : s%4=1 := by
    obtain ⟨h,hs,rfl⟩:=List.exists_cons_of_ne_nil nonempty
    exact source_phase ((spec s).mpr (Nat.ModEq.refl _))
  have sf : s=1+4*(s/4) := by omega
  have wf : 3^g*W=1+4*((3^g*W)/4) := by omega
  have lift (j : ℕ) : 3^g*(W+12*j)=1+4*((3^g*W)/4+3^(g+1)*j) := by
    calc 3^g*(W+12*j)=3^g*W+12*3^g*j := by ring
         _ = (1+4*((3^g*W)/4))+12*3^g*j := congrArg (·+12*3^g*j) wf
         _ = _ := by rw [pow_succ];ring
  let m:=2^elapsed xs
  have per : 2^(elapsed xs+2)=4*m := by dsimp only [m];rw [pow_add];ring
  obtain ⟨r,rp,inv⟩:=affine_residue (b:=(3^g*W)/4) (t:=s/4)
    (show 0 < m by dsimp [m];positivity) ((by decide : Nat.Coprime 2 3).pow (elapsed xs) (g+1))
  refine ⟨r,rp,fun j => ?_⟩
  rw [spec,←inv,per,lift j]
  constructor
  · intro h
    have h' : 1+4*((3^g*W)/4+3^(g+1)*j) ≡ 1+4*(s/4) [MOD 4*m] :=
      h.trans (congrArg (·%(4*m)) sf)
    exact Nat.ModEq.mul_left_cancel' (by decide : (4:ℕ)≠0) (Nat.ModEq.add_left_cancel' 1 h')
  · intro h
    exact ((h.mul_left' 4).add_left 1).trans (congrArg (·%(4*m)) sf.symm)

end CollatzConjecture.RelayTowerWords
