import Mathlib
import Collatz.Community.Ledger.AffineMergeChecker
namespace CollatzConjecture.WalletInverseSquare

/-- Direct inverse words within a clock limit. The budget is divided by the slope
of each step. Integer preimages permit the modular counting argument on translated rays. -/
def Hit : ℕ → ℚ → ℤ → Prop
  | 0, b, _ => 1≤b
  | n+1, b, x => 1≤b ∨ Hit n (b/2) (2*x) ∨
      ∃ y : ℤ, 3*y+1=2*x ∧ Hit n (3*b/2) y

open scoped Classical

private theorem phase (a s : ℤ) (unit : s%3≠0) : ∃ i : ℕ, i<3 ∧
    (2*(a+s*i)-1)%3=0 ∧ ∀ t : ℕ, (2*(a+s*t)-1)%3=0 → t%3=i :=by
  have red (t : ℕ) : (2*(a+s*t)-1)%3=(2*(a%3+s%3*(t%3 : ℕ))-1)%3 :=by
    have same (x : ℤ) : Int.ModEq 3 x (x%3) :=by simp [Int.ModEq]
    push_cast
    exact ((Int.ModEq.refl (2:ℤ)).mul ((same a).add ((same s).mul (same (t:ℤ))))).sub (Int.ModEq.refl 1)
  have sa:=Int.emod_nonneg s (by decide : (3:ℤ)≠0)
  have sb:=Int.emod_lt_of_pos s (by decide : (0:ℤ)<3)
  have aa:=Int.emod_nonneg a (by decide : (3:ℤ)≠0)
  have ab:=Int.emod_lt_of_pos a (by decide : (0:ℤ)<3)
  rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with h|h|h <;>
    rcases (show s%3=1 ∨ s%3=2 by omega) with g|g
  all_goals
    first
    | refine ⟨0,by decide,by rw [red,h,g];decide,?_⟩
    | refine ⟨1,by decide,by rw [red,h,g];decide,?_⟩
    | refine ⟨2,by decide,by rw [red,h,g];decide,?_⟩
    intro t e
    rw [red,h,g] at e
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with w|w|w <;> rw [w] at e ⊢ <;> norm_num at *


theorem cover (h : ℕ) (b : ℚ) (hb : 0≤b) (a s : ℤ) (unit : s%3≠0) :
    ∃ xs : List ℕ, (∀ (t : ℕ), t < 3^h → Hit h b (a+s*t) → t∈xs) ∧
      (xs.length:ℚ)≤(3:ℚ)^h*b^2 :=by
  induction h generalizing b a s with
  | zero =>
    by_cases win : 1≤b
    · refine ⟨[0],by intro t ht _;simp_all,?_⟩
      simp only [List.length_singleton,Nat.cast_one,pow_zero,one_mul]
      nlinarith
    · exact ⟨[],by intro t _ hit;exact (win hit).elim,by simp; positivity⟩
  | succ n ih =>
    by_cases win : 1≤b
    · refine ⟨List.range (3^(n+1)),by intro t ht _;simpa using ht,?_⟩
      rw [List.length_range,Nat.cast_pow,Nat.cast_ofNat]
      exact le_mul_of_one_le_right (by positivity) (by nlinarith)
    have su : (2*s)%3≠0 :=by omega
    let m:ℕ:=3^n
    obtain ⟨i,ib,base,unique⟩:=phase a s unit
    let A:ℤ:=(2*(a+s*i)-1)/3
    have ia : 3*A+1=2*(a+s*i) :=by dsimp [A];omega
    obtain ⟨x0,ok0,c0⟩:=ih (b/2) (by positivity) (2*a) (2*s) su
    obtain ⟨x1,ok1,c1⟩:=ih (b/2) (by positivity) (2*(a+s*m)) (2*s) su
    obtain ⟨x2,ok2,c2⟩:=ih (b/2) (by positivity) (2*(a+s*(2*m))) (2*s) su
    obtain ⟨xo,oko,co⟩:=ih (3*b/2) (by positivity) A (2*s) su
    refine ⟨((x0 ++ (x1.map (fun u=>m+u))) ++ (x2.map (fun u=>2*m+u))) ++ (xo.map (fun u=>i+3*u)),?_,?_⟩
    · intro t ht hit
      have bound : t < 3*m :=by simpa [m,pow_succ,Nat.mul_comm] using ht
      rcases hit with w|dd|⟨y,eq,od⟩
      · exact (win w).elim
      · by_cases lo : t < m
        · have h0 : 2*(a+s*t)=2*a+(2*s)*t :=by ring
          rw [h0] at dd
          simp only [List.mem_append]
          exact Or.inl (Or.inl (Or.inl (ok0 _ lo dd)))
        · by_cases mid : t < 2*m
          · have sh : t=m+(t-m) :=by omega
            have eqv : 2*(a+s*t)=2*(a+s*m)+(2*s)*(t-m:ℕ) :=by
              nth_rw 1 [sh];push_cast;ring
            have found:=ok1 (t-m) (by change t-m < m;omega) (eqv ▸ dd)
            simp only [List.mem_append,List.mem_map]
            exact Or.inl (Or.inl (Or.inr ⟨_,found,sh.symm⟩))
          · have sh : t=2*m+(t-2*m) :=by omega
            have eqv : 2*(a+s*t)=2*(a+s*(2*m))+(2*s)*(t-2*m:ℕ) :=by
              nth_rw 1 [sh];push_cast;ring
            have found:=ok2 (t-2*m) (by change t-2*m < m;omega) (eqv ▸ dd)
            simp only [List.mem_append,List.mem_map]
            exact Or.inl (Or.inr ⟨_,found,sh.symm⟩)
      · have ri:=unique t (by omega)
        have sh : t=i+3*(t/3) :=by omega
        have rel : y=A+(2*s)*(t/3:ℕ) :=by
          have eqt : (t:ℤ)=i+3*(t/3:ℕ) :=by exact_mod_cast sh
          rw [eqt] at eq
          nlinarith
        have found:=oko (t/3) (by change t/3 < m;omega) (rel ▸ od)
        simp only [List.mem_append,List.mem_map]
        exact Or.inr ⟨_,found,sh.symm⟩
    · simp only [List.length_append,List.length_map,Nat.cast_add]
      calc
        _ ≤ 3*((3:ℚ)^n*(b/2)^2)+3^n*(3*b/2)^2 :=by linarith
        _ = 3^(n+1)*b^2 :=by ring

theorem count (h : ℕ) (b : ℚ) (hb : 0≤b) (a s : ℤ) (unit : s%3≠0) :
    let S := (Finset.range (3^h)).filter (fun (t : ℕ)=>Hit h b (a+s*t))
    (S.card:ℚ) ≤ (3:ℚ)^h*b^2 :=by
  classical
  obtain ⟨xs,inside,sz⟩:=cover h b hb a s unit
  dsimp only
  have sub : (Finset.range (3^h)).filter (fun (t : ℕ)=>Hit h b (a+s*t)) ⊆ xs.toFinset :=by
    intro t ht
    obtain ⟨a,b⟩:=Finset.mem_filter.mp ht
    exact List.mem_toFinset.mpr (inside t (Finset.mem_range.mp a) b)
  exact (by exact_mod_cast (Finset.card_le_card sub).trans (List.toFinset_card_le xs) :
    (((Finset.range (3^h)).filter (fun (t : ℕ)=>Hit h b (a+s*t))).card:ℚ)≤xs.length).trans sz


local notation "T" =>shortcutStep

def oddMoves (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => oddMoves n j + if Even (T^[j] n) then 0 else 1

theorem physical (j n : ℕ) (b : ℚ) (cost : (2:ℚ)^j ≤ b*3^(oddMoves n j)) :
    Hit j b (T^[j] n : ℕ) :=by
  induction j generalizing b with
  | zero => simpa [Hit,oddMoves] using cost
  | succ j ih =>
    let m:=T^[j] n
    rw [Function.iterate_succ_apply']
    change Hit (j+1) b (T m : ℕ)
    change (2:ℚ)^(j+1)≤b*3^(oddMoves n j+if Even m then 0 else 1) at cost
    by_cases ev : Even m
    · apply Or.inr;apply Or.inl
      have eq:(2:ℤ)*(T m : ℕ)=m :=by
        unfold shortcutStep
        rw [if_pos ev]
        obtain ⟨u,hu⟩:=ev
        omega
      rw [eq];apply ih
      simp only [if_pos ev,Nat.add_zero,pow_succ] at cost
      linarith
    · apply Or.inr;apply Or.inr
      refine ⟨m,?_,ih _ ?_⟩
      · unfold shortcutStep
        rw [if_neg ev]
        rw [Nat.even_iff] at ev
        omega
      · rw [if_neg ev,pow_succ,pow_succ] at cost
        linarith

theorem more {j : ℕ} {b : ℚ} {x : ℤ} (h : Hit j b x) : Hit (j+1) b x :=by
  induction j generalizing b x with
  | zero => exact Or.inl h
  | succ j ih =>
    rcases h with a|a|⟨y,eq,a⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl (ih a))
    · exact Or.inr (Or.inr ⟨y,eq,ih a⟩)

def Direct (h : ℕ) (b : ℚ) (x : ℕ) : Prop :=
  ∃ n j : ℕ, j≤h ∧ T^[j] n=x ∧ (2:ℚ)^j≤b*3^(oddMoves n j)

theorem direct_hit {h : ℕ} {b : ℚ} {x : ℕ} (d : Direct h b x) : Hit h b x :=by
  obtain ⟨n,j,leq,eq,cost⟩:=d
  have hit:=physical j n b cost
  rw [eq] at hit
  induction h,leq using Nat.le_induction with
  | base =>exact hit
  | succ m hm ih =>exact more ih

theorem density (h : ℕ) (b : ℚ) (hb : 0≤b) (a s : ℕ) (unit : (s:ℤ)%3≠0) :
    (((Finset.range (3^h)).filter (fun (t:ℕ)=>Direct h b (a+s*t))).card : ℚ) ≤ (3:ℚ)^h*b^2 :=by
  have mask : (Finset.range (3^h)).filter (fun (t:ℕ)=>Direct h b (a+s*t)) ⊆
      (Finset.range (3^h)).filter (fun (t:ℕ)=>Hit h b ((a:ℤ)+(s:ℤ)*t)) :=by
    intro t ht
    obtain ⟨t0,good⟩:=Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨t0,by simpa using direct_hit good⟩
  exact (by exact_mod_cast Finset.card_le_card mask :
    (((Finset.range (3^h)).filter (fun (t:ℕ)=>Direct h b (a+s*t))).card : ℚ)≤
    (((Finset.range (3^h)).filter (fun (t:ℕ)=>Hit h b ((a:ℤ)+(s:ℤ)*t))).card : ℚ)).trans (count h b hb a s unit)

#print axioms cover
#print axioms density
end CollatzConjecture.WalletInverseSquare
