import Collatz.Community.Ledger.WalletInverseSquare
namespace CollatzConjecture.WalletInverseConditional
open WalletInverseSquare (Hit)
open scoped Classical
set_option maxHeartbeats 1600000
/-- A finite exact upper bound on all later inverse words after exposing up to d fixed trits. -/
def W : ℕ → ℕ → ℤ → ℕ → ℕ → ℕ
| 0,d,_,p,q => if q≤p then q^2 else 3^d*p^2
| j+1,d,a,p,q =>
  if q≤p then 4^(j+1)*q^2 else
  match d with
  | 0 => 4^(j+1)*p^2
  | d+1 => W j (d+1) (2*a) p (2*q) +
      if (2*a-1)%3=0 then W j d ((2*a-1)/3) (3*p) (2*q) else 0

private theorem enlarge {h : ℕ} {b : ℚ} {x : ℤ} (hit : Hit h b x) (d : ℕ) : Hit (h+d) b x :=by
  induction d with
  | zero =>exact hit
  | succ d ih =>exact WalletInverseSquare.more ih

private theorem coarse (h d : ℕ) (a s : ℤ) (unit : s%3≠0) (b : ℚ) (bp : 0≤b) :
    ∃ xs : List ℕ, (∀ (t : ℕ), t<3^h → Hit h b (a+3^d*s*t) → t∈xs) ∧
      (xs.length:ℚ)≤(3:ℚ)^h*(3^d*b^2) :=by
  obtain ⟨ys,mem,bd⟩:=WalletInverseSquare.cover (h+d) b bp a s unit
  refine ⟨ys.map (·/3^d),?_,?_⟩
  · intro t ht hit
    have eq : a+s*(3^d*t:ℕ)=a+3^d*s*t :=by push_cast;ring
    have within : 3^d*t<3^(h+d) :=by
      rw [pow_add,Nat.mul_comm (3^h)]
      exact Nat.mul_lt_mul_of_pos_left ht (by positivity)
    exact List.mem_map.mpr ⟨3^d*t,mem _ within (eq ▸ enlarge hit d),Nat.mul_div_cancel_left _ (by positivity)⟩
  · rw [List.length_map,pow_add] at *;linarith

private theorem peel {h : ℕ} {b : ℚ} {x : ℤ} (notyet : ¬1≤b) (hit : Hit h b x) :
    Hit h (b/2) (2*x) ∨ ∃y : ℤ,3*y+1=2*x ∧ Hit h (3*b/2) y :=by
  cases h with
  | zero =>exact (notyet hit).elim
  | succ h =>
    rcases hit with win|ev|⟨y,eq,od⟩
    · exact (notyet win).elim
    · exact Or.inl (WalletInverseSquare.more ev)
    · exact Or.inr ⟨y,eq,WalletInverseSquare.more od⟩

theorem cover (j d h : ℕ) (a s : ℤ) (unit : s%3≠0) (p q : ℕ) (qp : 0<q) :
    ∃ xs : List ℕ, (∀ (t : ℕ), t<3^h → Hit h ((p:ℚ)/q) (a+3^d*s*t) → t∈xs) ∧
      (xs.length:ℚ) * (4^j*(q:ℚ)^2) ≤ (3:ℚ)^h * W j d a p q :=by
  have qpos : (0:ℚ)<q:=by exact_mod_cast qp
  by_cases spent : q≤p
  · refine ⟨List.range (3^h),by intro t ht _;simpa using ht,?_⟩
    have eq : W j d a p q=4^j*q^2 :=by cases j <;> simp [W,spent]
    rw [eq,List.length_range];push_cast;ring_nf;exact le_rfl
  · induction j generalizing d a s p q with
    | zero =>
      obtain ⟨xs,mem,bd⟩:=coarse h d a s unit ((p:ℚ)/q) (by positivity)
      refine ⟨xs,mem,?_⟩
      simp only [W,spent,if_false,pow_zero,one_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      field_simp at bd;linarith
    | succ j ih =>
      cases d with
      | zero =>
        obtain ⟨xs,mem,bd⟩:=coarse h 0 a s unit ((p:ℚ)/q) (by positivity)
        refine ⟨xs,mem,?_⟩
        simp only [W,spent,if_false,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
        simp only [pow_zero,one_mul] at bd
        field_simp at bd
        calc
          _ = 4^(j+1)*((xs.length:ℚ)*q^2) :=by ring
          _ ≤ 4^(j+1)*(3^h*(p:ℚ)^2) :=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ :=by ring
      | succ d =>
        have su : (2*s)%3≠0 :=by omega
        have q2 : 0<2*q :=by omega
        have Child (d' : ℕ) (a' : ℤ) (p' : ℕ) :
            ∃ xs : List ℕ, (∀ (t : ℕ),t<3^h → Hit h ((p':ℚ)/(2*q)) (a'+3^d'*(2*s)*t) → t∈xs) ∧
            (xs.length:ℚ)*(4^j*(2*q)^2) ≤ (3:ℚ)^h*W j d' a' p' (2*q) :=by
          by_cases doneNow : 2*q≤p'
          · refine ⟨List.range (3^h),by intro t ht _;simpa using ht,?_⟩
            have eq : W j d' a' p' (2*q)=4^j*(2*q)^2 :=by cases j <;> simp [W,doneNow]
            rw [eq,List.length_range];push_cast;ring_nf;exact le_rfl
          · simpa only [Nat.cast_mul,Nat.cast_ofNat] using ih d' a' (2*s) su p' (2*q) q2
              (by exact_mod_cast q2) doneNow
        obtain ⟨xe,em,eb⟩:=Child (d+1) (2*a) p
        have fee : ¬1≤(p:ℚ)/q :=by rw [le_div_iff₀ qpos];exact_mod_cast (by omega : ¬1*q≤p)
        have evenmem {t : ℕ} (tb : t<3^h) (hit : Hit h (((p:ℚ)/q)/2) (2*(a+3^(d+1)*s*t))) : t∈xe :=by
          apply em t tb
          convert hit using 1 <;> ring
        have weight : (4:ℚ)^(j+1)*q^2=4^j*(2*q)^2 :=by ring
        by_cases valid : (2*a-1)%3=0
        · obtain ⟨xo,om,ob⟩:=Child d ((2*a-1)/3) (3*p)
          refine ⟨xe++xo,?_,?_⟩
          · intro t tb hit
            rcases peel fee hit with ev|⟨y,relation,od⟩
            · exact List.mem_append_left _ (evenmem tb ev)
            · apply List.mem_append_right _;apply om t tb
              have val : (2*a-1)/3+3^d*(2*s)*t=y :=by
                rw [pow_succ] at relation
                have w : 3*((2*a-1)/3)=2*a-1 :=by omega
                nlinarith only [w,relation]
              rw [val];convert od using 1 <;> push_cast <;> ring
          · simp only [W,spent,valid,if_true,if_false,List.length_append,Nat.cast_add,weight]
            linarith
        · refine ⟨xe,?_,?_⟩
          · intro t tb hit;rcases peel fee hit with ev|⟨y,relation,od⟩
            · exact evenmem tb ev
            · exfalso;apply valid
              have eq : 2*a-1=3*(y-2*3^d*s*t) :=by rw [pow_succ] at relation;linear_combination -relation
              rw [eq,Int.mul_emod_right]
          · simpa only [W,spent,valid,if_false,add_zero,weight] using eb

theorem period (j d : ℕ) (a r : ℤ) (p q : ℕ) :
    W j d (a+3^d*r) p q=W j d a p q :=by
  induction j generalizing d a r p q with
  | zero =>rfl
  | succ j ih =>
    by_cases doneNow:q≤p
    · simp only [W,doneNow,if_true]
    cases d with
    | zero =>simp [W,doneNow]
    | succ d =>
      have ev : 2*(a+3^(d+1)*r)=2*a+3^(d+1)*(2*r) :=by ring
      have sh : 2*(a+3^(d+1)*r)-1=(2*a-1)+3*(3^d*(2*r)) :=by ring
      have md : (2*(a+3^(d+1)*r)-1)%3=(2*a-1)%3 :=by rw [sh];omega
      have dv : (2*(a+3^(d+1)*r)-1)/3=(2*a-1)/3+3^d*(2*r) :=by rw [sh];omega
      simp only [W,doneNow,if_false]
      rw [md,dv,ev,ih,ih]
#print axioms cover
#print axioms period
end CollatzConjecture.WalletInverseConditional
