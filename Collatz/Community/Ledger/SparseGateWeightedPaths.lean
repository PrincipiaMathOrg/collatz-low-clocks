import Collatz.Community.Ledger.SparseGateReachDensity

/-! Weighted paths in the original undirected graph. If no path of length
at most L goes below n/64, every path from n to 1 pays for L+1 columns
whose inputs exceed n/576. A bounded vertex potential then gives the
same obstruction for arbitrary finite real linear combinations of columns. -/
namespace CollatzConjecture.SparseGateWeightedPaths
open SparseGateReachDensity

open SparseGateOrdinaryObstruction

private theorem path_of_run {w : List Move} {x y : ℕ} (hit : run w x=some y) :
    ∃ p : List ℕ, p.length  ≤  w.length ∧ Path (fun _ => False) x p y := by
  induction w generalizing x with
  | nil  => 
    have eq := Option.some.inj hit
    exact ⟨[],le_rfl,eq ▸ Path.nil x⟩
  | cons a w ih  => 
    cases step : advance a x with
    | none  =>  simp [run,step] at hit
    | some z  => 
      obtain ⟨p,len,tail⟩ := ih (by simpa only [run,step,Option.bind] using hit)
      rcases (move_iff x z).mp ⟨a,step⟩ with eq|fwd|rev
      · exact ⟨p,by simp;omega,eq ▸ tail⟩
      · exact ⟨x::p,by simpa using len,Path.cons (Or.inl ⟨rfl,fwd.symm⟩) tail⟩
      · exact ⟨z::p,by simpa using len,Path.cons (Or.inr (Or.inl ⟨rfl,rev.symm⟩)) tail⟩

theorem ordinary_path_iff (L n : ℕ) : shortDescent L n  ↔ 
    ∃ p y, Path (fun _ => False) n p y ∧ p.length  ≤  L ∧ 64*y  ≤  n := by
  constructor
  · rintro ⟨w,len,y,hit,cheap⟩
    obtain ⟨p,le,walk⟩ := path_of_run hit
    exact ⟨p,y,walk,len ▸ le,cheap⟩
  · rintro ⟨p,y,walk,len,cheap⟩
    by_contra miss
    have free (j x : ℕ) : ¬near (gateSite (fun _ => False)) j x := by
      induction j generalizing x with
      | zero  =>  simp [near,gateSite]
      | succ j ih  =>  rintro ⟨z,_,reach⟩;exact ih z reach
    exact (Nat.not_lt_of_ge cheap) (reject_of_ordinary miss (free L n) p y walk len)

theorem source_bound {gate : ℕ → Prop} {x y b : ℕ}
    (h : pricedEdge gate x y b) : x   ≤   9*b ∧ y   ≤   9*b := by
  have ordinary := step_bound b
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> omega

/-- Locate the current vertex and actual price at an indexed edge of a path. -/
private theorem prefix_at {gate : ℕ → Prop} {x y : ℕ} {p : List ℕ}
    (walk : Path gate x p y) (i : ℕ) (hi : i<p.length) :
    ∃ z v, Path gate x (p.take i) z ∧ pricedEdge gate z v p[i] := by
  induction walk generalizing i with
  | nil  =>  simp at hi
  | @cons x u y b bs head tail ih  => 
    cases i with
    | zero  =>  exact ⟨x,u,.nil _,head⟩
    | succ j  => 
      obtain ⟨z,v,pre,e⟩ := ih j (by simpa using hi)
      exact ⟨z,v,by simpa using Path.cons head pre,by simpa using e⟩

noncomputable def cost (a : ℝ) (p : List ℕ) : ℝ := (p.map fun b : ℕ => (b:ℝ)^a).sum

private theorem list_floor (f : ℕ → ℝ) (s : List ℕ) (fee : ℝ)
    (bound : ∀ b∈s, fee  ≤  f b) : (s.length:ℝ)*fee  ≤  (s.map f).sum := by
  induction s with
  | nil  =>  simp
  | cons b bs ih  => 
    have h := ih (fun v hv => bound v (by simp [hv]))
    have p := bound b (by simp)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
    linarith

theorem first_crossing_price {gate : ℕ → Prop} {L n : ℕ}
    (large : 64  ≤  n) (reject : rejecting gate L n) {f : ℕ → ℝ}
    (nonneg : ∀ b, 0  ≤  f b) {fee : ℝ}
    (localBound : ∀ b, n  ≤  576*b  →  fee  ≤  f b)
    {p : List ℕ} (walk : Path gate n p 1) :
    ((L:ℝ)+1)*fee  ≤  (p.map f).sum := by
  have long : L<p.length := by
    by_contra! short
    have bad := reject p 1 walk short
    omega
  have per (b : ℕ) (mem : b∈p.take (L+1)) : fee  ≤  f b := by
    obtain ⟨i,hi,bi⟩ := List.getElem_of_mem mem
    have ishort : i  ≤  L := by
      have size := List.length_take_le (L+1) p
      omega
    have valid : i<p.length := by omega
    have eb : p[i]=b := by simpa using bi
    obtain ⟨z,v,pre,e⟩ := prefix_at walk i valid
    have noDrop := reject (p.take i) z pre ((List.length_take_le ..).trans ishort)
    have cheap := (source_bound e).1
    rw [eb] at cheap
    have bound : n  ≤  576*b := by omega
    exact localBound b bound
  have pre := list_floor f (p.take (L+1)) _ per
  have pos : 0  ≤  ((p.drop (L+1)).map f).sum := by
    apply List.sum_nonneg
    intro b hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    exact nonneg v
  have split := congrArg (fun q : List ℕ => (q.map f).sum) (List.take_append_drop (L+1) p)
  simp only [List.map_append,List.sum_append] at split
  have len : (p.take (L+1)).length=L+1 := by simp [Nat.min_eq_left (by omega : L+1  ≤  p.length)]
  rw [len,Nat.cast_add,Nat.cast_one] at pre
  change _  ≤  (p.map f).sum
  linarith

theorem first_crossing_cost {gate : ℕ → Prop} {L n : ℕ}
    (large : 64  ≤  n) (reject : rejecting gate L n)
    (a : ℝ) (ha : 0  ≤  a) {p : List ℕ} (walk : Path gate n p 1) :
    ((L:ℝ)+1)*((n:ℝ)/576)^a   ≤   cost a p := by
  apply first_crossing_price large reject (fun b => Real.rpow_nonneg (Nat.cast_nonneg b) a) _ walk
  intro b bound
  apply Real.rpow_le_rpow (by positivity) _ ha
  have c : (n:ℝ)  ≤  576*(b:ℝ) := by exact_mod_cast bound
  linarith

/-- Monotonicity and boundedness of the actual shortcut imply a doubling
bound. Both applications of the shortcut are made at odd inputs. -/
theorem step_implies_doubling {w : ℕ → ℝ} (mono : Monotone w) {C : ℝ}
    (nonneg : 0  ≤  C) (bounded : ∀ b, w (shortcutStep b)  ≤  C*w b)
    {n : ℕ} (large : 10  ≤  n) : w (2*n)  ≤  C^2*w n := by
  let m := 2*((n-1)/2)+1
  let r := 2*((shortcutStep m-1)/2)+1
  have hm : ¬Even m := by rw [Nat.even_iff]; dsimp [m]; omega
  have hr : ¬Even r := by rw [Nat.even_iff]; dsimp [r]; omega
  have value : shortcutStep m=(3*m+1)/2 := by simp [shortcutStep,hm]
  have endValue : shortcutStep r=(3*r+1)/2 := by simp [shortcutStep,hr]
  have m_le : m ≤ n := by dsimp [m];omega
  have tmpos : 0<shortcutStep m := by rw [value];dsimp [m];omega
  have r_le : r ≤ shortcutStep m := by dsimp [r];omega
  have high : 2*n ≤ shortcutStep r := by
    rw [endValue]; dsimp [r];rw [value];dsimp [m];omega
  calc
    w (2*n)  ≤  w (shortcutStep r) := mono high
    _  ≤  C*w r := bounded r
    _  ≤  C*w (shortcutStep m) := mul_le_mul_of_nonneg_left (mono r_le) nonneg
    _  ≤  C*(C*w m) := mul_le_mul_of_nonneg_left (bounded m) nonneg
    _  ≤  C^2*w n := by
      rw [←mul_assoc,←pow_two]
      exact mul_le_mul_of_nonneg_left (mono m_le) (sq_nonneg C)

theorem ten_doublings {w : ℕ → ℝ} (mono : Monotone w) {C : ℝ}
    (nonneg : 0  ≤  C) (bounded : ∀ b, w (shortcutStep b)  ≤  C*w b)
    {n b : ℕ} (large : 5760  ≤  n) (nearby : n ≤ 576*b) :
    w n  ≤  (C^2)^10*w b := by
  have big : 10 ≤ b := by omega
  have chain (i : ℕ) : w (2^i*b)  ≤  (C^2)^i*w b := by
    induction i with
    | zero  =>  simp
    | succ i ih  => 
      have b_le : b ≤ 2^i*b := by
        have p : 1 ≤ (2:ℕ)^i := Nat.succ_le_iff.mpr (by positivity)
        simpa using Nat.mul_le_mul_right b p
      calc
        w (2^(i+1)*b) = w (2*(2^i*b)) := by congr 1;ring
        _  ≤  C^2*w (2^i*b) := step_implies_doubling mono nonneg bounded (big.trans b_le)
        _  ≤  C^2*((C^2)^i*w b) := mul_le_mul_of_nonneg_left ih (sq_nonneg C)
        _ = _ := by ring
  exact (mono (show n  ≤  2^10*b by norm_num; omega)).trans (chain 10)


def costly (gate : ℕ → Prop) (a M : ℝ) (n : ℕ) : Prop :=
  ∀ p, Path gate n p 1  →  M*(n:ℝ)^a < cost a p

theorem choose_cap (a M : ℝ) : ∃ L : ℕ, ∀ n : ℕ, 64  ≤  n  → 
    M*(n:ℝ)^a < ((L:ℝ)+1)*((n:ℝ)/576)^a := by
  obtain ⟨L,high⟩ := exists_nat_gt (M*(576:ℝ)^a)
  refine ⟨L,?_⟩
  intro n large
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have numer := Real.rpow_pos_of_pos pos a
  have denom := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<576) a
  have greater : M*(576:ℝ)^a < (L:ℝ)+1 := by linarith
  rw [Real.div_rpow pos.le (by norm_num)]
  calc M*(n:ℝ)^a = (M*576^a)*((n:ℝ)^a/576^a) := by field_simp
       _ < _ := mul_lt_mul_of_pos_right greater (div_pos numer denom)

theorem costly_lower_share {gate : ℕ → Prop} (zero : NullCount gate) (a M : ℝ)
    (nonneg : 0  ≤  a) : ∃ L : ℕ, LowerShare (6^L) (costly gate a M) := by
  obtain ⟨L,large⟩ := choose_cap a M
  refine ⟨L,(positive_lower_share zero L).eventually_mono (C:=64) ?_⟩
  intro n hn reject p path
  exact (large n hn).trans_le (first_crossing_cost hn reject a nonneg path)

end CollatzConjecture.SparseGateWeightedPaths
