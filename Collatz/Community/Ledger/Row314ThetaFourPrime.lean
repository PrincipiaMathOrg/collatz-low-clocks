import Mathlib.Init

namespace CollatzConjecture.Row314ThetaFourPrime

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

def positiveMarks : List Nat := [200,448,820,1056,1262,1443,1624,1818,2161]
def marks : List Nat := 0 :: positiveMarks
def zeroAt (h : Nat) : Bool := decide (h ≤ 2252) && !marks.contains h

/-- Clock zero is the first normalized mark. The final measured completion
    certifies the observed zero at 2252. -/
def firstClock (n : Nat) : Nat → Option Nat
  | 0 => if n = 1 then some 0 else none
  | fuel+1 => if n = 1 then some 0 else
      (firstClock (if n % 2 = 0 then n/2 else (3*n+1)/2) fuel).map (·+1)

def physicalClocks : Option (List Nat) := do
  let gaps ← (List.range 11).mapM fun i => firstClock (5004055690642+2972033482752*i) 512
  return ((gaps.scanl (·+·) 0).drop 1).map (·-258)

theorem physical : physicalClocks = some (marks ++ [2409]) := by decide +kernel

/-- Local support interface. A common root prefix has length c and the first
    distinct digits have modulus p^(c+1). All excluded clocks in either root
    class must occupy a single exceptional lift modulo p^(c+2). -/
structure Local where
  p : Nat
  c : Nat
  r : Nat
  s : Nat
  prime : ∀ d, 2 ≤ d → d < p → p % d ≠ 0
  lower : 3 ≤ p
  split : p % 8 = 1 ∨ p % 8 = 3
  bit : Nat → Bool
  root : ∀ h, bit h → h % p^(c+1) = r ∨ h % p^(c+1) = s
  forced : ∀ z, (z = r ∨ z = s) → ∀ x y, zeroAt x → zeroAt y →
    x % p^(c+1) = z → y % p^(c+1) = z →
    x % (p^(c+1)*p) = y % (p^(c+1)*p)

private def testPair (p m h x y : Nat) : Bool :=
  zeroAt x && zeroAt y && (x%m == h%m) && (y%m == h%m) &&
    !(x%(m*p) == y%(m*p))

private def keep (p m h : Nat) : Bool :=
  !((List.range 7).any fun i => [1,2].any fun d =>
    let x := h%m+i*m
    testPair p m h x (x+d*m))

private theorem survives (S : Local) (h : Nat) (b : S.bit h) :
    keep S.p (S.p^(S.c+1)) h := by
  let m := S.p^(S.c+1)
  have ex : ∀ x y, testPair S.p m h x y = false := by
    intro x y
    apply Classical.byContradiction
    intro bad
    have t : testPair S.p m h x y = true := by cases e : testPair S.p m h x y <;> simp_all
    simp only [testPair, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at t
    obtain ⟨⟨⟨⟨hx,hy⟩,hm⟩,hn⟩,hne⟩ := t
    exact hne (S.forced (h%m) (S.root h b) x y hx hy hm hn)
  simp [keep, m, ex]

private def smallDivs : List Nat := [3,5,7,11,13,17,19,23,29,31,37,41,43]

private def screen (p : Nat) : Bool :=
  decide (3 ≤ p) && ((p%8 == 1) || (p%8 == 3)) &&
  smallDivs.all fun d => decide (p ≤ d) || !(p%d == 0)

private theorem screened (S : Local) : screen S.p := by
  have divs : ∀ d ∈ smallDivs, 2 ≤ d := by decide
  simp only [screen, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq, List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
  exact ⟨⟨S.lower,S.split⟩, fun d hd => by
    by_cases h : S.p ≤ d
    · exact Or.inl h
    · exact Or.inr (S.prime d (divs d hd) (by omega))⟩

private def residues (m : Nat) (l : List Nat) := l.map (· % m)

private def acceptable (p m : Nat) : Bool :=
  if (residues m positiveMarks).Nodup then true else
    let l := positiveMarks.filter (keep p m)
    decide (l.length ≤ 2) || decide ((residues m l).Nodup)

private def page (start : Nat) : Bool :=
  (List.range 32).all fun offset =>
    let p := start+offset
    !screen p || (List.range 7).all fun c =>
      decide (2161 < p^(c+1)) || acceptable p (p^(c+1))

private theorem pages : ((List.range 68).all fun i => page (32*i)) = true := by
  decide +kernel

private theorem small (S : Local) (hm : S.p^(S.c+1) ≤ 2161) :
    acceptable S.p (S.p^(S.c+1)) := by
  have hp := Nat.le_pow (a:=S.p) (b:=S.c+1) (by omega)
  have hc : S.c < 7 := by
    apply Classical.byContradiction
    intro bad
    have h1 := Nat.pow_le_pow_left S.lower (S.c+1)
    have h2 : 3^7 ≤ 3^(S.c+1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hbank := List.all_eq_true.mp pages (S.p/32) (by simp; omega)
  have hread := List.all_eq_true.mp hbank (S.p%32) (by simp; omega)
  have he : 32*(S.p/32)+S.p%32 = S.p := by omega
  rw [he] at hread
  simp only [screened S, Bool.not_true, Bool.false_or] at hread
  have hcell := List.all_eq_true.mp hread S.c (by simp; omega)
  simpa [Nat.not_lt_of_ge hm] using hcell

private theorem unique_bound (l : List Nat) (m r s : Nat) (hd : (residues m l).Nodup)
    (hit : ∀ h ∈ l, h%m=r ∨ h%m=s) : l.length ≤ 2 := by
  have sub : residues m l ⊆ [r,s] := by
    intro x hx
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hx
    simpa using hit h hh
  have := hd.length_le_of_subset sub
  simpa [residues] using this

theorem local_bound (S : Local) : (positiveMarks.filter S.bit).length ≤ 2 := by
  let m := S.p^(S.c+1)
  let l := positiveMarks.filter S.bit
  have sl : List.Sublist l positiveMarks := List.filter_sublist
  have rt : ∀ h ∈ l, h%m=S.r ∨ h%m=S.s := fun h hh => S.root h (List.mem_filter.mp hh).2
  by_cases dup : (residues m positiveMarks).Nodup
  · exact unique_bound l m S.r S.s ((sl.map _).nodup dup) rt
  have hm : m ≤ 2161 := by
    apply Classical.byContradiction
    intro bad
    have le : ∀ h ∈ positiveMarks, h ≤ 2161 := by decide
    have eq : residues m positiveMarks = positiveMarks := by
      calc
        residues m positiveMarks = positiveMarks.map id := List.map_congr_left (fun h hh =>
          Nat.mod_eq_of_lt (by have := le h hh; omega))
        _ = positiveMarks := List.map_id _
    apply dup
    rw [eq]
    decide
  have ok := small S hm
  change acceptable S.p m = true at ok
  simp [acceptable, dup] at ok
  let k := positiveMarks.filter (keep S.p m)
  have sub : List.Sublist l k := by
    have eq : l = k.filter S.bit := by
      unfold l k
      rw [List.filter_filter]
      apply List.filter_congr
      intro h _
      cases b : S.bit h with
      | false => simp
      | true => simp [show keep S.p m h = true from survives S h b]
    exact eq ▸ List.filter_sublist
  rcases ok with few | nd
  · exact Nat.le_trans sub.length_le few
  · exact unique_bound l m S.r S.s ((sub.map _).nodup nd) rt

private theorem union_le (l : List Nat) (p q : Nat → Bool) :
    (l.filter (fun h => p h || q h)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons h t ih =>
    cases hp : p h <;> cases hq : q h <;> simp [hp,hq] <;> omega

private theorem combined (ss : List Local) : (positiveMarks.filter
    (fun h => ss.any (fun S => S.bit h))).length ≤ 2*ss.length := by
  induction ss with
  | nil => decide
  | cons s t ih =>
    have u := union_le positiveMarks s.bit (fun h => t.any (fun S => S.bit h))
    have b := local_bound s
    simpa only [List.any_cons, List.length_cons] using (show
      (positiveMarks.filter (fun h => s.bit h || t.any (fun S => S.bit h))).length
        ≤ 2*(t.length+1) by omega)

/-- Any list of fitting local prime supports covering the ten observed marks
    through normalized 2252 contains at least five entries. -/
theorem at_least_five (ss : List Local)
    (covers : ∀ h ∈ marks, ss.any (fun S => S.bit h)) : 5 ≤ ss.length := by
  have all : (positiveMarks.filter (fun h => ss.any (fun S => S.bit h))).length
      = positiveMarks.length := List.length_filter_eq_length_iff.mpr
        (fun h hh => covers h (List.mem_cons_of_mem _ hh))
  have h := combined ss
  have n : positiveMarks.length=9 := by decide
  omega

/-- Oddness of the truncated number of consecutive matching residue digits. -/
def rootBit (p m a h : Nat) : Nat → Bool
  | 0 => false
  | n+1 => (h%m == a%m) && !(rootBit p (m*p) a h n)

/-- For an active split prime, m=p^(c+1), and steps+1=e-c. The two
    separated Hensel roots may be specified by any integer representatives. -/
structure Roots where
  p : Nat
  c : Nat
  steps : Nat
  a : Nat
  b : Nat
  prime : ∀ d, 2 ≤ d → d < p → p%d ≠ 0
  lower : 3 ≤ p
  split : p%8=1 ∨ p%8=3

def Roots.bit (q : Roots) (h : Nat) : Bool :=
  rootBit q.p (q.p^(q.c+1)) q.a h (q.steps+1) ||
  rootBit q.p (q.p^(q.c+1)) q.b h (q.steps+1)

private theorem next_digit {p m a h n : Nat} (same : h%m=a%m)
    (off : h%(m*p) ≠ a%(m*p)) : rootBit p m a h (n+1) := by
  cases n <;> simp [rootBit,same,off]

def Roots.fitting (q : Roots) (clean : ∀ h, zeroAt h → q.bit h = false) : Local where
  p := q.p
  c := q.c
  r := q.a % q.p^(q.c+1)
  s := q.b % q.p^(q.c+1)
  bit := q.bit
  prime := q.prime
  lower := q.lower
  split := q.split
  root := by
    intro h yes
    simp only [Roots.bit,rootBit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at yes
    exact yes.elim (fun z => Or.inl z.1) (fun z => Or.inr z.1)
  forced := by
    intro z hz x y zx zy hx hy
    let m := q.p^(q.c+1)
    have pin : ∀ w, zeroAt w → ∀ a, (a=q.a ∨ a=q.b) → w%m=a%m →
        w%(m*q.p)=a%(m*q.p) := by
      intro w zw a ha same
      apply Classical.byContradiction
      intro off
      have th := next_digit (n:=q.steps) same off
      have c := clean w zw
      rcases ha with rfl | rfl <;> simp [Roots.bit, m] at th c <;> simp_all
    rcases hz with rfl | rfl
    · exact (pin x zx q.a (Or.inl rfl) hx).trans (pin y zy q.a (Or.inl rfl) hy).symm
    · exact (pin x zx q.b (Or.inr rfl) hx).trans (pin y zy q.b (Or.inr rfl) hy).symm

/-- Covers the whole unbounded split-prime-power readout: no exponent bound
    is assumed. Zero-contributing factors can simply be omitted. -/
theorem roots_require_five (qs : List Roots)
    (fits : ∀ h, h ≤ 2252 → qs.any (fun q => q.bit h) = marks.contains h) :
    5 ≤ qs.length := by
  have clean : ∀ q ∈ qs, ∀ h, zeroAt h → q.bit h = false := by
    intro q hq h hz
    simp only [zeroAt,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hz
    have hfalse := (fits h hz.1).trans hz.2
    by_cases hbit : q.bit h = true
    · have yes := List.any_eq_true.mpr (show ∃ r ∈ qs, r.bit h = true from ⟨q,hq,hbit⟩)
      simp_all
    · cases e : q.bit h <;> simp_all
  let ss := qs.attach.map (fun q => q.val.fitting (clean q.val q.property))
  have cov : ∀ h ∈ marks, ss.any (fun q => q.bit h) := by
    intro h hh
    have bounds : ∀ n ∈ marks, n ≤ 2252 := by decide
    have yes := fits h (bounds h hh)
    rw [List.contains_iff_mem.mpr hh] at yes
    obtain ⟨r,hr,hb⟩ := List.any_eq_true.mp yes
    let v : {r // r ∈ qs} := ⟨r,hr⟩
    apply List.any_eq_true.mpr
    exact ⟨r.fitting (clean r hr),List.mem_map.mpr ⟨v,List.mem_attach _ _,rfl⟩,hb⟩
  simpa [ss] using at_least_five ss cov

/-- A factorization supplies at most one active chart per distinct prime.
    Other prime factors may be present without contributing any mark. -/
theorem distinct_prime_bound (qs : List Roots) (factors : List Nat)
    (once : (qs.map Roots.p).Nodup) (from_factors : qs.map Roots.p ⊆ factors)
    (fits : ∀ h, h ≤ 2252 → qs.any (fun q => q.bit h) = marks.contains h) :
    5 ≤ factors.length := by
  have count : qs.length ≤ factors.length := by
    simpa using once.length_le_of_subset from_factors
  exact Nat.le_trans (roots_require_five qs fits) count

end CollatzConjecture.Row314ThetaFourPrime
