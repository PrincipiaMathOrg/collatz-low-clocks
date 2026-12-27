import Collatz.Community.Ledger.RegistryRowZeroPhysicalMultiplicity
import Collatz.Community.Ledger.RegistryPooledCoreShape

/-! The complete integer lower count for one common core and one gap size.
Each row-zero word gets the best lower count from its allowed extension
lengths before we sum disjoint physical words. -/
namespace CollatzConjecture.RegistryPooledPhysicalOutput

open Finset RegistryBallotWords RegistryEndpointCounts RegistryHeightWordBridge
open RegistrySplicePrice RegistryTransferNumerics RegistryPhysicalWords
open RegistryRowZeroWordCount RegistryRowZeroLiveLiftCount RegistryRowZeroLiftLiveness
open RegistryRowZeroCoreFiber
open private sum_counts from Collatz.Community.Ledger.RegistrySpliceFamilies

def rescueGate (s : ℚ) (r reserve : ℕ) : ℕ → Bool :=
  fun v => decide ((2:ℚ)^reserve ≤ s * height r v)

def goodCount (s : ℚ) (g r : ℕ) : ℕ :=
  count (strictGate s) r (rescueGate s r (g+3-r))

def liftAt (s : ℚ) (g r : ℕ) : ℕ :=
  let k := (2:ℕ)^(g+2)/9
  let G := goodCount s g r
  (k/2^r)*G+(G-(2^r-k%2^r))

def liftWeight (s : ℚ) (g : ℕ) : ℕ :=
  (List.range (g+2)).foldl (fun a r => max a (liftAt s g r)) 0

private theorem max_fold_le {f : ℕ → ℕ} {cap d : ℕ} {xs : List ℕ}
    (hd : d ≤ cap) (hn : ∀ i ∈ xs, f i ≤ cap) :
    xs.foldl (fun a r => max a (f r)) d ≤ cap := by
  induction xs generalizing d with
  | nil => exact hd
  | cons x xs ih =>
    apply ih (max_le hd (hn x (by simp)))
    intro i hi
    exact hn i (List.mem_cons_of_mem _ hi)

private theorem keep_prefix {w : List Bool} (safe : Strict 1 w) : PrefixOK w := by
  intro i hi
  by_cases z : i=0
  · subst i; simp
  have strict := safe i (by omega) hi
  rw [one_mul,slope_eq_height,height,List.length_take,Nat.min_eq_left hi] at strict
  have bound := (lt_div_iff₀ (by positivity)).mp strict
  exact_mod_cast (by simpa only [one_mul] using bound.le : (2:ℚ)^i ≤ 3^((w.take i).count true))

private theorem floor_to_nat {w v : List Bool} {i extra : ℕ} (hi : i ≤ v.length)
    (bound : (2:ℚ)^extra ≤ slope w * slope (v.take i)) :
    2^(w.length+i+extra) ≤ 3^(w.count true+(v.take i).count true) := by
  unfold RegistrySplicePrice.slope at bound
  rw [List.length_take,Nat.min_eq_left hi,div_mul_div_comm,le_div_iff₀ (by positivity)] at bound
  have conv : (2:ℚ)^(w.length+i+extra) ≤ (3:ℚ)^(w.count true+(v.take i).count true) := by
    simp only [pow_add]
    calc
      _ = (2:ℚ)^extra * (2^w.length * 2^i) := by ring
      _ ≤ _ := bound
  exact_mod_cast conv

private theorem rescue_ok {s : ℚ} {w v : List Bool} {r reserve : ℕ}
    (head : PrefixOK w) (lower : s ≤ slope w)
    (mem : v ∈ selected (strictGate s) r (rescueGate s r reserve)) : v.length=r ∧ TailOK w v reserve := by
  obtain ⟨len,hpass,hend⟩ := mem_selected.mp mem
  refine ⟨len,?_,?_⟩
  · intro i hi
    by_cases z : i=0
    · subst i
      simpa using head w.length le_rfl
    have h := (strict_pass s v).mpr hpass i (by omega) hi
    have scale : s*slope (v.take i) ≤ slope w*slope (v.take i) :=
      mul_le_mul_of_nonneg_right lower (slope_pos (v.take i)).le
    have floor := floor_to_nat (extra:=0) hi (h.le.trans scale)
    simpa using floor
  · have h : (2:ℚ)^reserve ≤ s*height r (v.count true) := of_decide_eq_true hend
    rw [←len,←slope_eq_height] at h
    have scaled := h.trans (mul_le_mul_of_nonneg_right lower (slope_pos v).le)
    have floor := floor_to_nat (w:=w) (v:=v) (extra:=reserve) le_rfl (by simpa only [List.take_length] using scaled)
    simpa using floor

theorem covers_word {m g : ℕ} {s : ℚ} {w : List Bool}
    (six : 6 ≤ m) (gap : 3 ≤ g) (len : w.length=m) (first : w.take 6=bits 6 39)
    (safe : Strict 1 w) (lower : s ≤ slope w) :
    liftWeight s g ≤ (wordBand (m+g) m w).card := by
  classical
  apply max_fold_le (Nat.zero_le _)
  intro r hr
  have bound := lift_per_word (r:=r) six gap (by have := List.mem_range.mp hr; omega) len first
    (keep_prefix safe) (selected (strictGate s) r (rescueGate s r (g+3-r)))
    (fun v hv => rescue_ok (keep_prefix safe) lower hv)
  simpa only [liftAt,goodCount,card_selected] using bound

def tailCount (s : ℚ) (R g : ℕ) : ℕ :=
  ((List.range (R+1)).map (fun v =>
    count (strictGate s) R (fun k => decide (k=v)) *
      liftWeight (s*height R v) g)).sum

def output (R g : ℕ) (coreNeed coreHeight : ℚ) : ℕ :=
  ((List.range 17).map (fun j =>
    let h := height 22 (5+j)
    if coreNeed < h then headCount 16 j * tailCount (h*coreHeight) R g else 0)).sum

private theorem length_of_head (v : List Bool) (mem : v ∈ family headPart 16) :
    (fixed++v).length=22 := by simp [((mem_family.mp mem).1)]

private theorem head_safe (v : List Bool) (mem : v ∈ family headPart 16) :
    Strict 1 (fixed++v) := by
  apply strict_join fixed_strict
  rw [one_mul,fixed_slope]
  exact (strict_pass _ _).mpr (mem_family.mp mem).2

private theorem head_height (v : List Bool) (mem : v ∈ family headPart 16) :
    slope (fixed++v)=height 22 (5+v.count true) := by
  rw [slope_eq_height,length_of_head v mem,List.count_append,fixed_ones]

private theorem tail_sum (s : ℚ) (R g : ℕ) :
    (∑ t ∈ family (strictGate s) R, liftWeight (s*height R (t.count true)) g) = tailCount s R g := by
  classical
  rw [sum_counts _ R (fun i => liftWeight (s*height R i) g)]
  · unfold tailCount
    rw [←List.sum_toFinset _ List.nodup_range]
    simp only [List.toFinset_range]
    apply Finset.sum_congr rfl
    intro i hi
    have eq : (family (strictGate s) R).filter (fun t => t.count true=i) =
        selected (strictGate s) R (fun k => decide (k=i)) := by
      ext t
      simp only [Finset.mem_filter,mem_family,mem_selected,decide_eq_true_eq,and_assoc]
    rw [eq,card_selected]
  · intro t ht
    exact (List.count_le_length (a:=true) (l:=t)).trans_eq (mem_family.mp ht).1

theorem covers_core {B q g : ℕ} {core : List Bool} {hi low : ℚ}
    (size : core.length=q) (gap : 3 ≤ g) (width : 22+g ≤ B)
    (upper : RegistryWordCoreBounds.need core ≤ hi)
    (lower : low ≤ slope core) (pos : 0 ≤ low) :
    output (B-22-g) g hi low ≤ ((rowZeroBand (B+q)).filter fun x => label 22 q x=core).card := by
  classical
  let R := B-22-g
  let F := family headPart 16
  let pool := F.filter fun v => hi < slope (fixed++v)
  let heads := pool.image (fun v => fixed++v)
  let tails := fun head => family (strictGate (slope head*low)) R
  let weight := fun head tail => liftWeight ((slope head*low)*slope tail) g
  have len (h : List Bool) (hh : h ∈ heads) : h.length=22 := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hh
    exact length_of_head v (Finset.mem_filter.mp hv).1
  have enough (h : List Bool) (hh : h ∈ heads) (t : List Bool) (ht : t ∈ tails h) :
      weight h t ≤ (wordBand (B+q) (22+q+R) (h++core++t)).card := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hv,paid⟩ := Finset.mem_filter.mp hv
    obtain ⟨tl,ts⟩ := mem_family.mp ht
    have tailStrict := (strict_pass _ _).mpr ts
    have valid := RegistryPooledInputOutput.output_word (finish:= (slope (fixed++v)*low)*slope t)
      (head_safe v hv) (upper.trans_lt paid) lower tailStrict le_rfl
    have first : (fixed++v++core++t).take 6=bits 6 39 := by
      rw [List.append_assoc fixed v core,List.append_assoc fixed (v++core) t]
      rw [←fixed_length,List.take_left,fixed_length]
      exact six_bits.symm
    have band : 22+q+R+g=B+q := by dsimp [R];omega
    rw [←band]
    apply covers_word (by omega) gap _ first valid.1 valid.2
    simp only [List.length_append,fixed_length,(mem_family.mp hv).1,size,tl]
  have lifts := RegistryRowZeroWeightedSplice.lower_bound (m:=22+q+R) (by omega)
    size heads tails weight len enough
  suffices eq : (∑ h ∈ heads, ∑ t ∈ tails h, weight h t) = output R g hi low by
    rw [eq] at lifts
    exact lifts
  unfold heads
  rw [Finset.sum_image (by intro a _ b _ e; exact List.append_cancel_left e)]
  have cover (v : List Bool) : (∑ t ∈ tails (fixed++v), weight (fixed++v) t) =
      tailCount (slope (fixed++v)*low) R g := by
    unfold tails weight
    rw [←tail_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [slope_eq_height t,(mem_family.mp ht).1]
  simp_rw [cover]
  unfold pool
  rw [Finset.sum_filter]
  calc
    _ = ∑ v ∈ F, if hi < height 22 (5+v.count true)
        then tailCount (height 22 (5+v.count true)*low) R g else 0 := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [head_height v hv]
    _ = _ := by
      rw [sum_counts F 16 (fun j => if hi < height 22 (5+j)
        then tailCount (height 22 (5+j)*low) R g else 0)]
      · unfold output
        rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
        apply Finset.sum_congr rfl
        intro j hj
        have equal : (F.filter fun w => w.count true=j) =
            selected headPart 16 (fun k => decide (k=j)) := by
          ext w
          simp only [F,Finset.mem_filter,mem_family,mem_selected,decide_eq_true_eq,and_assoc]
        rw [equal,card_selected]
        change headCount 16 j * _ = _
        by_cases ph : hi < height 22 (5+j) <;> simp [ph]
      · intro v hv
        exact (List.count_le_length (a:=true) (l:=v)).trans_eq (mem_family.mp hv).1

#print axioms covers_core
end CollatzConjecture.RegistryPooledPhysicalOutput
