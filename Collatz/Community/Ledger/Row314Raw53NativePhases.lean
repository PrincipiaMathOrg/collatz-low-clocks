import Collatz.Community.Ledger.Row314SignedCarryBuyer

namespace CollatzConjecture.Row314Raw53NativePhases
open Function
open Row314DirectAffineCoupons (Form val upper)
open Row314RegisteredCarryCharts (Chart source buyer)
open Row314SignedCarryBuyer (Sign Crest)
set_option autoImplicit false
set_option maxHeartbeats 3000000

abbrev Row := ℕ × Form

/-- Run number, followed by the intercept and stride of its guarded issuer in raw coordinates. -/
def rows : List Row := [
  (13, 1, 2),
  (14, 2, 4),
  (15, 4, 8),
  (16, 0, 16),
  (17, 24, 32),
  (18, 8, 64),
  (19, 40, 128),
  (20, 232, 256),
  (21, 104, 512),
  (22, 872, 1024),
  (23, 360, 2048),
  (24, 1384, 4096),
  (25, 3432, 8192),
  (26, 15720, 16384),
  (27, 23912, 32768),
  (28, 7528, 65536),
  (29, 40296, 131072),
  (30, 236904, 262144),
  (31, 367976, 524288),
  (32, 105832, 1048576),
  (33, 1678696, 2097152),
  (34, 630120, 4194304),
  (35, 2727272, 8388608),
  (36, 6921576, 16777216),
  (37, 32087400, 33554432),
  (38, 48864616, 67108864),
  (39, 15310184, 134217728),
  (40, 82419048, 268435456),
  (41, 485072232, 536870912),
  (42, 216636776, 1073741824),
  (43, 753507688, 2147483648),
  (44, 1827249512, 4294967296),
  (45, 3974733160, 8589934592),
  (46, 16859635048, 17179869184),
  (47, 8269700456, 34359738368),
  (48, 25449569640, 68719476736),
  (49, 128528784744, 137438953472),
  (50, 197248261480, 274877906944),
  (51, 334687214952, 549755813888),
  (52, 59809308008, 1099511627776),
  (53, 1709076749672, 2199023255552),
  (54, 2808588377448, 4398046511104),
  (55, 609565121896, 8796093022208),
  (56, 5007611633000, 17592186044416),
  (57, 31395890699624, 35184372088832),
  (58, 13803704655208, 70368744177664),
  (59, 48988076744040, 140737488355328),
  (60, 260094309277032, 281474976710656),
  (61, 400831797632360, 562949953421312),
  (62, 682306774343016, 1125899906842624),
  (63, 1245256727764328, 2251799813685248),
  (64, 2371156634606952, 4503599627370496),
  (65, 119356820921704, 9007199254740992)]

def raw (q : Row) (i : ℕ) : ℕ := val q.2 i

private def checkRow (q : Row) : Bool :=
  if q.1 = 13 then decide (q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 0)
  else if q.1 = 14 then decide (q.2.1 % 4 = 2 ∧ q.2.2 % 4 = 0)
  else if q.1 = 15 then decide (q.2.1 % 8 = 4 ∧ q.2.2 % 8 = 0)
  else decide (q.2.1 % 8 = 0 ∧ q.2.2 % 8 = 0)

private theorem checkedRows : rows.all checkRow = true := by decide +kernel

def options (ell : ℕ) : List (Sign × Sign) :=
  if ell = 13 then [(.plus,.minus),(.minus,.plus)]
  else if ell = 14 then [(.minus,.minus),(.minus,.plus),(.plus,.minus),(.plus,.plus)]
  else if ell = 15 then [(.minus,.minus)]
  else [(.plus,.plus)]

private theorem actual_heads (s : ℕ) :
    shortcutStep^[24] (val source s) = 107049617+387420489*s ∧
    shortcutStep^[24] (9*val source s-1) = 234117510857+847288609443*s := by
  constructor
  · exact Row314AffineWordReplay.sound 24 273737926450 990677827584 107049617 387420489
      (by decide +kernel) s
  · have eq : 9*val source s-1 = 2463641338049+8916100448256*s := by unfold val source; omega
    rw [eq]
    exact Row314AffineWordReplay.sound 24 2463641338049 8916100448256 234117510857 847288609443
      (by decide +kernel) s

private theorem oddCrest (x c : ℕ) (h : (x+1)%4=c) (unit : c=1 ∨ c=3) : Crest x c := by
  refine ⟨0,x+1,by simp,by omega,by simpa using h⟩

private theorem twiceCrest (x c : ℕ) (h : (x+1)%8=2 ∧ c=3 ∨ (x+1)%8=6 ∧ c=1) : Crest x c := by
  refine ⟨1,(x+1)/2,by simp; omega,by omega,by simp; omega⟩

private theorem arbitrary (x : ℕ) : Crest x 1 ∨ Crest x 3 := by
  obtain ⟨e,m,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
  have whole : Odd (3^e*m) := (Odd.pow (by decide)).mul odd
  have unit : 3^e*m%2=1 := Nat.odd_iff.mp whole
  have choice : 3^e*m % 4=1 ∨ 3^e*m % 4=3 := by omega
  rcases choice with left|right
  · exact Or.inl ⟨e,m,fac,Nat.odd_iff.mp odd,left⟩
  · exact Or.inr ⟨e,m,fac,Nat.odd_iff.mp odd,right⟩

/-- On every actual native lift, including zero, one indicated pair licenses the two physical heads. -/
theorem covers (q : Row) (hq : q ∈ rows) (i : ℕ) :
    ∃ z ∈ options q.1, z.1.Admits (shortcutStep^[24] (val source (raw q i))) ∧
      z.2.Admits (shortcutStep^[24] (9*val source (raw q i)-1)) := by
  have hr := List.all_eq_true.mp checkedRows q hq
  rw [(actual_heads _).1,(actual_heads _).2]
  by_cases h13 : q.1=13
  · have h : q.2.1%2=1 ∧ q.2.2%2=0 := by simpa [checkRow,h13] using hr
    have par : raw q i % 2=1 := by simp [raw,val,Nat.add_mod,Nat.mul_mod,h.1,h.2]
    rcases (show raw q i%4=1 ∨ raw q i%4=3 by omega) with e|e
    · exact ⟨(.plus,.minus), by simp [options,h13],
        oddCrest _ _ (by omega) (Or.inr rfl),oddCrest _ _ (by omega) (Or.inl rfl)⟩
    · exact ⟨(.minus,.plus), by simp [options,h13],
        oddCrest _ _ (by omega) (Or.inl rfl),oddCrest _ _ (by omega) (Or.inr rfl)⟩
  by_cases h14 : q.1=14
  · rcases arbitrary (107049617+387420489*raw q i) with l|l <;>
      rcases arbitrary (234117510857+847288609443*raw q i) with u|u
    · exact ⟨(.minus,.minus),by simp [options,h14],l,u⟩
    · exact ⟨(.minus,.plus),by simp [options,h14],l,u⟩
    · exact ⟨(.plus,.minus),by simp [options,h14],l,u⟩
    · exact ⟨(.plus,.plus),by simp [options,h14],l,u⟩
  by_cases h15 : q.1=15
  · have h : q.2.1%8=4 ∧ q.2.2%8=0 := by simpa [checkRow,h13,h14,h15] using hr
    have par : raw q i % 8=4 := by simp [raw,val,Nat.add_mod,Nat.mul_mod,h.1,h.2]
    exact ⟨(.minus,.minus),by simp [options,h15],
      twiceCrest _ _ (Or.inr ⟨by omega,rfl⟩),twiceCrest _ _ (Or.inr ⟨by omega,rfl⟩)⟩
  have h : q.2.1%8=0 ∧ q.2.2%8=0 := by simpa [checkRow,h13,h14,h15] using hr
  have par : raw q i % 8=0 := by simp [raw,val,Nat.add_mod,Nat.mul_mod,h.1,h.2]
  exact ⟨(.plus,.plus),by simp [options,h13,h14,h15],
    twiceCrest _ _ (Or.inl ⟨by omega,rfl⟩),twiceCrest _ _ (Or.inl ⟨by omega,rfl⟩)⟩

private theorem fourCrest (x c : ℕ) (h : (x+1)%16=4*c) (u : c=1 ∨ c=3) : Crest x c := by
  refine ⟨2,(x+1)/4,by norm_num; omega,by omega,by norm_num; omega⟩

/-- The run-14 phase determines one physical port on each native quarter, even
when the other port has arbitrarily high 2-adic valuation. -/
theorem quarter14 (i : ℕ) :
    (i%4=0 → Crest (shortcutStep^[24] (val source (2+4*i))) 1) ∧
    (i%4=1 → Crest (shortcutStep^[24] (9*val source (2+4*i)-1)) 3) ∧
    (i%4=2 → Crest (shortcutStep^[24] (val source (2+4*i))) 3) ∧
    (i%4=3 → Crest (shortcutStep^[24] (9*val source (2+4*i)-1)) 1) := by
  rw [(actual_heads _).1,(actual_heads _).2]
  refine ⟨?_,?_,?_,?_⟩
  · intro h; exact fourCrest _ _ (by omega) (Or.inl rfl)
  · intro h; exact fourCrest _ _ (by omega) (Or.inr rfl)
  · intro h; exact fourCrest _ _ (by omega) (Or.inr rfl)
  · intro h; exact fourCrest _ _ (by omega) (Or.inl rfl)

def accepts (grant actual : Sign) : Prop := grant = .zero ∨ grant = actual

private theorem admits {grant actual : Sign} {x : ℕ} (h : accepts grant actual)
    (hh : actual.Admits x) : grant.Admits x := by
  rcases h with rfl|rfl
  · trivial
  · exact hh

/-- A portfolio can use different original donors on different attainable signs of one native progression. -/
theorem original_native (q : Row) (hq : q ∈ rows) (i : ℕ)
    (paid : ∀ z ∈ options q.1, ∃ (c : Chart) (l u : Sign) (k : ℕ),
      Row314SignedCarryBuyer.check c l u = true ∧ raw q i=c.residue+c.modulus*k ∧
      accepts l z.1 ∧ accepts u z.2)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (raw q i))) :
    ThreeLowPairRank.Q P (buyer (raw q i)) := by
  obtain ⟨z,mem,low,high⟩ := covers q hq i
  obtain ⟨c,l,u,k,check',addr,hl,hu⟩ := paid z mem
  rw [addr] at low high prior ⊢
  exact Row314SignedCarryBuyer.original c l u check' k (admits hl low) (admits hu high) inv prior

#print axioms covers
#print axioms original_native
end CollatzConjecture.Row314Raw53NativePhases
