import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient

namespace CollatzConjecture.Row314Common13Original
open Row314RunOneSourceOriginalClient (Witness)
open Row314CommonRank (Below)

abbrev sourceIndex (v : ℕ) := 40296 + 65536*v
abbrev tubeIndex (v : ℕ) := 321148848 + 1162261467*sourceIndex v
abbrev issuer (v : ℕ) := 39920627478251314 + 64925062108545024*v
abbrev buyer (v : ℕ) := 82 + 576*(14923 + 16384*tubeIndex v)
def Span (r m : ℕ) : Prop := ∀ n, Witness (issuer (r+m*n))

structure SignedRow where
  ell : ℕ
  u0 : ℕ
  du : ℕ
  first : ℕ
  offset : ℕ
  stride : ℕ
  deriving DecidableEq

def rows : List SignedRow :=
  [⟨29, 770325067, 2147483648, 357321237, 0, 2⟩,
   ⟨30, 3991550539, 4294967296, 1050356718, 3, 4⟩,
   ⟨31, 1844066891, 8589934592, 815743726, 5, 8⟩,
   ⟨32, 6139034187, 17179869184, 117306496, 1, 16⟩,
   ⟨33, 14728968779, 34359738368, 930349348, 25, 32⟩,
   ⟨34, 31908837963, 68719476736, 174609307, 9, 64⟩,
   ⟨35, 66268576331, 137438953472, 377870020, 41, 128⟩,
   ⟨36, 272427006539, 274877906944, 479500376, 105, 256⟩,
   ⟨37, 409865960011, 549755813888, 1111446288, 489, 512⟩,
   ⟨38, 134988053067, 1099511627776, 846288511, 745, 1024⟩,
   ⟨39, 1784255494731, 2199023255552, 132578888, 233, 2048⟩,
   ⟨40, 684743866955, 4398046511104, 356854811, 1257, 4096⟩,
   ⟨41, 7281813633611, 8796093022208, 1050123505, 7401, 8192⟩,
   ⟨42, 2883767122507, 17592186044416, 234496386, 3305, 16384⟩,
   ⟨43, 29272046189131, 35184372088832, 407813559, 11497, 32768⟩,
   ⟨44, 46864232233547, 70368744177664, 494472146, 27881, 65536⟩,
   ⟨45, 11679860144715, 140737488355328, 537801440, 60649, 131072⟩,
   ⟨46, 82048604322379, 281474976710656, 1140596820, 257257, 262144⟩,
   ⟨47, 222786092677707, 562949953421312, 279733043, 126185, 524288⟩,
   ⟨48, 504261069388363, 1125899906842624, 430431888, 388329, 1048576⟩,
   ⟨49, 1067211022809675, 2251799813685248, 1086912044, 1961193, 2097152⟩,
   ⟨50, 4444910743337547, 4503599627370496, 834021388, 3009769, 4194304⟩,
   ⟨51, 2193110929652299, 9007199254740992, 707576061, 5106921, 8388608⟩,
   ⟨52, 15703909811763787, 18014398509481984, 63222663, 912617, 16777216⟩,
   ⟨53, 6696710557022795, 36028797018963968, 903307432, 26078441, 33554432⟩,
   ⟨54, 60739906085468747, 72057594037927936, 742219082, 42855657, 67108864⟩,
   ⟨55, 96768703104432715, 144115188075855872, 80544174, 9301225, 134217728⟩,
   ⟨56, 24711109066504779, 288230376151711744, 330837454, 76410089, 268435456⟩,
   ⟨57, 168826297142360651, 576460752303423488, 1037114827, 479063273, 536870912⟩,
   ⟨58, 1033517425597495883, 1152921504606846976, 227992046, 210627817, 1073741824⟩,
   ⟨59, 457056673294072395, 2305843009213693952, 404561390, 747498729, 2147483648⟩,
   ⟨60, 1609978177900919371, 4611686018427387904, 1073976795, 3968724201, 4294967296⟩,
   ⟨61, 3915821187114613323, 9223372036854775808, 827553764, 6116207849, 8589934592⟩,
   ⟨62, 17750879242396777035, 18446744073709551616, 704342248, 10411175145, 17179869184⟩,
   ⟨63, 8527507205542001227, 36893488147419103232, 642736491, 19001109737, 34359738368⟩,
   ⟨64, 26974251279251552843, 73786976294838206464, 611933612, 36180978921, 68719476736⟩,
   ⟨65, 63867739426670656075, 147573952589676412928, 15401439, 1821240553, 137438953472⟩]

theorem rows_exact : rows.map SignedRow.ell = List.range' 29 37 := by decide +kernel

abbrev Valid (a : SignedRow) :=
  a.u0+a.du*a.first = 14923+16384*tubeIndex a.offset ∧
  a.du = 16384*65536*a.stride ∧ a.stride=2^(a.ell-28)

theorem valid (a : SignedRow) (ha : a ∈ rows) : Valid a := by
  have all : rows.all (fun r => decide (Valid r)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all a ha)

abbrev markedBuyer (a : SignedRow) (n : ℕ) :=
  82+576*(a.u0+a.du*(a.first+1162261467*n))

theorem address (a : SignedRow) (ha : a ∈ rows) (n : ℕ) :
    markedBuyer a n = buyer (a.offset+a.stride*n) := by
  obtain ⟨first,delta,_⟩ := valid a ha
  calc
    markedBuyer a n = 82+576*((a.u0+a.du*a.first)+a.du*(1162261467*n)) := by
      unfold markedBuyer; ring
    _ = buyer (a.offset+a.stride*n) := by
      rw [first,delta]; unfold buyer tubeIndex sourceIndex; ring

theorem original_of_witness (v : ℕ) (grant : Witness (issuer v))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Below Row314CriticalOriginal.old P (buyer v)) :
    ThreeLowPairRank.Q P (buyer v) := by
  apply Row314RunOneSourceOriginalClient.consume (tubeIndex v) _ inv prior
  intro h t atSource marked
  have eqn : t=sourceIndex v := by dsimp [tubeIndex] at marked; omega
  subst t
  have actual : 273737926450+990677827584*sourceIndex v=issuer v := by
    unfold sourceIndex issuer; omega
  rw [actual] at atSource
  apply Row314RunOneSourceOriginalClient.funded_of_witness atSource _ grant
  rw [←actual]
  exact Row314RunOneSourceOriginalClient.selected_stock _

theorem three_children (one : Span 13 243) (two : Span 94 243)
    (three : Span 175 243) : Span 13 81 := by
  intro n
  have xs : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases xs with ht|ht|ht
  · have e : 13+81*n=13+243*(n/3) := by omega
    rw [e]; exact one _
  · have e : 13+81*n=94+243*(n/3) := by omega
    rw [e]; exact two _
  · have e : 13+81*n=175+243*(n/3) := by omega
    rw [e]; exact three _

theorem signed_of_span (a : SignedRow) (ha : a ∈ rows) (n r m : ℕ)
    (span : Span r m) (atPhase : (a.offset+a.stride*n)%m=r)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Below Row314CriticalOriginal.old P (markedBuyer a n)) :
    ThreeLowPairRank.Q P (markedBuyer a n) := by
  rw [address a ha n] at prior ⊢
  apply original_of_witness _ _ inv prior
  let v := a.offset+a.stride*n
  have hv : v = r+m*(v/m) := by
    rw [←atPhase]
    exact (Nat.mod_add_div v m).symm
  change Witness (issuer v)
  exact (congrArg (fun x => Witness (issuer x)) hv).mpr (span (v/m))

#print axioms rows_exact
#print axioms address
#print axioms original_of_witness
#print axioms three_children
#print axioms signed_of_span
end CollatzConjecture.Row314Common13Original
