import Collatz.Community.Ledger.AffineCertificates

/-!
# Two rays of the 53-run height-one sheet that meet by clock 400

ChristianKudeba Chat 4's packet C4-rays400 gives, for each low-bit choice `j < 4096`, a residue
`r` and a depth `d` with `r % 4096 = j`. On every one of the 53 original issuer rows `(a, b)`
and every natural `k`, with `i = r + 2^d * k` and

`B = 3030740778559762 + 10968475320188928 * (a + b * i)`,

the shortcut trajectories of `B` and `9 * B - 1` are equal at clock 400. This file proves that
for `j = 0` and `j = 4095`, with the exact `r` and `d` of `rays.txt`
(SHA-256 `686cfa5c19c4a2ecfe6c3e0565d58675d2cbd69f99160acfce145db4da6ea6df`) and the roster of
`CHECKED.json` (SHA-256 `5550cc5b415c4316c1bb212f7e35092447ca165e5d912a4ab322e998214297cf`).

Each row meets at its own clock `h = 20 + (ell - 12) + w`, with `w` the row's depth in
`rays.txt`; one kernel evaluation checks the whole table of a ray, and determinism carries each
meeting to clock 400.
-/
namespace CollatzConjecture.HeightOneRaw53RayPilot
open Function
open AffineCert
set_option autoImplicit false
set_option maxRecDepth 100000

/-- The 53 original issuer rows `(a, b)`, for `ell = 13, ..., 65`. -/
def roster : List (ℕ × ℕ) :=
  [(1,2), (2,4), (4,8), (0,16), (24,32), (8,64), (40,128), (232,256), (104,512), (872,1024),
  (360,2048), (1384,4096), (3432,8192), (15720,16384), (23912,32768), (7528,65536),
  (40296,131072), (236904,262144), (367976,524288), (105832,1048576), (1678696,2097152),
  (630120,4194304), (2727272,8388608), (6921576,16777216), (32087400,33554432),
  (48864616,67108864), (15310184,134217728), (82419048,268435456), (485072232,536870912),
  (216636776,1073741824), (753507688,2147483648), (1827249512,4294967296),
  (3974733160,8589934592), (16859635048,17179869184), (8269700456,34359738368),
  (25449569640,68719476736), (128528784744,137438953472), (197248261480,274877906944),
  (334687214952,549755813888), (59809308008,1099511627776), (1709076749672,2199023255552),
  (2808588377448,4398046511104), (609565121896,8796093022208), (5007611633000,17592186044416),
  (31395890699624,35184372088832), (13803704655208,70368744177664),
  (48988076744040,140737488355328), (260094309277032,281474976710656),
  (400831797632360,562949953421312), (682306774343016,1125899906842624),
  (1245256727764328,2251799813685248), (2371156634606952,4503599627370496),
  (119356820921704,9007199254740992)]

/-- The buyer at the least lift of a ray. -/
def base (r a b : ℕ) : ℕ := 3030740778559762+10968475320188928*(a+b*r)

/-- The stride of the buyer in the lift. -/
def stride (d b : ℕ) : ℕ := 10968475320188928*b*2^d

/-- One row of a ray: the two affine trajectories agree at clock `h ≤ 400`. -/
def RowMeets (r d a b h : ℕ) : Prop :=
  h ≤ 400 ∧ 0 < base r a b ∧
    FastMeet h (base r a b) (stride d b) h (9*base r a b-1) (9*stride d b)

instance (r d a b h : ℕ) : Decidable (RowMeets r d a b h) := by
  unfold RowMeets
  infer_instance

/-- A meeting persists. -/
theorem iterate_le {x y h n : ℕ} (e : shortcutStep^[h] x = shortcutStep^[h] y) (le : h ≤ n) :
    shortcutStep^[n] x = shortcutStep^[n] y := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm h c, iterate_add_apply, iterate_add_apply, e]

theorem RowMeets.at400 {r d a b h : ℕ} (m : RowMeets r d a b h) (k : ℕ) :
    shortcutStep^[400] (3030740778559762+10968475320188928*(a+b*(r+2^d*k))) =
      shortcutStep^[400] (9*(3030740778559762+10968475320188928*(a+b*(r+2^d*k)))-1) := by
  obtain ⟨le, pos, fast⟩ := m
  have triple : TripleMeet h h (base r a b) (stride d b) := ⟨pos, fast.meet⟩
  have shape : 3030740778559762+10968475320188928*(a+b*(r+2^d*k)) =
      base r a b+stride d b*k := by
    unfold base stride
    ring
  rw [shape]
  exact iterate_le (triple.iterate_eq k) le

/-- The finite check of one ray: every row `(a, b, h)` of its table meets. -/
def tableOk (r d : ℕ) (table : List (ℕ × ℕ × ℕ)) : Bool :=
  table.all fun t => decide (RowMeets r d t.1 t.2.1 t.2.2)

/-- A checked table whose rows are the roster gives the meeting at clock 400 on every row and
every lift. -/
theorem ray (r d : ℕ) (table : List (ℕ × ℕ × ℕ)) (ok : tableOk r d table = true)
    (rows : table.map (fun t => (t.1, t.2.1)) = roster) :
    ∀ p ∈ roster, ∀ k : ℕ,
      shortcutStep^[400] (3030740778559762+10968475320188928*(p.1+p.2*(r+2^d*k))) =
        shortcutStep^[400]
          (9*(3030740778559762+10968475320188928*(p.1+p.2*(r+2^d*k)))-1) := by
  intro p hp k
  rw [← rows] at hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
  exact (of_decide_eq_true (List.all_eq_true.mp ok t ht)).at400 k

/-- The roster has 53 rows and its strides are `2, 4, ..., 2^53`, with `a < b` on each. -/
theorem roster_shape : roster.length = 53 ∧
    roster.map Prod.snd = (List.range 53).map (fun i => 2^(i+1)) ∧
    (roster.all fun p => decide (p.1 < p.2)) = true := by
  decide +kernel

/-! ### `j = 0`, depth `356` -/

/-- The residue of `rays.txt` for `j = 0`. -/
def r0 : ℕ :=
  53835526995205398357974621079632043777748607086195741174856889153463552550104689999010003317497109894946816

/-- Rows `(a, b, h)` for `j = 0`. -/
def table0 : List (ℕ × ℕ × ℕ) :=
  [(1,2,114), (2,4,269), (4,8,361), (0,16,346), (24,32,289), (8,64,62), (40,128,68),
  (232,256,190), (104,512,122), (872,1024,217), (360,2048,243), (1384,4096,273),
  (3432,8192,389), (15720,16384,225), (23912,32768,271), (7528,65536,121), (40296,131072,105),
  (236904,262144,182), (367976,524288,220), (105832,1048576,279), (1678696,2097152,122),
  (630120,4194304,91), (2727272,8388608,141), (6921576,16777216,219), (32087400,33554432,153),
  (48864616,67108864,307), (15310184,134217728,337), (82419048,268435456,240),
  (485072232,536870912,271), (216636776,1073741824,255), (753507688,2147483648,358),
  (1827249512,4294967296,293), (3974733160,8589934592,382), (16859635048,17179869184,258),
  (8269700456,34359738368,297), (25449569640,68719476736,196), (128528784744,137438953472,310),
  (197248261480,274877906944,358), (334687214952,549755813888,333),
  (59809308008,1099511627776,356), (1709076749672,2199023255552,324),
  (2808588377448,4398046511104,161), (609565121896,8796093022208,312),
  (5007611633000,17592186044416,174), (31395890699624,35184372088832,388),
  (13803704655208,70368744177664,345), (48988076744040,140737488355328,318),
  (260094309277032,281474976710656,303), (400831797632360,562949953421312,386),
  (682306774343016,1125899906842624,349), (1245256727764328,2251799813685248,302),
  (2371156634606952,4503599627370496,269), (119356820921704,9007199254740992,229)]

theorem r0_low : r0 % 4096 = 0 ∧ r0 < 2^356 := by decide +kernel

theorem table0_ok : tableOk r0 356 table0 = true := by decide +kernel

/-- `j = 0`: on every one of the 53 rows `(a, b)` and every `k`, with `i = r0 + 2^356 * k`
and `B = 3030740778559762 + 10968475320188928 * (a + b * i)`, the trajectories of `B` and
`9 * B - 1` are equal at clock 400. -/
theorem ray_0 : ∀ p ∈ roster, ∀ k : ℕ,
    shortcutStep^[400] (3030740778559762+10968475320188928*(p.1+p.2*(r0+2^356*k))) =
      shortcutStep^[400]
        (9*(3030740778559762+10968475320188928*(p.1+p.2*(r0+2^356*k)))-1) :=
  ray r0 356 table0 table0_ok (by decide +kernel)

/-! ### `j = 4095`, depth `338` -/

/-- The residue of `rays.txt` for `j = 4095`. -/
def r4095 : ℕ :=
  527470819482258396819667829962507879943537499396434666935986334146322067691449782650283171847474438143

/-- Rows `(a, b, h)` for `j = 4095`. -/
def table4095 : List (ℕ × ℕ × ℕ) :=
  [(1,2,223), (2,4,167), (4,8,295), (0,16,74), (24,32,63), (8,64,165), (40,128,327),
  (232,256,52), (104,512,367), (872,1024,86), (360,2048,181), (1384,4096,117), (3432,8192,102),
  (15720,16384,158), (23912,32768,157), (7528,65536,145), (40296,131072,238),
  (236904,262144,84), (367976,524288,222), (105832,1048576,283), (1678696,2097152,340),
  (630120,4194304,178), (2727272,8388608,377), (6921576,16777216,378), (32087400,33554432,118),
  (48864616,67108864,253), (15310184,134217728,162), (82419048,268435456,353),
  (485072232,536870912,132), (216636776,1073741824,282), (753507688,2147483648,259),
  (1827249512,4294967296,263), (3974733160,8589934592,214), (16859635048,17179869184,142),
  (8269700456,34359738368,206), (25449569640,68719476736,171), (128528784744,137438953472,230),
  (197248261480,274877906944,212), (334687214952,549755813888,341),
  (59809308008,1099511627776,276), (1709076749672,2199023255552,181),
  (2808588377448,4398046511104,245), (609565121896,8796093022208,364),
  (5007611633000,17592186044416,217), (31395890699624,35184372088832,206),
  (13803704655208,70368744177664,348), (48988076744040,140737488355328,388),
  (260094309277032,281474976710656,319), (400831797632360,562949953421312,363),
  (682306774343016,1125899906842624,359), (1245256727764328,2251799813685248,328),
  (2371156634606952,4503599627370496,351), (119356820921704,9007199254740992,386)]

theorem r4095_low : r4095 % 4096 = 4095 ∧ r4095 < 2^338 := by decide +kernel

theorem table4095_ok : tableOk r4095 338 table4095 = true := by decide +kernel

/-- `j = 4095`: on every one of the 53 rows `(a, b)` and every `k`, with `i = r4095 + 2^338 * k`
and `B = 3030740778559762 + 10968475320188928 * (a + b * i)`, the trajectories of `B` and
`9 * B - 1` are equal at clock 400. -/
theorem ray_4095 : ∀ p ∈ roster, ∀ k : ℕ,
    shortcutStep^[400] (3030740778559762+10968475320188928*(p.1+p.2*(r4095+2^338*k))) =
      shortcutStep^[400]
        (9*(3030740778559762+10968475320188928*(p.1+p.2*(r4095+2^338*k)))-1) :=
  ray r4095 338 table4095 table4095_ok (by decide +kernel)

#print axioms roster_shape
#print axioms ray
#print axioms r0_low
#print axioms table0_ok
#print axioms ray_0
#print axioms r4095_low
#print axioms table4095_ok
#print axioms ray_4095
end CollatzConjecture.HeightOneRaw53RayPilot
