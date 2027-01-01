import Mathlib
import Collatz.Community.Ledger.B19KeepJointShard
import Collatz.Community.Ledger.Row314JointInteriorCore

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep joint inclusion (stage 7 draft, do not submit
until joint/small/assembly/final land)

Every JointInterior PathData book is a component of the
B19KeepJointShard gate list (same 71 books, same order), so
JointInterior.Donors points are congruent to a joint-shard
receipt gate. Joint component of the Keep superset
inclusion; foot/low/small/images and the Keep case split
are not proved here. Suspect: simp only unfolding
B19KeepJointShard.shardGates + List.mem_append with hg
across 71 PathData cases.
-/

namespace CollatzConjecture.B19KeepJointInclusion

theorem pathData_mem_jointShard
    {rs : List CollatzConjecture.Row314FootInterior.Receipt}
    (h : CollatzConjecture.Row314JointInterior.PathData rs)
    {r : CollatzConjecture.Row314FootInterior.Receipt}
    (hr : r ∈ rs) :
    r ∈ CollatzConjecture.B19KeepJointShard.shardGates := by
  have hflat : CollatzConjecture.B19KeepJointShard.shardGates =
      [CollatzConjecture.Row314JointInterior.b4608_1202,
      CollatzConjecture.Row314JointInterior.b4608_2738,
      CollatzConjecture.Row314JointInterior.b13824_178,
      CollatzConjecture.Row314JointInterior.b13824_10930,
      CollatzConjecture.Row314JointInterior.b13824_12466,
      CollatzConjecture.Row314JointInterior.b13824_11442,
      CollatzConjecture.Row314JointInterior.b13824_12978,
      CollatzConjecture.Row314JointInterior.b13824_4274,
      CollatzConjecture.Row314JointInterior.b13824_8882,
      CollatzConjecture.Row314JointInterior.b41472_18610,
      CollatzConjecture.Row314JointInterior.b41472_9394,
      CollatzConjecture.Row314JointInterior.b41472_23218,
      CollatzConjecture.Row314JointInterior.b41472_37042,
      CollatzConjecture.Row314JointInterior.b41472_1714,
      CollatzConjecture.Row314JointInterior.b41472_15538,
      CollatzConjecture.Row314JointInterior.b41472_17074,
      CollatzConjecture.Row314JointInterior.b41472_7858,
      CollatzConjecture.Row314JointInterior.b41472_21682,
      CollatzConjecture.Row314JointInterior.b41472_35506,
      CollatzConjecture.Row314JointInterior.b41472_28338,
      CollatzConjecture.Row314JointInterior.b41472_16050,
      CollatzConjecture.Row314JointInterior.b41472_29874,
      CollatzConjecture.Row314JointInterior.b41472_6834,
      CollatzConjecture.Row314JointInterior.b41472_3762,
      CollatzConjecture.Row314JointInterior.b41472_17586,
      CollatzConjecture.Row314JointInterior.b41472_22194,
      CollatzConjecture.Row314JointInterior.b41472_13490,
      CollatzConjecture.Row314JointInterior.b41472_41138,
      CollatzConjecture.Row314JointInterior.b124416_46258,
      CollatzConjecture.Row314JointInterior.b124416_73906,
      CollatzConjecture.Row314JointInterior.b124416_115378,
      CollatzConjecture.Row314JointInterior.b124416_6322,
      CollatzConjecture.Row314JointInterior.b124416_89266,
      CollatzConjecture.Row314JointInterior.b124416_20146,
      CollatzConjecture.Row314JointInterior.b124416_103090,
      CollatzConjecture.Row314JointInterior.b124416_33970,
      CollatzConjecture.Row314JointInterior.b124416_44722,
      CollatzConjecture.Row314JointInterior.b124416_86194,
      CollatzConjecture.Row314JointInterior.b124416_113842,
      CollatzConjecture.Row314JointInterior.b124416_42162,
      CollatzConjecture.Row314JointInterior.b124416_60594,
      CollatzConjecture.Row314JointInterior.b124416_32946,
      CollatzConjecture.Row314JointInterior.b124416_9906,
      CollatzConjecture.Row314JointInterior.b124416_51378,
      CollatzConjecture.Row314JointInterior.b124416_23730,
      CollatzConjecture.Row314JointInterior.b124416_65202,
      CollatzConjecture.Row314JointInterior.b124416_106674,
      CollatzConjecture.Row314JointInterior.b124416_37554,
      CollatzConjecture.Row314JointInterior.b124416_79026,
      CollatzConjecture.Row314JointInterior.b124416_20658,
      CollatzConjecture.Row314JointInterior.b124416_103602,
      CollatzConjecture.Row314JointInterior.b124416_75954,
      CollatzConjecture.Row314JointInterior.b124416_31410,
      CollatzConjecture.Row314JointInterior.b124416_114354,
      CollatzConjecture.Row314JointInterior.b124416_8370,
      CollatzConjecture.Row314JointInterior.b124416_49842,
      CollatzConjecture.Row314JointInterior.b124416_77490,
      CollatzConjecture.Row314JointInterior.b124416_27314,
      CollatzConjecture.Row314JointInterior.b41472_100,
      CollatzConjecture.Row314JointInterior.b41472_9316,
      CollatzConjecture.Row314JointInterior.b41472_23140,
      CollatzConjecture.Row314JointInterior.b41472_2404,
      CollatzConjecture.Row314JointInterior.b41472_30052,
      CollatzConjecture.Row314JointInterior.b41472_34660,
      CollatzConjecture.Row314JointInterior.b41472_19684,
      CollatzConjecture.Row314JointInterior.b41472_33508,
      CollatzConjecture.Row314JointInterior.b41472_10468,
      CollatzConjecture.Row314JointInterior.b41472_31204,
      CollatzConjecture.Row314JointInterior.b41472_12772,
      CollatzConjecture.Row314JointInterior.b41472_26596,
      CollatzConjecture.Row314JointInterior.b41472_40420].flatten := rfl
  rw [hflat]
  exact List.mem_flatten.mpr ⟨rs, by cases h <;> repeat' first
      | apply List.mem_cons_self
      | apply List.mem_cons_of_mem, hr⟩

theorem donors_mem_jointShard {b : ℕ}
    (h : CollatzConjecture.Row314JointInterior.Donors b) :
    ∃ r ∈ CollatzConjecture.B19KeepJointShard.shardGates,
      b % r.gate.form.slope
        = r.gate.form.constant % r.gate.form.slope := by
  obtain ⟨rs, hpath, r, hr, hcong⟩ := h
  exact ⟨r, pathData_mem_jointShard hpath hr, hcong⟩

end CollatzConjecture.B19KeepJointInclusion
