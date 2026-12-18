import Collatz.Community.Ledger.PureSuccessorSlopeCertificate

namespace CollatzConjecture.PureSuccessorUpper4096
open Function TriplingNineStackedThree MixedLateSquare SuccessorExactEvenGate ExactPureFirstHit
open PureSuccessorSlopeCertificate
open private label positive from Collatz.Community.Ledger.HeightThreeCurrentWallet

set_option exponentiation.threshold 400000
set_option maxRecDepth 180000
set_option maxHeartbeats 22000000

def Paid (t : ℕ) : Prop :=
  ∃ i ≤ exponent t/18, rate*ExactEvenGatePrice.last
    (shortcutStep^[i] (PureExitSandwich.U (grade t)))<ThreeHeightSixRank.W (source t)

def check (t j : ℕ) : Bool :=
  let x:=PureExitSandwich.U (grade t)
  decide (18*(8*j) ≤ exponent t ∧
    3*slope j x*x<(3*(limit rate (4617*source t)+1)-8*j)*2^(8*j))

theorem of_check (t j : ℕ) (h : check t j=true) : Paid t := by
  unfold check at h
  obtain ⟨deadline, amount⟩:=of_decide_eq_true h
  obtain ⟨i,hi,cash⟩:=certify t j amount
  have bound : 8*j ≤ exponent t/18 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<(18:ℕ))).mpr
    rw [Nat.mul_comm (8*j) 18]
    exact deadline
  exact ⟨i,hi.trans bound,cash⟩

theorem upperPay {t : ℕ} {P : ℕ → Prop} (cert : Paid t)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t)) :
    P (9*source t-1) ↔ P 1 := by
  let b:=source t
  let x:=PureExitSandwich.U (grade t)
  obtain ⟨i,_,cash⟩:=cert
  have ex:= (MixedLateMargins.exit (grade t)).2
  change shortcutStep^[exponent t] (9*b-1)=x at ex
  have bp : 0 < b := by unfold b;rw [PureCurrentIndices.shape t];omega
  have yp : 0 < 9*b-1 := by omega
  have xp : 0 < x := by rw [←ex]; exact positive (exponent t) (9*b-1) yp
  have e:=label inv (exponent t) (9*b-1)
  rw [ex] at e
  exact e.trans ((label inv i x).trans (wallet inv below (positive i x xp) cash))

private theorem row4096 : Paid 4096 := by
  obtain ⟨i,hi,cash⟩:=grade4096
  exact ⟨i,hi.trans (by decide +kernel),cash⟩
private theorem row4097 : Paid 4097 := of_check 4097 1720 (by decide +kernel)
private theorem row4098 : Paid 4098 := of_check 4098 1750 (by decide +kernel)
private theorem row4099 : Paid 4099 := of_check 4099 1714 (by decide +kernel)
private theorem row4100 : Paid 4100 := of_check 4100 1710 (by decide +kernel)
private theorem row4101 : Paid 4101 := of_check 4101 1666 (by decide +kernel)
private theorem row4102 : Paid 4102 := of_check 4102 1752 (by decide +kernel)
private theorem row4103 : Paid 4103 := of_check 4103 1782 (by decide +kernel)
private theorem row4104 : Paid 4104 := of_check 4104 1802 (by decide +kernel)
private theorem row4105 : Paid 4105 := of_check 4105 1696 (by decide +kernel)
private theorem row4106 : Paid 4106 := of_check 4106 1718 (by decide +kernel)
private theorem row4107 : Paid 4107 := of_check 4107 1750 (by decide +kernel)
private theorem row4108 : Paid 4108 := of_check 4108 1712 (by decide +kernel)
private theorem row4109 : Paid 4109 := of_check 4109 1728 (by decide +kernel)
private theorem row4110 : Paid 4110 := of_check 4110 1690 (by decide +kernel)
private theorem row4111 : Paid 4111 := of_check 4111 1646 (by decide +kernel)
private theorem row4112 : Paid 4112 := of_check 4112 1680 (by decide +kernel)
private theorem row4113 : Paid 4113 := of_check 4113 1726 (by decide +kernel)
private theorem row4114 : Paid 4114 := of_check 4114 1676 (by decide +kernel)
private theorem row4115 : Paid 4115 := of_check 4115 1640 (by decide +kernel)
private theorem row4116 : Paid 4116 := of_check 4116 1680 (by decide +kernel)
private theorem row4117 : Paid 4117 := of_check 4117 1682 (by decide +kernel)
private theorem row4118 : Paid 4118 := of_check 4118 1736 (by decide +kernel)
private theorem row4119 : Paid 4119 := of_check 4119 1702 (by decide +kernel)
private theorem row4120 : Paid 4120 := of_check 4120 1774 (by decide +kernel)
private theorem row4121 : Paid 4121 := of_check 4121 1626 (by decide +kernel)
private theorem row4122 : Paid 4122 := of_check 4122 1670 (by decide +kernel)
private theorem row4123 : Paid 4123 := of_check 4123 1618 (by decide +kernel)
private theorem row4124 : Paid 4124 := of_check 4124 1748 (by decide +kernel)
private theorem row4125 : Paid 4125 := of_check 4125 1714 (by decide +kernel)
private theorem row4126 : Paid 4126 := of_check 4126 1676 (by decide +kernel)
private theorem row4127 : Paid 4127 := of_check 4127 1646 (by decide +kernel)
private theorem row4128 : Paid 4128 := of_check 4128 1648 (by decide +kernel)
private theorem row4129 : Paid 4129 := of_check 4129 1724 (by decide +kernel)
private theorem row4130 : Paid 4130 := of_check 4130 1696 (by decide +kernel)
private theorem row4131 : Paid 4131 := of_check 4131 1656 (by decide +kernel)
private theorem row4132 : Paid 4132 := of_check 4132 1686 (by decide +kernel)
private theorem row4133 : Paid 4133 := of_check 4133 1644 (by decide +kernel)
private theorem row4134 : Paid 4134 := of_check 4134 1734 (by decide +kernel)
private theorem row4135 : Paid 4135 := of_check 4135 1684 (by decide +kernel)
private theorem row4136 : Paid 4136 := of_check 4136 1642 (by decide +kernel)
private theorem row4137 : Paid 4137 := of_check 4137 1602 (by decide +kernel)
private theorem row4138 : Paid 4138 := of_check 4138 1796 (by decide +kernel)
private theorem row4139 : Paid 4139 := of_check 4139 1760 (by decide +kernel)
private theorem row4140 : Paid 4140 := of_check 4140 1728 (by decide +kernel)
private theorem row4141 : Paid 4141 := of_check 4141 1692 (by decide +kernel)
private theorem row4142 : Paid 4142 := of_check 4142 1730 (by decide +kernel)
private theorem row4143 : Paid 4143 := of_check 4143 1698 (by decide +kernel)
private theorem row4144 : Paid 4144 := of_check 4144 1666 (by decide +kernel)
private theorem row4145 : Paid 4145 := of_check 4145 1628 (by decide +kernel)
private theorem row4146 : Paid 4146 := of_check 4146 1702 (by decide +kernel)
private theorem row4147 : Paid 4147 := of_check 4147 1730 (by decide +kernel)
private theorem row4148 : Paid 4148 := of_check 4148 1688 (by decide +kernel)
private theorem row4149 : Paid 4149 := of_check 4149 1652 (by decide +kernel)
private theorem row4150 : Paid 4150 := of_check 4150 1608 (by decide +kernel)
private theorem row4151 : Paid 4151 := of_check 4151 1726 (by decide +kernel)
private theorem row4152 : Paid 4152 := of_check 4152 1590 (by decide +kernel)
private theorem row4153 : Paid 4153 := of_check 4153 1746 (by decide +kernel)
private theorem row4154 : Paid 4154 := of_check 4154 1712 (by decide +kernel)
private theorem row4155 : Paid 4155 := of_check 4155 1654 (by decide +kernel)
private theorem row4156 : Paid 4156 := of_check 4156 1666 (by decide +kernel)
private theorem row4157 : Paid 4157 := of_check 4157 1692 (by decide +kernel)
private theorem row4158 : Paid 4158 := of_check 4158 1788 (by decide +kernel)
private theorem row4159 : Paid 4159 := of_check 4159 1758 (by decide +kernel)

private theorem group4096 (i : Fin 64) : Paid (4096+i.val) := by
  fin_cases i
  · exact row4096
  · exact row4097
  · exact row4098
  · exact row4099
  · exact row4100
  · exact row4101
  · exact row4102
  · exact row4103
  · exact row4104
  · exact row4105
  · exact row4106
  · exact row4107
  · exact row4108
  · exact row4109
  · exact row4110
  · exact row4111
  · exact row4112
  · exact row4113
  · exact row4114
  · exact row4115
  · exact row4116
  · exact row4117
  · exact row4118
  · exact row4119
  · exact row4120
  · exact row4121
  · exact row4122
  · exact row4123
  · exact row4124
  · exact row4125
  · exact row4126
  · exact row4127
  · exact row4128
  · exact row4129
  · exact row4130
  · exact row4131
  · exact row4132
  · exact row4133
  · exact row4134
  · exact row4135
  · exact row4136
  · exact row4137
  · exact row4138
  · exact row4139
  · exact row4140
  · exact row4141
  · exact row4142
  · exact row4143
  · exact row4144
  · exact row4145
  · exact row4146
  · exact row4147
  · exact row4148
  · exact row4149
  · exact row4150
  · exact row4151
  · exact row4152
  · exact row4153
  · exact row4154
  · exact row4155
  · exact row4156
  · exact row4157
  · exact row4158
  · exact row4159

private theorem row4160 : Paid 4160 := of_check 4160 1712 (by decide +kernel)
private theorem row4161 : Paid 4161 := of_check 4161 1656 (by decide +kernel)
private theorem row4162 : Paid 4162 := of_check 4162 1780 (by decide +kernel)
private theorem row4163 : Paid 4163 := of_check 4163 1812 (by decide +kernel)
private theorem row4164 : Paid 4164 := of_check 4164 1778 (by decide +kernel)
private theorem row4165 : Paid 4165 := of_check 4165 1670 (by decide +kernel)
private theorem row4166 : Paid 4166 := of_check 4166 1642 (by decide +kernel)
private theorem row4167 : Paid 4167 := of_check 4167 1662 (by decide +kernel)
private theorem row4168 : Paid 4168 := of_check 4168 1608 (by decide +kernel)
private theorem row4169 : Paid 4169 := of_check 4169 1762 (by decide +kernel)
private theorem row4170 : Paid 4170 := of_check 4170 1798 (by decide +kernel)
private theorem row4171 : Paid 4171 := of_check 4171 1742 (by decide +kernel)
private theorem row4172 : Paid 4172 := of_check 4172 1652 (by decide +kernel)
private theorem row4173 : Paid 4173 := of_check 4173 1736 (by decide +kernel)
private theorem row4174 : Paid 4174 := of_check 4174 1656 (by decide +kernel)
private theorem row4175 : Paid 4175 := of_check 4175 1700 (by decide +kernel)
private theorem row4176 : Paid 4176 := of_check 4176 1746 (by decide +kernel)
private theorem row4177 : Paid 4177 := of_check 4177 1694 (by decide +kernel)
private theorem row4178 : Paid 4178 := of_check 4178 1678 (by decide +kernel)
private theorem row4179 : Paid 4179 := of_check 4179 1642 (by decide +kernel)
private theorem row4180 : Paid 4180 := of_check 4180 1692 (by decide +kernel)
private theorem row4181 : Paid 4181 := of_check 4181 1774 (by decide +kernel)
private theorem row4182 : Paid 4182 := of_check 4182 1738 (by decide +kernel)
private theorem row4183 : Paid 4183 := of_check 4183 1706 (by decide +kernel)
private theorem row4184 : Paid 4184 := of_check 4184 1670 (by decide +kernel)
private theorem row4185 : Paid 4185 := of_check 4185 1768 (by decide +kernel)
private theorem row4186 : Paid 4186 := of_check 4186 1736 (by decide +kernel)
private theorem row4187 : Paid 4187 := of_check 4187 1738 (by decide +kernel)
private theorem row4188 : Paid 4188 := of_check 4188 1704 (by decide +kernel)
private theorem row4189 : Paid 4189 := of_check 4189 1682 (by decide +kernel)
private theorem row4190 : Paid 4190 := of_check 4190 1650 (by decide +kernel)
private theorem row4191 : Paid 4191 := of_check 4191 1606 (by decide +kernel)
private theorem row4192 : Paid 4192 := of_check 4192 1702 (by decide +kernel)
private theorem row4193 : Paid 4193 := of_check 4193 1760 (by decide +kernel)
private theorem row4194 : Paid 4194 := of_check 4194 1840 (by decide +kernel)
private theorem row4195 : Paid 4195 := of_check 4195 1808 (by decide +kernel)
private theorem row4196 : Paid 4196 := of_check 4196 1766 (by decide +kernel)
private theorem row4197 : Paid 4197 := of_check 4197 1722 (by decide +kernel)
private theorem row4198 : Paid 4198 := of_check 4198 1874 (by decide +kernel)
private theorem row4199 : Paid 4199 := of_check 4199 1834 (by decide +kernel)
private theorem row4200 : Paid 4200 := of_check 4200 1798 (by decide +kernel)
private theorem row4201 : Paid 4201 := of_check 4201 1750 (by decide +kernel)
private theorem row4202 : Paid 4202 := of_check 4202 1774 (by decide +kernel)
private theorem row4203 : Paid 4203 := of_check 4203 1746 (by decide +kernel)
private theorem row4204 : Paid 4204 := of_check 4204 1686 (by decide +kernel)
private theorem row4205 : Paid 4205 := of_check 4205 1756 (by decide +kernel)
private theorem row4206 : Paid 4206 := of_check 4206 1714 (by decide +kernel)
private theorem row4207 : Paid 4207 := of_check 4207 1772 (by decide +kernel)
private theorem row4208 : Paid 4208 := of_check 4208 1812 (by decide +kernel)
private theorem row4209 : Paid 4209 := of_check 4209 1706 (by decide +kernel)
private theorem row4210 : Paid 4210 := of_check 4210 1742 (by decide +kernel)
private theorem row4211 : Paid 4211 := of_check 4211 1690 (by decide +kernel)
private theorem row4212 : Paid 4212 := of_check 4212 1716 (by decide +kernel)
private theorem row4213 : Paid 4213 := of_check 4213 1680 (by decide +kernel)
private theorem row4214 : Paid 4214 := of_check 4214 1802 (by decide +kernel)
private theorem row4215 : Paid 4215 := of_check 4215 1760 (by decide +kernel)
private theorem row4216 : Paid 4216 := of_check 4216 1792 (by decide +kernel)
private theorem row4217 : Paid 4217 := of_check 4217 1716 (by decide +kernel)
private theorem row4218 : Paid 4218 := of_check 4218 1724 (by decide +kernel)
private theorem row4219 : Paid 4219 := of_check 4219 1684 (by decide +kernel)
private theorem row4220 : Paid 4220 := of_check 4220 1708 (by decide +kernel)
private theorem row4221 : Paid 4221 := of_check 4221 1808 (by decide +kernel)
private theorem row4222 : Paid 4222 := of_check 4222 1776 (by decide +kernel)
private theorem row4223 : Paid 4223 := of_check 4223 1708 (by decide +kernel)

private theorem group4160 (i : Fin 64) : Paid (4160+i.val) := by
  fin_cases i
  · exact row4160
  · exact row4161
  · exact row4162
  · exact row4163
  · exact row4164
  · exact row4165
  · exact row4166
  · exact row4167
  · exact row4168
  · exact row4169
  · exact row4170
  · exact row4171
  · exact row4172
  · exact row4173
  · exact row4174
  · exact row4175
  · exact row4176
  · exact row4177
  · exact row4178
  · exact row4179
  · exact row4180
  · exact row4181
  · exact row4182
  · exact row4183
  · exact row4184
  · exact row4185
  · exact row4186
  · exact row4187
  · exact row4188
  · exact row4189
  · exact row4190
  · exact row4191
  · exact row4192
  · exact row4193
  · exact row4194
  · exact row4195
  · exact row4196
  · exact row4197
  · exact row4198
  · exact row4199
  · exact row4200
  · exact row4201
  · exact row4202
  · exact row4203
  · exact row4204
  · exact row4205
  · exact row4206
  · exact row4207
  · exact row4208
  · exact row4209
  · exact row4210
  · exact row4211
  · exact row4212
  · exact row4213
  · exact row4214
  · exact row4215
  · exact row4216
  · exact row4217
  · exact row4218
  · exact row4219
  · exact row4220
  · exact row4221
  · exact row4222
  · exact row4223

theorem certificates (t : ℕ) (lo : 4096 ≤ t) (hi : t<4224) : Paid t := by
  by_cases h : t<4160
  · have h' := group4096 ⟨t-4096,by omega⟩
    change Paid (4096+(t-4096)) at h'
    rwa [Nat.add_sub_of_le (by omega : 4096 ≤ t)] at h'
  have h' := group4160 ⟨t-4160,by omega⟩
  change Paid (4160+(t-4160)) at h'
  rwa [Nat.add_sub_of_le (by omega : 4160≤t)] at h'

#print axioms upperPay
#print axioms certificates
end CollatzConjecture.PureSuccessorUpper4096
