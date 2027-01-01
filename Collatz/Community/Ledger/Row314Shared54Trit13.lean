import Collatz.Community.Ledger.Row314Shared54Grants13B00
import Collatz.Community.Ledger.Row314Shared54Grants13B01
import Collatz.Community.Ledger.Row314Shared54Grants13B02
import Collatz.Community.Ledger.Row314Shared54Grants13B03
import Collatz.Community.Ledger.Row314Shared54Grants13B04
import Collatz.Community.Ledger.Row314Shared54Grants13B05
import Collatz.Community.Ledger.Row314Shared54Grants13B06
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_13_729 : Span 13 729 := trits (r:=13) (m:=729) grant5507 grant4181 grant4180

theorem part_256_2187 : Span 256 2187 := trits (r:=256) (m:=2187) grant4155 grant4156 grant4154

theorem part_985_6561 : Span 985 6561 := trits (r:=985) (m:=6561) grant4161 grant4159 grant4160

theorem part_985_2187 : Span 985 2187 := trits (r:=985) (m:=2187) part_985_6561 grant4157 grant4158

theorem part_3901_6561 : Span 3901 6561 := trits (r:=3901) (m:=6561) grant4165 grant4163 grant4164

theorem part_1714_2187 : Span 1714 2187 := trits (r:=1714) (m:=2187) grant4162 part_3901_6561 grant4166

theorem part_256_729 : Span 256 729 := trits (r:=256) (m:=729) part_256_2187 part_985_2187 part_1714_2187

theorem part_7060_19683 : Span 7060 19683 := trits (r:=7060) (m:=19683) grant4173 grant4174 grant4175

theorem part_499_6561 : Span 499 6561 := trits (r:=499) (m:=6561) grant4172 part_7060_19683 grant4176

theorem part_499_2187 : Span 499 2187 := trits (r:=499) (m:=2187) part_499_6561 grant4170 grant4171

theorem part_1228_2187 : Span 1228 2187 := trits (r:=1228) (m:=2187) grant4177 grant4178 grant4179

theorem part_1957_2187 : Span 1957 2187 := trits (r:=1957) (m:=2187) grant4169 grant4167 grant4168

theorem part_499_729 : Span 499 729 := trits (r:=499) (m:=729) part_499_2187 part_1228_2187 part_1957_2187

theorem part_13_243 : Span 13 243 := trits (r:=13) (m:=243) part_13_729 part_256_729 part_499_729

theorem part_7384_19683 : Span 7384 19683 := trits (r:=7384) (m:=19683) grant4099 grant4097 grant4098

theorem part_823_6561 : Span 823 6561 := trits (r:=823) (m:=6561) grant4096 part_7384_19683 grant4100

theorem part_5197_19683 : Span 5197 19683 := trits (r:=5197) (m:=19683) grant4104 grant4105 grant4106

theorem part_5197_6561 : Span 5197 6561 := trits (r:=5197) (m:=6561) part_5197_19683 grant4102 grant4103

theorem part_823_2187 : Span 823 2187 := trits (r:=823) (m:=2187) part_823_6561 grant4101 part_5197_6561

theorem part_94_729 : Span 94 729 := trits (r:=94) (m:=729) grant5500 part_823_2187 grant4107

theorem part_2038_2187 : Span 2038 2187 := trits (r:=2038) (m:=2187) grant4095 grant5608 grant4094

theorem part_580_729 : Span 580 729 := trits (r:=580) (m:=729) grant4092 grant4093 part_2038_2187

theorem part_94_243 : Span 94 243 := trits (r:=94) (m:=243) part_94_729 grant4108 part_580_729

theorem part_2362_19683 : Span 2362 19683 := trits (r:=2362) (m:=19683) grant4143 grant4144 grant4142

theorem part_2362_6561 : Span 2362 6561 := trits (r:=2362) (m:=6561) part_2362_19683 grant4140 grant4141

theorem part_17671_19683 : Span 17671 19683 := trits (r:=17671) (m:=19683) grant4134 grant4135 grant4136

theorem part_4549_6561 : Span 4549 6561 := trits (r:=4549) (m:=6561) grant4137 grant4138 part_17671_19683

theorem part_175_2187 : Span 175 2187 := trits (r:=175) (m:=2187) grant4139 part_2362_6561 part_4549_6561

theorem part_9652_19683 : Span 9652 19683 := trits (r:=9652) (m:=19683) grant4151 grant4149 grant4150

theorem part_16213_19683 : Span 16213 19683 := trits (r:=16213) (m:=19683) grant4146 grant4147 grant4145

theorem part_3091_6561 : Span 3091 6561 := trits (r:=3091) (m:=6561) grant4148 part_9652_19683 part_16213_19683

theorem part_904_2187 : Span 904 2187 := trits (r:=904) (m:=2187) grant4153 part_3091_6561 grant4152

theorem part_175_729 : Span 175 729 := trits (r:=175) (m:=729) part_175_2187 part_904_2187 grant4133

theorem part_4792_6561 : Span 4792 6561 := trits (r:=4792) (m:=6561) grant4111 grant4112 grant4113

theorem part_418_2187 : Span 418 2187 := trits (r:=418) (m:=2187) grant4109 grant4110 part_4792_6561

theorem part_3334_6561 : Span 3334 6561 := trits (r:=3334) (m:=6561) grant4117 grant4118 grant4119

theorem part_5521_6561 : Span 5521 6561 := trits (r:=5521) (m:=6561) grant4116 grant4114 grant4115

theorem part_1147_2187 : Span 1147 2187 := trits (r:=1147) (m:=2187) grant5677 part_3334_6561 part_5521_6561

theorem part_14998_19683 : Span 14998 19683 := trits (r:=14998) (m:=19683) grant4130 grant4131 grant4129

theorem part_1876_6561 : Span 1876 6561 := trits (r:=1876) (m:=6561) grant4127 grant4128 part_14998_19683

theorem part_4063_19683 : Span 4063 19683 := trits (r:=4063) (m:=19683) grant4121 grant4122 grant4123

theorem part_4063_6561 : Span 4063 6561 := trits (r:=4063) (m:=6561) part_4063_19683 grant4120 grant5775

theorem part_6250_6561 : Span 6250 6561 := trits (r:=6250) (m:=6561) grant4124 grant4125 grant4126

theorem part_1876_2187 : Span 1876 2187 := trits (r:=1876) (m:=2187) part_1876_6561 part_4063_6561 part_6250_6561

theorem part_418_729 : Span 418 729 := trits (r:=418) (m:=729) part_418_2187 part_1147_2187 part_1876_2187

theorem part_175_243 : Span 175 243 := trits (r:=175) (m:=243) part_175_729 part_418_729 grant4132

theorem part_13_81 : Span 13 81 := trits (r:=13) (m:=81) part_13_243 part_94_243 part_175_243

theorem part_2227_6561 : Span 2227 6561 := trits (r:=2227) (m:=6561) grant4186 grant4184 grant4185

theorem part_10975_19683 : Span 10975 19683 := trits (r:=10975) (m:=19683) grant4189 grant4190 grant4188

theorem part_4414_6561 : Span 4414 6561 := trits (r:=4414) (m:=6561) grant4187 part_10975_19683 grant4191

theorem part_40_2187 : Span 40 2187 := trits (r:=40) (m:=2187) grant4192 part_2227_6561 part_4414_6561

theorem part_2956_6561 : Span 2956 6561 := trits (r:=2956) (m:=6561) grant4193 grant4194 grant4195

theorem part_769_2187 : Span 769 2187 := trits (r:=769) (m:=2187) grant5675 part_2956_6561 grant4196

theorem part_40_729 : Span 40 729 := trits (r:=40) (m:=729) part_40_2187 part_769_2187 grant4183

theorem part_9031_19683 : Span 9031 19683 := trits (r:=9031) (m:=19683) grant4208 grant4206 grant4207

theorem part_2470_6561 : Span 2470 6561 := trits (r:=2470) (m:=6561) grant4205 part_9031_19683 grant4204

theorem part_283_2187 : Span 283 2187 := trits (r:=283) (m:=2187) grant4203 part_2470_6561 grant4209

theorem part_1012_2187 : Span 1012 2187 := trits (r:=1012) (m:=2187) grant4199 grant4197 grant4198

theorem part_1741_2187 : Span 1741 2187 := trits (r:=1741) (m:=2187) grant4200 grant4201 grant4202

theorem part_283_729 : Span 283 729 := trits (r:=283) (m:=729) part_283_2187 part_1012_2187 part_1741_2187

theorem part_40_243 : Span 40 243 := trits (r:=40) (m:=243) part_40_729 part_283_729 grant4182

theorem part_364_6561 : Span 364 6561 := trits (r:=364) (m:=6561) grant4223 grant4224 grant4225

theorem part_364_2187 : Span 364 2187 := trits (r:=364) (m:=2187) part_364_6561 grant4226 grant4227

theorem part_1822_6561 : Span 1822 6561 := trits (r:=1822) (m:=6561) grant4210 grant4211 grant4212

theorem part_4009_19683 : Span 4009 19683 := trits (r:=4009) (m:=19683) grant4218 grant4216 grant4217

theorem part_10570_19683 : Span 10570 19683 := trits (r:=10570) (m:=19683) grant4219 grant4220 grant4221

theorem part_17131_19683 : Span 17131 19683 := trits (r:=17131) (m:=19683) grant4215 grant4213 grant4214

theorem part_4009_6561 : Span 4009 6561 := trits (r:=4009) (m:=6561) part_4009_19683 part_10570_19683 part_17131_19683

theorem part_1822_2187 : Span 1822 2187 := trits (r:=1822) (m:=2187) part_1822_6561 part_4009_6561 grant4222

theorem part_364_729 : Span 364 729 := trits (r:=364) (m:=729) part_364_2187 grant4228 part_1822_2187

theorem part_7897_19683 : Span 7897 19683 := trits (r:=7897) (m:=19683) grant4233 grant4231 grant4232

theorem part_1336_6561 : Span 1336 6561 := trits (r:=1336) (m:=6561) grant4230 part_7897_19683 grant4229

theorem part_3523_6561 : Span 3523 6561 := trits (r:=3523) (m:=6561) grant4236 grant4234 grant4235

theorem part_1336_2187 : Span 1336 2187 := trits (r:=1336) (m:=2187) part_1336_6561 part_3523_6561 grant4237

theorem part_4252_19683 : Span 4252 19683 := trits (r:=4252) (m:=19683) grant4248 grant4246 grant4247

theorem part_4252_6561 : Span 4252 6561 := trits (r:=4252) (m:=6561) part_4252_19683 grant4249 grant4250

theorem part_6439_19683 : Span 6439 19683 := trits (r:=6439) (m:=19683) grant4242 grant4243 grant4244

theorem part_13000_19683 : Span 13000 19683 := trits (r:=13000) (m:=19683) grant4240 grant4238 grant4239

theorem part_6439_6561 : Span 6439 6561 := trits (r:=6439) (m:=6561) part_6439_19683 part_13000_19683 grant4241

theorem part_2065_2187 : Span 2065 2187 := trits (r:=2065) (m:=2187) grant4245 part_4252_6561 part_6439_6561

theorem part_607_729 : Span 607 729 := trits (r:=607) (m:=729) grant4251 part_1336_2187 part_2065_2187

theorem part_121_243 : Span 121 243 := trits (r:=121) (m:=243) grant4252 part_364_729 part_607_729

theorem part_3604_6561 : Span 3604 6561 := trits (r:=3604) (m:=6561) grant4257 grant4256 grant5804

theorem part_1417_2187 : Span 1417 2187 := trits (r:=1417) (m:=2187) grant4259 part_3604_6561 grant4258

theorem part_688_729 : Span 688 729 := trits (r:=688) (m:=729) grant4255 part_1417_2187 grant4260

theorem part_202_243 : Span 202 243 := trits (r:=202) (m:=243) grant4253 grant4254 part_688_729

theorem part_40_81 : Span 40 81 := trits (r:=40) (m:=81) part_40_243 part_121_243 part_202_243

theorem part_2740_19683 : Span 2740 19683 := trits (r:=2740) (m:=19683) grant4081 grant4079 grant4080

theorem part_9301_19683 : Span 9301 19683 := trits (r:=9301) (m:=19683) grant4082 grant4083 grant4084

theorem part_2740_6561 : Span 2740 6561 := trits (r:=2740) (m:=6561) part_2740_19683 part_9301_19683 grant5772

theorem part_553_2187 : Span 553 2187 := trits (r:=553) (m:=2187) grant4085 part_2740_6561 grant5637

theorem part_6385_6561 : Span 6385 6561 := trits (r:=6385) (m:=6561) grant5756 grant4088 grant4087

theorem part_2011_2187 : Span 2011 2187 := trits (r:=2011) (m:=2187) grant4089 grant4090 part_6385_6561

theorem part_553_729 : Span 553 729 := trits (r:=553) (m:=729) part_553_2187 grant4086 part_2011_2187

theorem part_67_243 : Span 67 243 := trits (r:=67) (m:=243) grant4091 grant4078 part_553_729

theorem part_391_2187 : Span 391 2187 := trits (r:=391) (m:=2187) grant4029 grant4030 grant4031

theorem part_391_729 : Span 391 729 := trits (r:=391) (m:=729) part_391_2187 grant4032 grant4033

theorem part_634_2187 : Span 634 2187 := trits (r:=634) (m:=2187) grant4026 grant4027 grant4025

theorem part_5737_6561 : Span 5737 6561 := trits (r:=5737) (m:=6561) grant4019 grant4017 grant4018

theorem part_1363_2187 : Span 1363 2187 := trits (r:=1363) (m:=2187) grant4015 grant4016 part_5737_6561

theorem part_2092_6561 : Span 2092 6561 := trits (r:=2092) (m:=6561) grant4022 grant4023 grant4021

theorem part_2092_2187 : Span 2092 2187 := trits (r:=2092) (m:=2187) part_2092_6561 grant4024 grant4020

theorem part_634_729 : Span 634 729 := trits (r:=634) (m:=729) part_634_2187 part_1363_2187 part_2092_2187

theorem part_148_243 : Span 148 243 := trits (r:=148) (m:=243) grant4028 part_391_729 part_634_729

theorem part_1687_2187 : Span 1687 2187 := trits (r:=1687) (m:=2187) grant4075 grant4076 grant4077

theorem part_229_729 : Span 229 729 := trits (r:=229) (m:=729) grant4073 grant4074 part_1687_2187

theorem part_472_6561 : Span 472 6561 := trits (r:=472) (m:=6561) grant4068 grant4069 grant4067

theorem part_2659_6561 : Span 2659 6561 := trits (r:=2659) (m:=6561) grant4060 grant5809 grant4061

theorem part_17968_19683 : Span 17968 19683 := trits (r:=17968) (m:=19683) grant4063 grant4064 grant4062

theorem part_4846_6561 : Span 4846 6561 := trits (r:=4846) (m:=6561) grant4065 grant4066 part_17968_19683

theorem part_472_2187 : Span 472 2187 := trits (r:=472) (m:=2187) part_472_6561 part_2659_6561 part_4846_6561

theorem part_1201_6561 : Span 1201 6561 := trits (r:=1201) (m:=6561) grant5840 grant4041 grant5865

theorem part_12136_19683 : Span 12136 19683 := trits (r:=12136) (m:=19683) grant4037 grant4035 grant4036

theorem part_18697_19683 : Span 18697 19683 := trits (r:=18697) (m:=19683) grant4038 grant4039 grant4040

theorem part_5575_6561 : Span 5575 6561 := trits (r:=5575) (m:=6561) grant4034 part_12136_19683 part_18697_19683

theorem part_1201_2187 : Span 1201 2187 := trits (r:=1201) (m:=2187) part_1201_6561 grant4042 part_5575_6561

theorem part_1930_19683 : Span 1930 19683 := trits (r:=1930) (m:=19683) grant4054 grant4055 grant4056

theorem part_8491_19683 : Span 8491 19683 := trits (r:=8491) (m:=19683) grant4058 grant4059 grant4057

theorem part_15052_19683 : Span 15052 19683 := trits (r:=15052) (m:=19683) grant4051 grant4052 grant4053

theorem part_1930_6561 : Span 1930 6561 := trits (r:=1930) (m:=6561) part_1930_19683 part_8491_19683 part_15052_19683

theorem part_4117_19683 : Span 4117 19683 := trits (r:=4117) (m:=19683) grant4045 grant4043 grant4044

theorem part_17239_19683 : Span 17239 19683 := trits (r:=17239) (m:=19683) grant4048 grant4049 grant4047

theorem part_4117_6561 : Span 4117 6561 := trits (r:=4117) (m:=6561) part_4117_19683 grant4046 part_17239_19683

theorem part_1930_2187 : Span 1930 2187 := trits (r:=1930) (m:=2187) part_1930_6561 part_4117_6561 grant4050

theorem part_472_729 : Span 472 729 := trits (r:=472) (m:=729) part_472_2187 part_1201_2187 part_1930_2187

theorem part_715_729 : Span 715 729 := trits (r:=715) (m:=729) grant4070 grant4071 grant4072

theorem part_229_243 : Span 229 243 := trits (r:=229) (m:=243) part_229_729 part_472_729 part_715_729

theorem part_67_81 : Span 67 81 := trits (r:=67) (m:=81) part_67_243 part_148_243 part_229_243

theorem part_13_27 : Span 13 27 := trits (r:=13) (m:=27) part_13_81 part_40_81 part_67_81

end CollatzConjecture.Row314Shared54Coupons
