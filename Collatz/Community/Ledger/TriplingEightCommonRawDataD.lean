import Collatz.Community.Ledger.TriplingEightCommonPackedCover
namespace CollatzConjecture.TriplingEightCommonIntervalData
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open TriplingGatesKernel (NCover gSafe)
noncomputable def tn1844 : NCover := tree 0x58114c107e5004ac005c049c048d550113010f010b4041d003bc005c03ac010300ff00fb4045c011f0017011b5003bc005c03ad00f3003bc005c03ac03dd5500f3003bc005c03ac00ef001700eb00f750047c005c046c045d8108d4044c043c042d010b4044c043d4010300ff00fb003bc005c03ac041d004ac005c049c048d4048c012b00170127500f75003bc005c03ac03cc00ef001700eb55003bc005c03ac010300ff00fb01075010f0113010b4011f0017011b01170063
theorem cn1844 : gSafe mask 38 38 tn1844 7515 41472=true := by decide +kernel
noncomputable def tn1845 : NCover := tree 0x154012d004700434013d901ef5007fc005c005d407ec07dc07cd0133c005c005c04db04d704d3041f045300536041f0453900e7500df00db00e3500e34036c037c039e4039d4037c036c038d4038d00db00df00e704230057
theorem cn1845 : gSafe mask 38 38 tn1845 28251 41472=true := by decide +kernel
noncomputable def tn1846 : NCover := tree 0x15955003bc005c03ac03cc00ef001700eb00f754042d0113010f4041d003bc005c03ac010300ff00fb4011f0017011b01174048c012b0017012703fb80fdc03f30017001780f9c0f5c0fac018d4015ea03e703eb00fbc005c004c03f30017001703f703fb500e34037c036c039d500430047004b50053a80fac03ef0017001303e700fcc005c005c0fdc0fed50136c135c134c04cf00170017401ff00170017501f701fb01f301ef004f
theorem cn1846 : gSafe mask 38 38 tn1846 14427 20736=true := by decide +kernel
noncomputable def tn1847 : NCover := tree 0x6006b006b006b
theorem cn1847 : gSafe mask 38 38 tn1847 4059 6912=true := by decide +kernel
noncomputable def tn1849 : NCover := tree 0x65001f80efe03bf80efe03bf03bf03c303bf03bf03bf603bf03bfa03bf03bf603bf03bf03c3002303bf03bfa03bf03bfa03c303bf03bf03bf03bf03bf03bf80fee03f700fcc005c005e00fbc005c004c0fac0f9e03e303df03db58114c107e0252c005d644d602e59170423580f001f6041f8044f001700130113c005c004c044f001700130113c005c004d90112c10bc10ad504470110c10fc10ec10dc0433042f042b9602d643e5917580f0423041f0023
theorem cn1849 : gSafe mask 38 38 tn1849 2331 6912=true := by decide +kernel
noncomputable def tn1852 : NCover := tree 0x1a03bf03bfa03bf03c303bf03bf03bf03bf03bf
theorem cn1852 : gSafe mask 38 38 tn1852 5787 41472=true := by decide +kernel
noncomputable def tn1853 : NCover := tree 0x5590050c005c04fc04ec0fed0050c005c04fc04ee4013700170133012f404bc01370017013303fb003b400ad0037400ce5040300adc005c0ffd4101d040b040f4106c04170017041354106c04170017041394103c102c101c03f30017001703f74100c02b7001703ff03fb
theorem cn1853 : gSafe mask 38 38 tn1853 19611 41472=true := by decide +kernel
noncomputable def tn1854 : NCover := tree 0x5400ad400ce54041700170413041b4101d040f040b4100c02b7001703ff9402b7001703ff04035731d041b0105c005c104d5041b0105c005c104d731d00adc005c0ffc100d8108d00adc005c0ffc100d040300adc005c0ffe50105c005c104c106d731c108d4106c0417001704135cc78115c107c107c00dd800ec00ee041f003b003b8107d404bc013700170133404ec01430017013f9401430017013f013b4013700170133012f9404bc013700170133404ec01430017013f50050c005c04fc04ed012f004dc005c04cc108d404ec01430017013f404bc013700170133
theorem cn1854 : gSafe mask 38 38 tn1854 33435 41472=true := by decide +kernel
noncomputable def tn1855 : NCover := tree 0x6003f003f003f
theorem cn1855 : gSafe mask 38 38 tn1855 12699 13824=true := by decide +kernel
noncomputable def tn1857 : NCover := tree 0x6006f006f006f
theorem cn1857 : gSafe mask 38 38 tn1857 1467 3456=true := by decide +kernel
noncomputable def tn1859 : NCover := tree 0x680efc0efe03bf4026c0efc0efc0efe80efc0efc03c70017022703bf03bf
theorem cn1859 : gSafe mask 38 38 tn1859 3195 10368=true := by decide +kernel
noncomputable def tn1860 : NCover := tree 0x14026d680f6e154ec005c005d00bb5540b9c0b8c0b7d02fb40bdd02eb00bcc005c0bbd402d302cf02cb402d70017022702db02c700b71516c005c005d71ac0fee80f9c03ef0017001303eb03f700fcc005c005d00bf6859d700175c6703db1675c005d718d604d72bc033d009f00a3
theorem cn1860 : gSafe mask 38 38 tn1860 6651 10368=true := by decide +kernel
noncomputable def tn1861 : NCover := tree 0x55402fe9602d642d729c107d729e5ca7041f9729d602e580f5ca304234028e009fa009f009f0423009f009f009f009b
theorem cn1861 : gSafe mask 38 38 tn1861 10107 10368=true := by decide +kernel
noncomputable def tn1863 : NCover := tree 0x5801bc01bc01bda0207c005c206e0207c005c206c081f0017081b0207c005c206c081f0017081b50082c005c081c028d81e1e0787078781e0c1e1c1e0c1e1e077f077fa077f07830783077f077fa0514c005c005c081f0017081b0207c005c206e084f8085300170227084f084f0212c005c206e8084b0017081b0207c005c206c084b0017081b0212c005c206c084b0017081ba009b009b009b009b009b
theorem cn1863 : gSafe mask 38 38 tn1863 123 1728=true := by decide +kernel
noncomputable def tn1866 : NCover := tree 0x6006b006b006b
theorem cn1866 : gSafe mask 38 38 tn1866 987 6912=true := by decide +kernel
noncomputable def tn1868 : NCover := tree 0x19407ef07eb00fb01f9c1f8c03ec018d0063407ef07eb00fb01f9c1f8c03ec07e707e300fb
theorem cn1868 : gSafe mask 38 38 tn1868 4443 13824=true := by decide +kernel
noncomputable def tn1871 : NCover := tree 0x15004f550136c135c134c04cf001700175407ec07dc07cc01ff0017001701ef0053500470043004b
theorem cn1871 : gSafe mask 38 38 tn1871 11355 82944=true := by decide +kernel
noncomputable def tn1872 : NCover := tree 0x1a081381e0c1e0c204e078308130783a901fdc005c0edd004b0200c005c1ffd40803001707ff004b01fdc005c0edc203c080b001703b7901fdc005c0edd0200c005c1ffc012e0807407f7001703b74012c0803001707ff50200c005c1ffc012c07f7001703b701f0c005c005d500470043004b01fdc005c0ede901fdc005c0edd4010c011c012e07fb07fb81fec1fec1fed01fdc005c0edd004b4010c011d500430047004b01fdc005c0ede07af07af81ebc1ebc1ebe07f381fcc1fce07f307f307f307f3
theorem cn1872 : gSafe mask 38 38 tn1872 39003 82944=true := by decide +kernel
noncomputable def tn1873 : NCover := tree 0x1a08278209c209c082b0017001708275004b4011c010d4014d01ef5407cd01f701fb007fc005c005d0136c135c134c04cf00170017004f8208c208e082308230823
theorem cn1873 : gSafe mask 38 38 tn1873 66651 82944=true := by decide +kernel
noncomputable def tn1874 : NCover := tree 0x64015e8205c205c205c205d4038d00db00df00e768205c205c205c083f000b083b081700570817
theorem cn1874 : gSafe mask 38 38 tn1874 25179 27648=true := by decide +kernel
noncomputable def tn1879 : NCover := tree 0x681e0c1e0c1e2e078b07830783078b
theorem cn1879 : gSafe mask 38 38 tn1879 2715 124416=true := by decide +kernel
noncomputable def tn1881 : NCover := tree 0x6807930017078f01e4c005c1e3e079f079f81e8c1e7c1e7e01e4c005c1e3c07930017078f807930017078f079b01e5c005c1e3c07930017078f
theorem cn1881 : gSafe mask 38 38 tn1881 44187 373248=true := by decide +kernel
noncomputable def tn1882 : NCover := tree 0x1a01e9c005c1e3c07a70017078f01e9c005c1e3e07af07af01eac005c1e3c07a70017078f
theorem cn1882 : gSafe mask 38 38 tn1882 168603 373248=true := by decide +kernel
noncomputable def tn1883 : NCover := tree 0x6a5407bf001707bb068307b7400ad003707b3a07cb07cf07cb07c75002b400dc1ecd407bf001707bb068307b7507b7407bf001707bb0683507b30037002b5002b41ecc00dd41a0c07bf001707bb07b701f0c005c005d5003707b3002b5068301efc005c1eec1ede507b741a0c07bf001707bb400ad07b30037541ecc00dc00ad07b7407bf001707bb06835407bf001707bb068307b75003707b3002b
theorem cn1883 : gSafe mask 38 38 tn1883 293019 373248=true := by decide +kernel
noncomputable def tn1884 : NCover := tree 0x1a5002b41ecc00dd07b7407bf001707bb0683a01f6c005c005e01f5c005c1e3c07d70017078f01f5c005c1e3d41edd01efc005c1eec1a0d41ecc00dc00ad400ad07b300375068301efc005c1eec1edd41edd01efc005c1eec1a0d002b400dc1ecd5003707b3002b5068301efc005c1eec1ede07d307d307d3541ecc00dc00ad07b7407bf001707bb0683
theorem cn1884 : gSafe mask 38 38 tn1884 85659 124416=true := by decide +kernel
noncomputable def tn1885 : NCover := tree 0x56a41a0d067f067b5067b067f068341a0d067b067f8571b001700175aeb5067b067f06830514c005c005d419ec19fc1a0e084308430843a07b707b707b707b707b7507b30037002b
theorem cn1885 : gSafe mask 38 38 tn1885 16539 41472=true := by decide +kernel
noncomputable def tn1886 : NCover := tree 0x6820cc20ce083308330833507b75067f067b0683507b30037002b8082f0017078f020bc005c1e3c082f0017078f
theorem cn1886 : gSafe mask 38 38 tn1886 30363 41472=true := by decide +kernel
noncomputable def tn1887 : NCover := tree 0x6003f003f003f
theorem cn1887 : gSafe mask 38 38 tn1887 9627 13824=true := by decide +kernel
noncomputable def tn1888 : NCover := tree 0x181f7d4007e07df07dfa078307df07df07df07df5002381f7e07df81e0c1f7c1f7c1f7c1f7e07df81f7e07df07df078307df07df5a07df07df07df07df07df607df07df81f7c1f7c1f7c008d001fa07df07df07df07df07df
theorem cn1888 : gSafe mask 38 38 tn1888 6171 6912=true := by decide +kernel
noncomputable def tn1889 : NCover := tree 0x6046304630463
theorem cn1889 : gSafe mask 38 38 tn1889 555 864=true := by decide +kernel
noncomputable def tn1891 : NCover := tree 0x154de9e10db37a337a36379f10db379f379b1963
theorem cn1891 : gSafe mask 38 38 tn1891 3967 20736=true := by decide +kernel
noncomputable def tn1892 : NCover := tree 0x1558debcdefcdebd8debcdefcdebe37af37af37bf637bf37af37af637af37af37bf637bf37af37af8debcdefcdebc652d4994d637af37bb37af8debcdebcdeed8deecdebcdebe37af37bb37af637af37af4995cdedd58deccdebcdebc999e37af8debe37af8debcdebe37af8debcdebe0c5f37af37af37af37af37af37af637af37af37ab1a17
theorem cn1892 : gSafe mask 38 38 tn1892 14335 20736=true := by decide +kernel
noncomputable def tn1896 : NCover := tree 0x594df4d37d726474990c37cf001737cbaa062f37c7062f062f062f062f062f062f818bc18be10db062f062f54991cdf5cdf4d0df3c005cdf2c990d94df9d264b37e34df7cdf6c436d537e3264b37e74df6cdf7e8df0e37c337c38df0cdf0e37c38df0cdf0e37c30c5f37c337c337c337c337c3
theorem cn1896 : gSafe mask 38 38 tn1896 9151 82944=true := by decide +kernel
noncomputable def tn1898 : NCover := tree 0x58dfae37eb37eb8dfacdfae8dfacdfae8dfacdfac317cdfacdfacdfacdfacdfae37eb37eba37eb8dfacdfae8dfacdfae0c5f37eb37eb37eb37eb37eb37eb37eb
theorem cn1898 : gSafe mask 38 38 tn1898 50623 165888=true := by decide +kernel
noncomputable def tn1901 : NCover := tree 0x1a8436c18bc18bc18bc18bc18be062f818bc18be37c7062f062f062f
theorem cn1901 : gSafe mask 38 38 tn1901 133567 995328=true := by decide +kernel
noncomputable def tn1902 : NCover := tree 0x1550e04c005ce03ce02d38074e00cdffc37fb37f737f337ef
theorem cn1902 : gSafe mask 38 38 tn1902 465343 995328=true := by decide +kernel
noncomputable def tn1904 : NCover := tree 0x14dfbd0dfecdfdcdfcd438130017380f380b5380337ff3807
theorem cn1904 : gSafe mask 38 38 tn1904 797119 2985984=true := by decide +kernel
noncomputable def tn1905 : NCover := tree 0x194e06d4e02c38130017380f5380337ff380737ef4dfbd0dfecdfdcdfcd4e01d37ff38034e02c38130017380fa554dffce00ce01d0e04c005ce03ce02c37fb37f737f337ef4dfbd5380b0e04c005ce03d4e00cdffce01c37fb37f737f350dfecdfdcdfcd4e01d37ff38034e02c38130017380f37ef83817001700170e05c005c005c38170017001750dfecdfdcdfcd4e01d37ff3803438130017380f380b37ef
theorem cn1905 : gSafe mask 38 38 tn1905 1792447 2985984=true := by decide +kernel
noncomputable def tn1906 : NCover := tree 0x64dfbd0dfecdfdcdfcd438130017380f380b4e01d37ff380350d31c005c005c37fb37f737f337ef937ef4e06d5380337ff38074e02c38130017380fa8e07ce09ce07ce07ce07e381f8e07c317ce07ce07e381f381f8e07e381f381f3823381f4dfbd33f3381b
theorem cn1906 : gSafe mask 38 38 tn1906 2787775 2985984=true := by decide +kernel
noncomputable def tn1907 : NCover := tree 0x654e12d38473843383f4e0ad383b4e13c382f0017001710db94e0fd4e10ce11ce12d382b50e0bc005c005ce13ce0ee38535383f538433847384b5383b4e13c382f00170017382b0d31c005c005d5384b4e11ce10ce0fd4e0ed0e0dc000ce0cc382f00170017382b
theorem cn1907 : gSafe mask 38 38 tn1907 299455 331776=true := by decide +kernel
noncomputable def tn1908 : NCover := tree 0x154e16e385b8e16e385b8e16e385b385b8e16ce16e0c5f385b385b385b385b385b385b58e16e8e16ea385b8e16ce16c317ce16ce16ce16ce16ce16ce16ce16ce16ce16e385b385b8e16e385b385b8e16e385b8e16ce16e0c5f385b385b385b385b385b47cce385b8e16ce16e385b8e16ce16ea0c5f385b385b385b385b385b385b385b385b51c031c073857
theorem cn1908 : gSafe mask 38 38 tn1908 29887 41472=true := by decide +kernel
noncomputable def tn1909 : NCover := tree 0x11967
theorem cn1909 : gSafe mask 38 38 tn1909 19519 20736=true := by decide +kernel
noncomputable def tn1910 : NCover := tree 0x10463
theorem cn1910 : gSafe mask 38 38 tn1910 331 864=true := by decide +kernel
noncomputable def tn1912 : NCover := tree 0x16006f006f006f9009b8026b001702270d2b009ac005c089d8026b00170227a0d270d1f0d1f009ac005c089c347e009ac005c089c026b00170227009ac005c089c026e009ac005c089e009ac005c089e009ac005c089c026b001702274026c0bb30c970bab009ac005c089c026b00170227
theorem cn1912 : gSafe mask 38 38 tn1912 763 1728=true := by decide +kernel
noncomputable def tn1916 : NCover := tree 0x1401ac0cff001703b7
theorem cn1916 : gSafe mask 38 38 tn1916 1627 31104=true := by decide +kernel
noncomputable def tn1919 : NCover := tree 0x40d0300170013
theorem cn1919 : gSafe mask 38 38 tn1919 17179 186624=true := by decide +kernel
noncomputable def tn1922 : NCover := tree 0x6654ff953bd53dd001f55cd755cdb542b5cd31661d5d0d538d53cd72dd508d4007d55cd35736d0dcb0374c005c373d735c5987574354e35cb7
theorem cn1922 : gSafe mask 38 38 tn1922 266011 559872=true := by decide +kernel
noncomputable def tn1923 : NCover := tree 0x1541b
theorem cn1923 : gSafe mask 38 38 tn1923 452635 559872=true := by decide +kernel
noncomputable def tn1924 : NCover := tree 0x10d0b
theorem cn1924 : gSafe mask 38 38 tn1924 141595 186624=true := by decide +kernel
noncomputable def tn1925 : NCover := tree 0x1400fe0340c005c004e90ddbc000d53ad41a0c587f572f5cbf5ccf5cc34376f000354eb5733d0683161fd5cbd72fe541a0c587f572f5cbf5ccf0ddbc000d539d509e54ff953ed5733d161fd5cbd72fc1a0c376f000354e754ef54f3541f0d0b
theorem cn1925 : gSafe mask 38 38 tn1925 48283 62208=true := by decide +kernel
noncomputable def tn1926 : NCover := tree 0x1803af00170013a0d170d1b0d1700ebc005c004c345e803af0017001300ebc005c004c03af0017001300ebc005c004e0d1300ebc005c004c03af00170013
theorem cn1926 : gSafe mask 38 38 tn1926 6811 15552=true := by decide +kernel
noncomputable def tn1927 : NCover := tree 0x68347c347c348e0d1f0d230d1f0d1f
theorem cn1927 : gSafe mask 38 38 tn1927 11995 15552=true := by decide +kernel
noncomputable def tn1929 : NCover := tree 0x65654336c013c336d0cd700578331e0cc70cc78331c331d5004f0cdb0cdb4015c335c331e0cc70cc70cc70cc7006b4331d003fa8331c334c331c331c331c333e0cc70cc70cc780cc300170013a032bc005c004c0caf0017001380cbf001700130cbb40cb700170cb30328c005c004c0ca300170013032bc005c004e0328c005c004e0328c005c004c32ac0ca7001700130328c005c004e0c9b8327c326c326e0c9f0c9b0c9b
theorem cn1929 : gSafe mask 38 38 tn1929 3355 15552=true := by decide +kernel
noncomputable def tn1930 : NCover := tree 0x18037f00170013a0ce7033ac005c004e0cef0ce780ceb001700130ce70ce700dfc005c004c338e00dfc005c004e00dfc005c004e0cdf00dfc005c004c037f0017001300dfc005c004c037f00170013
theorem cn1930 : gSafe mask 38 38 tn1930 8539 15552=true := by decide +kernel
noncomputable def tn1931 : NCover := tree 0x180cf70017001380cf700170013033dc005c004c33ee033dc005c004c0cf7001700130cf3
theorem cn1931 : gSafe mask 38 38 tn1931 13723 15552=true := by decide +kernel
noncomputable def tn1933 : NCover := tree 0x5550123004ac005c049e0d2b834ec34dc34cc34bc018d6834ae0d2b0cd70d2b0cd70cd70cd700575004f4014c319ea0d2b0d2b0cdb0cdb0d2b0cdb0cdb006b
theorem cn1933 : gSafe mask 38 38 tn1933 5083 10368=true := by decide +kernel
noncomputable def tn1938 : NCover := tree 0x55435ed5035dc005c35ce0d6f0d6b0d2b0d67024ac005c358d0d5f0356c005c355d0d5360d4f0d2b0d4f4352c351c0d4300170d3f
theorem cn1938 : gSafe mask 38 38 tn1938 10267 165888=true := by decide +kernel
noncomputable def tn1942 : NCover := tree 0x655436cc36cd0d8b50371c10bc370d436cc36cd0d930d970d8f436fc36cd5834dc36dc36ce0d9b0d9b0daf4367c368c0d0c35fe435fd40d0d4368c367e0d2b0d2b0d2b4360d434ac34ada0dab0d2b0d2b0d2b0d2b0d8b834ac34ae834ae834ac34ac369c34ac34ac34ac34ac34ac34ad5034350da30d9f435bc366d55435bd0d970d930d6f0d8f0d8b0d870d830d7f
theorem cn1942 : gSafe mask 38 38 tn1942 93211 1327104=true := by decide +kernel
noncomputable def tn1943 : NCover := tree 0x60d2b0d6f0db3
theorem cn1943 : gSafe mask 38 38 tn1943 756763 1327104=true := by decide +kernel
noncomputable def tn1944 : NCover := tree 0x160db30d2b0d6f40dd300170dcf0dcb
theorem cn1944 : gSafe mask 38 38 tn1944 424987 663552=true := by decide +kernel
noncomputable def tn1945 : NCover := tree 0x54382e0db30d2b835bc381e0e070e030dff550dfb0df7437cd60d6f0d2b0db3437be0de70deb834ac37ac379c378e0db30d6f0d2b0ddf
theorem cn1945 : gSafe mask 38 38 tn1945 259099 331776=true := by decide +kernel
noncomputable def tn1946 : NCover := tree 0x1001f
theorem cn1946 : gSafe mask 38 38 tn1946 51739 82944=true := by decide +kernel
noncomputable def tn1947 : NCover := tree 0x1554392c391d550e430e3f40e3b00170013038dc38cc38bd0e2b0e274388c387d0e1b0e174022c023d00930e0f68383c383e0e130e0f0e0f0e0fa0d2b0e0f0d2b0e0f0d2b0023
theorem cn1947 : gSafe mask 38 38 tn1947 31003 41472=true := by decide +kernel
noncomputable def tn1948 : NCover := tree 0x1400fd50683839cc39cc34ad0e6f439bc39ad550e670e630397c396c395c00cd0e530e4f002b
theorem cn1948 : gSafe mask 38 38 tn1948 20635 20736=true := by decide +kernel
noncomputable def tn1950 : NCover := tree 0x54aff95ce754ac74ae74ae38070300170017492f924bd24bd24be926fd2abd4700c701d52b9d2b1d2b8c4adf0017196f51c031c0752b8d4ac74ae7
theorem cn1950 : gSafe mask 38 38 tn1950 5311 41472=true := by decide +kernel
noncomputable def tn1953 : NCover := tree 0x54b03924bd24be01c0c005c005c070300170017492f
theorem cn1953 : gSafe mask 38 38 tn1953 26047 248832=true := by decide +kernel
noncomputable def tn1955 : NCover := tree 0x14b07
theorem cn1955 : gSafe mask 38 38 tn1955 108991 497664=true := by decide +kernel
noncomputable def tn1957 : NCover := tree 0x14b0b
theorem cn1957 : gSafe mask 38 38 tn1957 357823 995328=true := by decide +kernel
noncomputable def tn1959 : NCover := tree 0x14afb
theorem cn1959 : gSafe mask 38 38 tn1959 855487 2985984=true := by decide +kernel
noncomputable def tn1960 : NCover := tree 0x14aeb
theorem cn1960 : gSafe mask 38 38 tn1960 1850815 2985984=true := by decide +kernel
noncomputable def tn1962 : NCover := tree 0x14af3
theorem cn1962 : gSafe mask 38 38 tn1962 2846143 8957952=true := by decide +kernel
noncomputable def tn1964 : NCover := tree 0x14aef
theorem cn1964 : gSafe mask 38 38 tn1964 8818111 8957952=true := by decide +kernel
noncomputable def tn1966 : NCover := tree 0x54b03649370a3ac005c005d2c2da493f1253c005c005e125cc005c005d256d259c28eb001700174937924de9256d259c497300170017493f1253c005c005c28eb00170017
theorem cn1966 : gSafe mask 38 38 tn1966 191935 746496=true := by decide +kernel
noncomputable def tn1968 : NCover := tree 0x14b07
theorem cn1968 : gSafe mask 38 38 tn1968 440767 1492992=true := by decide +kernel
noncomputable def tn1972 : NCover := tree 0x1552cbd631d52c3d1efd552c9d2c8d4b1f4b1b4b2b52c4d2c5d52cdd4b3b198b55d9d47b7558cf63a3544f
theorem cn1972 : gSafe mask 38 38 tn1972 1187263 26873856=true := by decide +kernel
noncomputable def tn1974 : NCover := tree 0x1499b
theorem cn1974 : gSafe mask 38 38 tn1974 10145215 80621568=true := by decide +kernel
noncomputable def tn1978 : NCover := tree 0x152cdd4b3b198b
theorem cn1978 : gSafe mask 38 38 tn1978 198262207 322486272=true := by decide +kernel
noncomputable def tn1979 : NCover := tree 0x1554b2b54b274b2352c6d2c7d4b134b1752c3d1efd58c74b2f
theorem cn1979 : gSafe mask 38 38 tn1979 117640639 161243136=true := by decide +kernel
noncomputable def tn1981 : NCover := tree 0x154b2f58c7552c5d2c4d4b2b54b1f4b1b52c9d2c8d47bf4b0f
theorem cn1981 : gSafe mask 38 38 tn1981 63892927 161243136=true := by decide +kernel
noncomputable def tn1984 : NCover := tree 0x154b3b198b4b37
theorem cn1984 : gSafe mask 38 38 tn1984 305757631 322486272=true := by decide +kernel
noncomputable def tn1985 : NCover := tree 0x1499f
theorem cn1985 : gSafe mask 38 38 tn1985 19103167 26873856=true := by decide +kernel
noncomputable def tn1986 : NCover := tree 0x64b4355631d2cbd54b174b13552c7d2c6d4b234b274b2b52c3d1efd5198b4b3b4b3755513d5f9d1edd57e354535547b755f9d513d545357e352cdd198b4b3b54b2f58c7547bf4b0f54b134b1752cad52c6d2c7d4b274b23
theorem cn1986 : gSafe mask 38 38 tn1986 4173247 8957952=true := by decide +kernel
noncomputable def tn1987 : NCover := tree 0x149b7
theorem cn1987 : gSafe mask 38 38 tn1987 7159231 8957952=true := by decide +kernel
noncomputable def tn1988 : NCover := tree 0x14b0b
theorem cn1988 : gSafe mask 38 38 tn1988 2680255 2985984=true := by decide +kernel
noncomputable def tn1990 : NCover := tree 0x14aaf
theorem cn1990 : gSafe mask 38 38 tn1990 689599 2239488=true := by decide +kernel
noncomputable def tn1991 : NCover := tree 0x149bf
theorem cn1991 : gSafe mask 38 38 tn1991 1436095 2239488=true := by decide +kernel
noncomputable def tn1997 : NCover := tree 0x14a9f
theorem cn1997 : gSafe mask 38 38 tn1997 2182591 241864704=true := by decide +kernel
noncomputable def tn1999 : NCover := tree 0x44a4f00170017
theorem cn1999 : gSafe mask 38 38 tn1999 82804159 725594112=true := by decide +kernel
noncomputable def tn2001 : NCover := tree 0x14a5f
theorem cn2001 : gSafe mask 38 38 tn2001 324668863 2176782336=true := by decide +kernel
noncomputable def tn2003 : NCover := tree 0x14a73
theorem cn2003 : gSafe mask 38 38 tn2003 1775857087 2176782336=true := by decide +kernel
noncomputable def tn2005 : NCover := tree 0x44a8300170017
theorem cn2005 : gSafe mask 38 38 tn2005 566533567 2176782336=true := by decide +kernel
noncomputable def tn2006 : NCover := tree 0x14a8f
theorem cn2006 : gSafe mask 38 38 tn2006 1292127679 2176782336=true := by decide +kernel
noncomputable def tn2009 : NCover := tree 0x154b3b198b4b37
theorem cn2009 : gSafe mask 38 38 tn2009 2017721791 8707129344=true := by decide +kernel
noncomputable def tn2011 : NCover := tree 0x1552c3d1efd52cad52c8d2c9d4b1b4b1f52c5d2c4d58c74b2f
theorem cn2011 : gSafe mask 38 38 tn2011 4194504127 4353564672=true := by decide +kernel
noncomputable def tn2012 : NCover := tree 0x14a97
theorem cn2012 : gSafe mask 38 38 tn2012 163425727 241864704=true := by decide +kernel
noncomputable def tn2013 : NCover := tree 0x44a3b00170017
theorem cn2013 : gSafe mask 38 38 tn2013 29056447 80621568=true := by decide +kernel
noncomputable def tn2014 : NCover := tree 0x44a4700170017
theorem cn2014 : gSafe mask 38 38 tn2014 55930303 80621568=true := by decide +kernel
noncomputable def tn2015 : NCover := tree 0x14b0b
theorem cn2015 : gSafe mask 38 38 tn2015 15619519 26873856=true := by decide +kernel
noncomputable def tn2016 : NCover := tree 0x14b47
theorem cn2016 : gSafe mask 38 38 tn2016 8901055 13436928=true := by decide +kernel
noncomputable def tn2017 : NCover := tree 0x654b0b849df0017001749ff127dc005c005d2d1e4b834b4b49d349cb
theorem cn2017 : gSafe mask 38 38 tn2017 4422079 6718464=true := by decide +kernel
noncomputable def tn2020 : NCover := tree 0x14b0b
theorem cn2020 : gSafe mask 38 38 tn2020 6661567 26873856=true := by decide +kernel
noncomputable def tn2022 : NCover := tree 0x44a3300170017
theorem cn2022 : gSafe mask 38 38 tn2022 20098495 80621568=true := by decide +kernel
noncomputable def tn2023 : NCover := tree 0x14a0b
theorem cn2023 : gSafe mask 38 38 tn2023 46972351 80621568=true := by decide +kernel
noncomputable def tn2025 : NCover := tree 0x14b4f
theorem cn2025 : gSafe mask 38 38 tn2025 73846207 241864704=true := by decide +kernel
noncomputable def tn2028 : NCover := tree 0x154b3b198b4b37
theorem cn2028 : gSafe mask 38 38 tn2028 154467775 967458816=true := by decide +kernel
noncomputable def tn2030 : NCover := tree 0x1551efd2c3d52c5d2c4d54b274b2352c7d2c6d2cad58c74b2f
theorem cn2030 : gSafe mask 38 38 tn2030 396332479 483729408=true := by decide +kernel
noncomputable def tn2031 : NCover := tree 0x14a1f
theorem cn2031 : gSafe mask 38 38 tn2031 235089343 241864704=true := by decide +kernel
noncomputable def tn2032 : NCover := tree 0x14b47
theorem cn2032 : gSafe mask 38 38 tn2032 13380031 13436928=true := by decide +kernel
noncomputable def tn2033 : NCover := tree 0x552dcd92dad92dac0703001700174b6b92dad2dac0703001700174b6b92dbea4b6f4b6764b674b6792d9d2d9c4a3300170017a4b67128cc005c005d2d9d2d9d2d9d2dbd2dbea4b6749874b674b674b674b674b674b6fa4b67492f4b674b674b67952d5d2d6d26430df3c005cdf2d2d4e92d4d2d4e54b634b5f4b534b5392d4d2d4e4b534b534b5352d4d4b5b4b574b53
theorem cn2033 : gSafe mask 38 38 tn2033 67519 82944=true := by decide +kernel
noncomputable def tn2034 : NCover := tree 0x11967
theorem cn2034 : gSafe mask 38 38 tn2034 15679 20736=true := by decide +kernel
noncomputable def tn2035 : NCover := tree 0x1134f
theorem cn2035 : gSafe mask 38 38 tn2035 1743 5184=true := by decide +kernel
noncomputable def tn2039 : NCover := tree 0x155a160b160b8582c582c582e160f160b160b160b154b68582c583c582c582e160b160b8582c582c582c569d13eb6a160b160b160b160b160b8582c583c582c582d8582d0577c005c57ac578d15e30577c005c57ac579d13df513f78582e160b160b8582c582c582e160f160b160b68583c582c582c582d153f153ba8582c582c582c582c582e160b160f160b160b
theorem cn2039 : gSafe mask 38 38 tn2039 4335 41472=true := by decide +kernel
noncomputable def tn2040 : NCover := tree 0x1544edc4eeea16270050c005c500c0143001714030050c005c500c589e16271627160f16275139f4588c587d13b35a04ebc005c4eac13af001713ab04ebc005c4eac13af001713ab04ebc005c4ead161b16171613
theorem cn2040 : gSafe mask 38 38 tn2040 25071 41472=true := by decide +kernel
noncomputable def tn2042 : NCover := tree 0x1138f
theorem cn2042 : gSafe mask 38 38 tn2042 14703 41472=true := by decide +kernel
noncomputable def tn2044 : NCover := tree 0x11383
theorem cn2044 : gSafe mask 38 38 tn2044 35439 82944=true := by decide +kernel
noncomputable def tn2046 : NCover := tree 0x15141b5145f4515c516c518d162b4146b001714671413
theorem cn2046 : gSafe mask 38 38 tn2046 76911 165888=true := by decide +kernel
noncomputable def tn2049 : NCover := tree 0x154531e8590c590c590e163f163f163f458ee16371633058bc005c005d14b3514a714ab14af4535d14cf14d3
theorem cn2049 : gSafe mask 38 38 tn2049 159855 995328=true := by decide +kernel
noncomputable def tn2051 : NCover := tree 0x514974526d14a3149f
theorem cn2051 : gSafe mask 38 38 tn2051 657519 1990656=true := by decide +kernel
noncomputable def tn2053 : NCover := tree 0x5a164716471647164716474520d14871483
theorem cn2053 : gSafe mask 38 38 tn2053 1652847 3981312=true := by decide +kernel
noncomputable def tn2054 : NCover := tree 0x1514735147f147b5a8595c596c597c598c599c593e058bc005c005c594c58dc59dd58593e058bc005c005c594c58de16678595c596c597c598c59cda1637058bc005c005c594e166316678596c597c595c593d8593e8597c596c595c599c598e16371653058bc005c005c59bd166b6164f858dc162f0017001716538598c599e1657165b165f68599c598e165f165b16578594c162f001700171637164f164b146f
theorem cn2054 : gSafe mask 38 38 tn2054 3643503 3981312=true := by decide +kernel
noncomputable def tn2055 : NCover := tree 0x5685a3c583e160f85a2c583c583c583e160f160f8583c583e160f160f160f160f514cf14d314d754526d149f14a314975146f451cc583d514871483148361683160f167f167b
theorem cn2055 : gSafe mask 38 38 tn2055 325743 497664=true := by decide +kernel
noncomputable def tn2056 : NCover := tree 0x6516b3169f45abe05a9c005c5a8c5aac16a7001716a3505a9c005c5a8c5a4d169b169f585a7c5a7c5a7c5a6d45a5c535e169316931693
theorem cn2056 : gSafe mask 38 38 tn2056 491631 497664=true := by decide +kernel
noncomputable def tn2057 : NCover := tree 0x5135b5457ed15f3457dc57cd615ff15ffa857fd16c345afc57fc57fc57fc57fc57fc57fc5aec5add16071603
theorem cn2057 : gSafe mask 38 38 tn2057 9519 10368=true := by decide +kernel
noncomputable def tn2060 : NCover := tree 0x551a1d1a0d6964bd61ad383b4382f001700170e0dc000ce0ce50e0dc000ce0cc382f00170017383b4e0ed0e0dc000ce0cc382f00170017593754bf382ba59375558ddd8c9d465b5576d8c9d15e0d4f8d6eed33dd464f4653511a6c005d1a5ce10ce12d4e12d384311a6c005d1a5d54cf715e0d4f8d6eed58d2d8ddd58d2d576d196d4653464f961ad64bd54578353e35bbb4cf75465b58c8d576d632363775194d193d4e10c469b00174697384b54bf
theorem cn2060 : gSafe mask 38 38 tn2060 41407 4478976=true := by decide +kernel
noncomputable def tn2061 : NCover := tree 0x6966bf51a0d1a1e593b98c0d8c0d8c0d8c6e632b630754e0ad4382f001700170e0dc000ce0cce0ed5384311a6c005d1a5ce12d558ddd8d5d5576d8d5d196d4cf715e0d4f8d6eed4653464f165bc005d8cbd6c6e593f54bb630b
theorem cn2061 : gSafe mask 38 38 tn2061 1534399 4478976=true := by decide +kernel
noncomputable def tn2062 : NCover := tree 0x6549ba918fd18fe463f463f463f166cd6b1d8b1c59b35ac762c7166cd6b1d8b1c59b35ac762c75567
theorem cn2062 : gSafe mask 38 38 tn2062 3027391 4478976=true := by decide +kernel
noncomputable def tn2063 : NCover := tree 0x644c39130e9130d130d130d130d130d130e44c39130e44c344c3464344c344c3
theorem cn2063 : gSafe mask 38 38 tn2063 539071 1492992=true := by decide +kernel
noncomputable def tn2064 : NCover := tree 0x551a1d1a0d54e10c469b00174697384b556377519dd46738466f00170017466b6317559aee466b6317119bc005c005d576d196e119bc005c005e4578353e35bbb4cf7917dd15e0d4f8d6eed33dd4cf715e0d4f8d6eec45fb00170017533dc578353e35bbb5194d193e119bc005c005d382b50e0dc000ce0cc382f00170017383b845fb001700179382b50e0bc005c005c383700033833383b5383b43837000338330e0bc005c005ce0ad17dd50e0bc005c005c383700033833383b382b
theorem cn2064 : gSafe mask 38 38 tn2064 1036735 1492992=true := by decide +kernel
noncomputable def tn2065 : NCover := tree 0x1a463791a3d18dd18dd18de918dd18dd181d18dd18de4637a468b46374637463746374637
theorem cn2065 : gSafe mask 38 38 tn2065 207295 497664=true := by decide +kernel
noncomputable def tn2067 : NCover := tree 0x154e12d11a6c005d1a5ce10d55196da9128c16a70017001705a9c005c005c16a70017001705a9c005c005c4513001700174693646931144c005c005c16a70017001766bb54677816a7001700171144c005c005d1a4e63771144c005c005e816a70017001705a9c005c005d128c16a70017001705a9c005c005d4cf791a4c16a7001700171144c005c005d464f9194d194e465346539128d194d194e05a9c005c005c4513001700174e0ae4e0ed0e0bc005c005c38370003383345179149d43837000338330e0bc005c005ce0ee9654d4382f001700170e0dc000ce0cce0ed383b4382f001700170e0dc000ce0cc592b001710bf4e0ed0e0dc000ce0cc382f00170017
theorem cn2067 : gSafe mask 38 38 tn2067 373183 995328=true := by decide +kernel
noncomputable def tn2068 : NCover := tree 0x1691a0d128e44a3468344a36469f469f4683424f4683611a9c002d1a8e469f11a9c002d1a8d1a7d1a1c37fb37f737f3
theorem cn2068 : gSafe mask 38 38 tn2068 870847 995328=true := by decide +kernel
noncomputable def tn2069 : NCover := tree 0x1401bd60a2780a23001700170287c005c005e0286c005c005c0a17001700170284c005c005c282da0082c005c081c282e0a0f0a0b0a0b0082c005c081c020b0017020700a3009b
theorem cn2069 : gSafe mask 38 38 tn2069 2427 5184=true := by decide +kernel
noncomputable def tn2072 : NCover := tree 0x19a0a270a4f0a278289c0a4b001700170a270a27003f9003f8282c283c282e0a0b8282c282e0a470a0b0a0b0a0b0a0b5400ad003707b3a828fc28fc290c28fc28ed0a37828cc0a1f001700170a2f0a2b003f
theorem cn2072 : gSafe mask 38 38 tn2072 5019 20736=true := by decide +kernel
noncomputable def tn2074 : NCover := tree 0x5001f4056e980a1f001700170a6b0287c005c005d0a570287c005c005e0a678290c299c299c28ec28ae4298d4297c282c282c282e0a0b8282e0a0b0a0b0a470a0b0a0b950a530a270a274289d60a270a270a5b8296c289c289d8289c296c289e0a270a270a5b50a570a27640a4b001700170a530a270a270a270a27
theorem cn2074 : gSafe mask 38 38 tn2074 15387 41472=true := by decide +kernel
noncomputable def tn2078 : NCover := tree 0x160a2780a23001700170287c005c005e0285c005c005c0a13001700170286c005c005c282d40443043f043b04470437
theorem cn2078 : gSafe mask 38 38 tn2078 36123 331776=true := by decide +kernel
noncomputable def tn2081 : NCover := tree 0x1542a6c2a5d8289e0288c005c005c0a1f0017001780a13001700170286c005c005c0a17001700170a0b60a0ba0286c005c005c0a13001700170285c005c005c0a1f001700170288c005c005c289c0a930017001742a3d5502a2c000c29fd003bc005c29de0a0b80a230017001780a13001700170285c005c005c0a1b001700170287c005c005c289c0a87001700175a0288c005c005c0a1f0017001780a13001700170286c005c005c0a17001700170a0b0a27003bc005c29dc0a8300030a7f5400ef00170a77029ec005c29dc00ef00170a770a7340a6f001700178282e80a13001700170285c005c005c0a1b001700170287c005c005c0a23001700170a27
theorem cn2081 : gSafe mask 38 38 tn2081 202011 1327104=true := by decide +kernel
noncomputable def tn2082 : NCover := tree 0x556a0285c005c005c0a1b001700170284c005c005c0a1f001700170288c005c005c289c282c0adb0ad70ad350acf0acb50ac70ac30abf560a0b0a2780a1f0017001780a17001700170284c005c005c0a1b001700170288c005c005c0abb001700170ab7a0a2b02acc2abc2aac0ab30aaf0aab02acc2abc2aac0ab30aaf0aab80aa70aa30a9f80aa70aa30a9f02a9c2a8c2a7c28ac0aa70aa30a9f
theorem cn2082 : gSafe mask 38 38 tn2082 865563 1327104=true := by decide +kernel
noncomputable def tn2083 : NCover := tree 0x502c4c2c3c2c2d550b070b030aff42bec2bdd068b502bcc005c005e0a0b0a2780a1f0017001780a17001700170284c005c005c0a1b001700170288c005c005c0aef001700178282c289e0287c005c005e0284c005c005c0a1b001700170285c005c005c0a2300170017
theorem cn2083 : gSafe mask 38 38 tn2083 533787 663552=true := by decide +kernel
noncomputable def tn2084 : NCover := tree 0x10023
theorem cn2084 : gSafe mask 38 38 tn2084 119067 165888=true := by decide +kernel
noncomputable def tn2085 : NCover := tree 0x158282e0287c005c005c0a230017001780a1b001700170284c005c005c0a17001700170a270093540d8c036f0887036703630363
theorem cn2085 : gSafe mask 38 38 tn2085 77595 82944=true := by decide +kernel
noncomputable def tn2086 : NCover := tree 0x555501170047c005c046d4041d0040c03fc03ec00ef001700eb4042d0113010f403dd400ef001700eb00f3003bc005c03ac07ef07eb00fb0063500570b1782c5e0b170a0b0b170b17006b
theorem cn2086 : gSafe mask 38 38 tn2086 10203 10368=true := by decide +kernel
noncomputable def tn2089 : NCover := tree 0x55198384cde1ce31ce38738c738c738c4cee133ba1ce31ce31ce31ce31ce313371967
theorem cn2089 : gSafe mask 38 38 tn2089 63 10368=true := by decide +kernel
noncomputable def tn2091 : NCover := tree 0x51963584cdc4cee1ce38738c738c738c738d68738c738c738c4cdc4cec655d84cdc4cee8738c738c738c738c738d51d030739c005c005d0739c005c005d073fc13fc73ec1ce70017001751cf71cf3473bd473ae133b13371ce30739c005c005e133b13378738e1ce31ce31ce31ce3
theorem cn2091 : gSafe mask 38 38 tn2091 5247 20736=true := by decide +kernel
noncomputable def tn2092 : NCover := tree 0x15464fd193f5193f8741e13371d078741c4cdc4cde8108c741c741c741c741c64fc64fd6a1ce31ce31ce31ce31ce31337133b19af194b
theorem cn2092 : gSafe mask 38 38 tn2092 15615 20736=true := by decide +kernel
noncomputable def tn2093 : NCover := tree 0x5555190f190b519034752d1d4b1d47190318ff5551d431d3f474ec74dc74cd074bc74ac62fe13371ce3133b681d2700171d23001b133b1ce30749c005c748d1d1f024ac005c746e1d1751933192f19371d1718fb594744c743c743e8738c738e13331ce31ce3a1ce31ce351d0f1d131d0f1ce31ce31ce384cec006e001b84cec006c006c006d463cc1d0b00171b9b18f7183f191f
theorem cn2093 : gSafe mask 38 38 tn2093 2655 5184=true := by decide +kernel
noncomputable def tn2095 : NCover := tree 0x1134f
theorem cn2095 : gSafe mask 38 38 tn2095 1359 5184=true := by decide +kernel
noncomputable def tn2098 : NCover := tree 0x15138365162b1d5b133b91d634756c58ad458ac756c758c757d4756c58ad1337141ba84cdc755c4cde133704571337133784cee133b84cec4cec4cec4cec4cee1d4f8753c754c108e1d531d4f1d4f138f
theorem cn2098 : gSafe mask 38 38 tn2098 3951 20736=true := by decide +kernel
noncomputable def tn2099 : NCover := tree 0x564758d1d63475bd5174f175315e315e78006e8006c4cec006c006c006c4cee824ac4cdc4cde1337133784cdc4cde13371d6b13371337a1337133704571d63133b4759e0050c005c500c014300171403801430017140313370457
theorem cn2099 : gSafe mask 38 38 tn2099 14319 20736=true := by decide +kernel
noncomputable def tn2100 : NCover := tree 0x154581c580d516bb616c316c316c3616bf16bf16bf84cdc5bbc4cec5add515f715f315f315fb135b
theorem cn2100 : gSafe mask 38 38 tn2100 9135 10368=true := by decide +kernel
noncomputable def tn2102 : NCover := tree 0x1191f
theorem cn2102 : gSafe mask 38 38 tn2102 351 10368=true := by decide +kernel
noncomputable def tn2108 : NCover := tree 0x518e35462cd4959c636d24ff204718af5520234954c61ad188754944c958d2517251b4957c953d18a755070bc005c706d4717d071ac719c718c71bd5203352027202b202f20375480ec1ca3203f1c9b20431c774729c1ca31c9f1c9b1c2b541c1f00171c1b1c230709c005c706c705d4807d1b73201b1867
theorem cn2108 : gSafe mask 38 38 tn2108 5535 331776=true := by decide +kernel
noncomputable def tn2109 : NCover := tree 0x16095bc005c95ae095bc005c95ac256f0017256ba257325772573095bc005c95ac95cc256f0017256b5541fc700031fc31fbf1fbb1fcb47f3d1fcf47f3c7f4d507ffc005c005d541fe7042f1fe307fac000c62fc7f7c7f6d1ffb47fed1ff707fcc13fc7fbc7f5d0801c005c005c200300170017
theorem cn2109 : gSafe mask 38 38 tn2109 171423 331776=true := by decide +kernel
noncomputable def tn2110 : NCover := tree 0x15556257f257f895fc95fc95fd1f7f257b1f7b1f7747e2c1fb700171fb34613d1847184b4615c614d19231927
theorem cn2110 : gSafe mask 38 38 tn2110 88479 165888=true := by decide +kernel
noncomputable def tn2111 : NCover := tree 0x54258300171b9b18f318f7
theorem cn2111 : gSafe mask 38 38 tn2111 47007 82944=true := by decide +kernel
noncomputable def tn2112 : NCover := tree 0x1183f
theorem cn2112 : gSafe mask 38 38 tn2112 26271 41472=true := by decide +kernel
noncomputable def tn2113 : NCover := tree 0x518fb554092b00171d1b1d1f507dac005c7d9c7dbc7dcd5474ec74dd1d3f1d43424f7001724f324fb41d2f1d2b18bf51f5b47d0d1f57507d1c74ac62fd07d2c005c005c1f4f001700171f53525930963c005c005c962d464bc64cc64dd18ff5190f190b8961c961e8961e257325732587257325872587
theorem cn2113 : gSafe mask 38 38 tn2113 15903 20736=true := by decide +kernel
noncomputable def tn2115 : NCover := tree 0x154969c652d193f5464fd193f464fe8968c967c967c259b001700170966c005c005c64fc64fd25971963
theorem cn2115 : gSafe mask 38 38 tn2115 2943 10368=true := by decide +kernel
noncomputable def tn2119 : NCover := tree 0x11983
theorem cn2119 : gSafe mask 38 38 tn2119 8127 82944=true := by decide +kernel
noncomputable def tn2121 : NCover := tree 0x1554873c00ef001721d321d721cb19a7197f
theorem cn2121 : gSafe mask 38 38 tn2121 49599 165888=true := by decide +kernel
noncomputable def tn2123 : NCover := tree 0x556898bd82627001700172623262b898ac26270017001726238987c986e26170984c005c005c983e25eb25e725e3a8976c975c974c973c972c971c95ce25df25df25df625c325c325c3896fc96fc96fe1b171b171b176524df1b2346c9c982c937c937e46cbd496cd25ab25af496dc96ee25eba26070980c97fc97ed1b2f525b3496ac97dd25bb25b725f3097bc005c005c978d1b2f525bb25b7496cd25af25ab
theorem cn2123 : gSafe mask 38 38 tn2123 132543 331776=true := by decide +kernel
noncomputable def tn2124 : NCover := tree 0x154661d198b198f19931997
theorem cn2124 : gSafe mask 38 38 tn2124 298431 331776=true := by decide +kernel
noncomputable def tn2125 : NCover := tree 0x5498cd47cdd1f3b1f371f3f46ffd1c071c03
theorem cn2125 : gSafe mask 38 38 tn2125 28863 41472=true := by decide +kernel
noncomputable def tn2126 : NCover := tree 0x11967
theorem cn2126 : gSafe mask 38 38 tn2126 18495 20736=true := by decide +kernel
noncomputable def tn2130 : NCover := tree 0x100ef
theorem cn2130 : gSafe mask 38 38 tn2130 111 10368=true := by decide +kernel
noncomputable def tn2132 : NCover := tree 0x100ef
theorem cn2132 : gSafe mask 38 38 tn2132 3567 31104=true := by decide +kernel
noncomputable def tn2133 : NCover := tree 0x100ef
theorem cn2133 : gSafe mask 38 38 tn2133 13935 31104=true := by decide +kernel
noncomputable def tn2136 : NCover := tree 0x15600ef00efa00ef279300ef00ef00ef5153b153f803be00ef00ef803bc03bc9e4c03be00ef00ef803bc03be279300ef00ef6803bc03be00ef279300ef00ef00ef5803be00ef00ef89e4c03bc03bc03bc569ea279300ef00ef00ef00ef00ef00ef
theorem cn2136 : gSafe mask 38 38 tn2136 24303 124416=true := by decide +kernel
noncomputable def tn2137 : NCover := tree 0x15a00ef803bc9e4c03bc03bc03bc03bd13b713bb54587c588c4e7d13b34584d4585c586e00ef803bc03be00ef00ef279300ef
theorem cn2137 : gSafe mask 38 38 tn2137 86511 124416=true := by decide +kernel
noncomputable def tn2138 : NCover := tree 0x600ef00efa279300ef00ef00ef00ef
theorem cn2138 : gSafe mask 38 38 tn2138 55407 62208=true := by decide +kernel
noncomputable def tn2139 : NCover := tree 0x100ef
theorem cn2139 : gSafe mask 38 38 tn2139 7023 10368=true := by decide +kernel
noncomputable def tn2140 : NCover := tree 0x5a135b135b135b135b135b9515fb515f715f315f3516bb45b0d16ef16bf16b74581c580e5eb75515f3457dc57cc57ed45aed16c345afc5bbc5add16031607516071603515fb457cd15f315f7916b7545bbc5afc5b0c5aec690b08eb5ec789e4c9e4e27932793279329ff
theorem cn2140 : gSafe mask 38 38 tn2140 1839 3456=true := by decide +kernel
noncomputable def tn2141 : NCover := tree 0x6134f134f134f
theorem cn2141 : gSafe mask 38 38 tn2141 975 1728=true := by decide +kernel
noncomputable def tn2142 : NCover := tree 0x55545add516bf16ef16c316bb5457dc57cc57cc57ed16071603135b00ef134f
theorem cn2142 : gSafe mask 38 38 tn2142 399 864=true := by decide +kernel
noncomputable def tn2144 : NCover := tree 0x5134f403bd9545aed16c345afc5bbc5add15fb515f715f315f34581c580c062f0017001729d7135b
theorem cn2144 : gSafe mask 38 38 tn2144 687 2592=true := by decide +kernel
noncomputable def tn2145 : NCover := tree 0x15a00ef279b00ef00ef00ef6135b135b135ba27b789e5d4581c580d5457dc57cc57cc57ed545afc5bbc5b0c5aec5adc9efe072328ef516071603515fb457cd15f315f745add16bb45b0d16bf16ef545add45b0d16ef16bf16bb5457dc57cc57cc57ed16071603516031607545aed45afc5bbc5b0c5add15fb515f315f715f3134f
theorem cn2145 : gSafe mask 38 38 tn2145 1551 2592=true := by decide +kernel
noncomputable def tn2146 : NCover := tree 0x612238488c488d403bd0a68c005c005c4d6c4d3e12231223a12271223122312231223
theorem cn2146 : gSafe mask 38 38 tn2146 2415 2592=true := by decide +kernel
noncomputable def tn2147 : NCover := tree 0x1134f
theorem cn2147 : gSafe mask 38 38 tn2147 79 5184=true := by decide +kernel
noncomputable def tn2150 : NCover := tree 0x13347
theorem cn2150 : gSafe mask 38 38 tn2150 2671 20736=true := by decide +kernel
noncomputable def tn2153 : NCover := tree 0x1a062f818be062f062f334f062f062f062f334b
theorem cn2153 : gSafe mask 38 38 tn2153 13039 124416=true := by decide +kernel
noncomputable def tn2156 : NCover := tree 0x1554cf4ccf3d533cb4cf1ccf0ccefd50cedc001cceccceec33b7000733b333af54cead0733c005cce9cce8d8ce7e8ce7e8ce7e339f339f0c5f339f339f339f339f339f339f339f4ce6d33974ce4d338f338b54ce1cce0ccdfccdeccddd54cdcd4cdbd336b33674044300033363335fa335b8cd6e335b335b8cd6ccd6e335b335b0c5f335b335b335b335b33573353
theorem cn2156 : gSafe mask 38 38 tn2156 54511 497664=true := by decide +kernel
noncomputable def tn2157 : NCover := tree 0x14cf9e4cf5d153b153f5153f153b33d7933d7454ec54fd454fc54eccf5e833df001733db5153b153f33d74cf5d153b153fa8cf8ccf8e33e333e35153f153b33d733e333e333e30cf7c005ccf6da33d78cf5ccf5c317ccf5ccf5ccf5d153f153b
theorem cn2157 : gSafe mask 38 38 tn2157 303343 497664=true := by decide +kernel
noncomputable def tn2158 : NCover := tree 0x169550fc552ccfbd659e94552d50fccfbe01b9c000cd36d4552d50fccfbe0c5f0c5f0c5f596b5ec333f34cfbd543f154b94552d50fccfbd33ef85b0b001700171601c005c005d154b543f5543f154b33ef33eb
theorem cn2158 : gSafe mask 38 38 tn2158 178927 248832=true := by decide +kernel
noncomputable def tn2159 : NCover := tree 0x558cfde33f70c6333f78cfde33fb33f733f733f733e768cfdccfdc318e33f733f78cfdccfdccfeccfdd3377533f74cf4ccffd4cdecce1e8cfdccfdc318ccfde33f78cfdccfeccfdccfdd33eb5154b543f33ef
theorem cn2159 : gSafe mask 38 38 tn2159 95983 124416=true := by decide +kernel
noncomputable def tn2160 : NCover := tree 0x64d00d6945ccc5cdcd01c0143001714030050c005c500c01430017140380143001714030050c005c500e80143001714030050c005c500e0050c005c500e0050c005c500c317c0143001714030050c005c500ccfcc0143001714034538c537d13b713bb818bccd2e062f062f818bc18be334f062f062f4d00d44eec4edd0050c005c500d14df14e3
theorem cn2160 : gSafe mask 38 38 tn2160 33775 41472=true := by decide +kernel
noncomputable def tn2161 : NCover := tree 0x54d02d16031607135b
theorem cn2161 : gSafe mask 38 38 tn2161 7855 10368=true := by decide +kernel
noncomputable def tn2162 : NCover := tree 0x1191f
theorem cn2162 : gSafe mask 38 38 tn2162 3807 10368=true := by decide +kernel
noncomputable def tn2164 : NCover := tree 0x5518ffa12efa12ef12ef266b12ef12ef12ef12ef84bbe263712ef12ef12ef5a12ef12ef193712ef193791933192f9192f193312ef12ef12ef84bbe12ef12ef84bbc4bbc98de12ef84bbc4bbe12ef12ef266b12ef18fb
theorem cn2164 : gSafe mask 38 38 tn2164 8991 20736=true := by decide +kernel
noncomputable def tn2166 : NCover := tree 0x554648c649d4614c615e84bbe12ef263712ef12ef84bbc4bbe12ef12ef89a0c4bbc4bbc4bbd84bbe12efa12ef268312ef12ef12ef12ef84bbe263712ef12ef12efa84bbc4bbc98dc4bbc4bbc4bbe12ef12ef84bbe12ef12ef268312ef5618f712ef863dc4bbc4bbc99fd499ec99dd499cc99be12ef18f784bbc4bbc63dd41d0b00171b9b18eb18f3
theorem cn2166 : gSafe mask 38 38 tn2166 19359 41472=true := by decide +kernel
noncomputable def tn2168 : NCover := tree 0x15612ef84bbc60fc4bbc60fe183f12ef84bbc4bbc60fd684bbc60fc4bbc4bbc60fe183f84bbc4bbc60fc4bbe12ef860fc4bbc4bbc60fd6183f12ef84bbc60fc4bbe860fc4bbc4bbc60fc4bbd584bbe12ef183f12ef183f860fc4bbe12ef12ef183fa12ef183f12ef12ef183f860fc4bbe183f12ef12ef
theorem cn2168 : gSafe mask 38 38 tn2168 40095 82944=true := by decide +kernel
noncomputable def tn2169 : NCover := tree 0x552693268f612ef860fc4bbc4bbc60fe183f12ef84bbc60fc4bbd5a183f12ef12ef12ef183f860fe12ef183f12ef12ef612ef183f860fc4bbc4bbe84bbc4bbc60fc4bbc60fd49a2d2687860fc4bbe183f12ef12efa12ef12ef183f183f12ef
theorem cn2169 : gSafe mask 38 38 tn2169 81567 82944=true := by decide +kernel
noncomputable def tn2170 : NCover := tree 0x6134f134f134f
theorem cn2170 : gSafe mask 38 38 tn2170 783 1728=true := by decide +kernel
noncomputable def tn2175 : NCover := tree 0x19684e0c4bbc4bbc4bbc4e0d84e0c4bbe138312ef12ef278b278713831383
theorem cn2175 : gSafe mask 38 38 tn2175 1647 27648=true := by decide +kernel
noncomputable def tn2177 : NCover := tree 0x65141b54515c516c517c518d162b1d5b54756c504c58ad141b4518d4516c515c517e2783278312ef
theorem cn2177 : gSafe mask 38 38 tn2177 15471 55296=true := by decide +kernel
noncomputable def tn2178 : NCover := tree 0x1a8269f00170017275f826a300170017275f89d7c9a9e275f5275f2763275f275fa27135eaf09c1c005c005d7dac27170017001789d5c9d5c271b001700175612ef84bbc4bbc4bbc4bbd12ef146f4600d149b4528c527c4bbd689dfc97ac978c9dee27772573277305a9c005c5a8d89dee27732777257389dfc97ac978d514a3149f149b1803
theorem cn2178 : gSafe mask 38 38 tn2178 43119 55296=true := by decide +kernel
noncomputable def tn2179 : NCover := tree 0x6138f138f138f
theorem cn2179 : gSafe mask 38 38 tn2179 8559 13824=true := by decide +kernel
noncomputable def tn2180 : NCover := tree 0x1689d9e2767276709a7c005c005c9d9d612ef27672767612ef276712ef4569e12ef12ef2767589d9c4bbc4bbe1daf276712ef84bbc9d9c76ac9d9d8759c759d5161f1623139f51613813af001713ab04ebc005c4eae09c6c005c005c13af001713ab04ebc005c4eac4ece0050c005c500c014300171403513b713bb801430017140312ef801430017140312ef12ef
theorem cn2180 : gSafe mask 38 38 tn2180 5103 6912=true := by decide +kernel
noncomputable def tn2181 : NCover := tree 0x684bbd516071603515fb275345add89e3c4bbc4bbc5aec4d6d135b51603160749e3d15fb89d4c4bbc4bbd55516ef16bf16c316bb16b7689d4e2753275389d4c9d4d457cc57dc57cc9d4c9d4c9d4c57ed16031607135b44d6d515fb2753516bb585afe16bf16bf16bf16bf85bbc5bbe16ef09a7c005c005c5bbe85b0c5b0c5b0c5b0c5b0c5add16071603
theorem cn2181 : gSafe mask 38 38 tn2181 3375 3456=true := by decide +kernel
noncomputable def tn2185 : NCover := tree 0x1183f
theorem cn2185 : gSafe mask 38 38 tn2185 159 41472=true := by decide +kernel
noncomputable def tn2187 : NCover := tree 0x54639d18e35680a230017001705fec005c005c0a1f0017001718df5a061ec005c005c187f1533152f18770620c005c005c5fbc636d518d75518d318cf18cb18c70630c000c62fc62ec62dc62cc62bd6a17ef062ac005c005c5fbd861dc187f1533152f061ec005c005c629c18830017001760288c005c005c0a1f0017001705fec005c005c629c628d54627c626d4625c624c188f0017188b1887a0620c005c005e061fc54cc54bc187b00170017187717ef187360288c005c005c17fb001700170287c005c005d80a1f0017001705fec005c005c61bc61ad18670618c005c617d018bc005c616d4615c614d4613d184b18471843
theorem cn2187 : gSafe mask 38 38 tn2187 20895 82944=true := by decide +kernel
noncomputable def tn2188 : NCover := tree 0x518f7463cd18ef18eb
theorem cn2188 : gSafe mask 38 38 tn2188 62367 82944=true := by decide +kernel
noncomputable def tn2189 : NCover := tree 0x1550646c005c645c641c644d5190f190b519031907190318ff18fb
theorem cn2189 : gSafe mask 38 38 tn2189 10527 20736=true := by decide +kernel
noncomputable def tn2191 : NCover := tree 0x1463ed84a1e1287128751937464cc64be84a1c4a1c60dc4a1c4a1c4a1d18ff84a1c4a1e128784a1e12871837128712871287
theorem cn2191 : gSafe mask 38 38 tn2191 3615 20736=true := by decide +kernel
noncomputable def tn2192 : NCover := tree 0x55518e36a128784a1c60dc4a1c4a1c4a1c4a1e128784a1c4a1c4a1c4a1c64ee193b84a1e1287128784a1c4a1c60dc4a1e1287128784a1c4a1c4a1c639d518531857a84a1c4a1c4a1c4a1c4a1ea1837128712871287128712871287193b4649c648d518ef18eb18f318f7183f
theorem cn2192 : gSafe mask 38 38 tn2192 13983 20736=true := by decide +kernel
noncomputable def tn2193 : NCover := tree 0x1a17b317b385ecc5ece17b317b3864ac5ecc5ecd460fd463de17bf17b317b35617b317bf17b34615c614d19271923518e3617bf17b317b3617b317b317bf85efc5ecc5ecc639d18fb17b317b3
theorem cn2193 : gSafe mask 38 38 tn2193 7071 10368=true := by decide +kernel
noncomputable def tn2194 : NCover := tree 0x6191f191f191f
theorem cn2194 : gSafe mask 38 38 tn2194 1887 3456=true := by decide +kernel
noncomputable def tn2197 : NCover := tree 0x15658641e19071907127b19071907a127b1b6f1b6f1b6f1b6f19131913464dd1933192f463fea1b5b127b13c71b5b136f1b5b135318fb
theorem cn2197 : gSafe mask 38 38 tn2197 1311 20736=true := by decide +kernel
noncomputable def tn2198 : NCover := tree 0x5183f5463cd18ef18eb18f754648c649d4614c615d8610c610e8610c610c49ec610c610d184f4612c611d4638d551b771b7386d8e1b631b6386d8c6d8c49ec6d8c619e1b6386d8c6d8e127b1b631b631b63586d9e1b671b67849ec6d9c6d9c6d9c62cc62be18e718e7a18e718e7127b18e718e7
theorem cn2198 : gSafe mask 38 38 tn2198 11679 20736=true := by decide +kernel
noncomputable def tn2199 : NCover := tree 0x1191f
theorem cn2199 : gSafe mask 38 38 tn2199 6495 10368=true := by decide +kernel
noncomputable def tn2201 : NCover := tree 0x159197b065cc005c65bc4d4e136f9065cc005c65bc65ec49ec4f1d197b065cc005c65bd6a127b13c71b831b7f136f1b7b1353465fd19a719ab19831967
theorem cn2201 : gSafe mask 38 38 tn2201 3903 10368=true := by decide +kernel
noncomputable def tn2202 : NCover := tree 0x5561b53a127b1b531b531b531b531b5319af194b464fd464fd5464fd4684c64fc64fc64fc64fc64fc64fd5686d5c6e1c6d5c6d5c6d5d61b5786d5c6e1c6d5c6d5d46a9c6d5e1b571b5786d5c6d5c6e1e86d5c6e1c6d5c6d5c6d5d61b5786d5c6d5c6e1c6d5c655da1b871b571b571b571b571b5786d5e1b571b571b871b571963
theorem cn2202 : gSafe mask 38 38 tn2202 9087 10368=true := by decide +kernel
noncomputable def tn2203 : NCover := tree 0x10463
theorem cn2203 : gSafe mask 38 38 tn2203 43 864=true := by decide +kernel
noncomputable def tn2205 : NCover := tree 0x15a80b3b0017001302cec005c004c1da30017001702cec005c004c0b3b00170013a02cec005c004e02cec005c004c0b3b0017001380b3b0017001302cec005c004c2e6c0b3b0017001302cec005c004c0b3b0017001302cec005c004d800fc00fc00fe80b3b0017001302cec005c004c2e5c0b3b0017001382e5c0b3b0017001302cec005c004da82cfc2cfe02e7c005c0edc2cfc2cfc2cfc2cfe0b3f0b3f82cfc2cfc0b3b0017001382e4c2cfc2cfe006b006b006b
theorem cn2205 : gSafe mask 38 38 tn2205 475 1728=true := by decide +kernel
noncomputable def tn2207 : NCover := tree 0x6006f006f006f
theorem cn2207 : gSafe mask 38 38 tn2207 1339 3456=true := by decide +kernel
noncomputable def tn2210 : NCover := tree 0x5aa0b870b8702dec005c089c2e2c2e1e0b830b7f02dec005c089c0b7b0017022782ddc2dde0b770b770b77a82dbc2dbe0b6f0b6f82dbe0b6f82dbc2dbc2dcc2dbc2dbe0b6f0b6b0b6f0b6b50b5702d9c2d8c2d7d00bf55035550300bf42d5d00b740b670b630b5f02d9c2d8c2d7d00a30b4b
theorem cn2210 : gSafe mask 38 38 tn2210 3067 20736=true := by decide +kernel
noncomputable def tn2211 : NCover := tree 0x680bb30baf0bab02ecc2ebc2eae02ecc2ebc2ead1144c005c005d0b4b00a30bbba02ecc2ebc2eac0bb30baf0bab02ecc2ebc2eae82e6c2e6c2e6c0bb30baf0bab02ecc2ebc2eac0bb30baf0bab80bb30baf0bab02ecc2ebc2eae0ba702ecc2ebc2eae0ba70ba7500a30b4b0ba7
theorem cn2211 : gSafe mask 38 38 tn2211 9979 20736=true := by decide +kernel
noncomputable def tn2212 : NCover := tree 0x1560b570b570b57695cb35cb341da3001700170768c005c005e0b8f572cd72cd5cb35cb3572cd72cd5cb35cb3802dc02dc02dd802fc02fc02fe5cab5cab972ae0b8f5cab5cab0768c005c005d82d2c2d2c2d2e00a300a300a3
theorem cn2212 : gSafe mask 38 38 tn2212 16891 20736=true := by decide +kernel
noncomputable def tn2213 : NCover := tree 0x18026c026e009b009b009b
theorem cn2213 : gSafe mask 38 38 tn2213 6523 6912=true := by decide +kernel
noncomputable def tn2215 : NCover := tree 0x1554dfad5a0bf3386738673867a386b3867386738673867381b37ef386758e19ce19e3867386f0bf337c3a8e19ce1ace19ce19ce19e94df4d264738674990c37cf001737cb386738673867386782fcce19ce19ce16c659d4658c38630017385f37af
theorem cn2215 : gSafe mask 38 38 tn2215 511 5184=true := by decide +kernel
noncomputable def tn2216 : NCover := tree 0x14647d5554d1bcd1cd4d1dcd1ed4d20cd1fcd1fc63ac63cd00bcc002cd16d267f434630017345f4d1acd19da3873388b388b8e22ce22ce1cce22e388b8e22ce1cce22e3873388b388b538874e1cce1ce8e1cd3873387338739386b0e20ce1fce1ece1cce1ce38730bf33873463ee38778e1cc2fcce1ce387338773873
theorem cn2216 : gSafe mask 38 38 tn2216 3103 5184=true := by decide +kernel
noncomputable def tn2217 : NCover := tree 0x5668e23ce1ace23ce23ce23ccd1d33478e23ce23e388f388f38938e23c2fcce23e82fcce23ce23d8e23ce23e388f386b388f135b44d6e388fa388f388f388f388f388f388f134f
theorem cn2217 : gSafe mask 38 38 tn2217 1807 2592=true := by decide +kernel
noncomputable def tn2218 : NCover := tree 0x6134f134f134f
theorem cn2218 : gSafe mask 38 38 tn2218 207 1728=true := by decide +kernel
noncomputable def tn2220 : NCover := tree 0x584d6c4d6c4d6e23b7545add16bb88edc8edd16c348edc5afd15fb88edd15f3457dc57cc8edd16031607516071603623b723b713136131323b723b715fb
theorem cn2220 : gSafe mask 38 38 tn2220 1071 3456=true := by decide +kernel
noncomputable def tn2223 : NCover := tree 0x19476ad55143b143f14431437050cc000c50bc76bd239b48e7c8e8e84c4c4c4d48e6c4c4c4c4c4c4d48e6c2cec2ced9476bd51443450fc50ec50dc14330003142f1dab476ad1daf414330003142f5450ec50fc510c50de5414330003142f51443450fc50ec50dc76bc76ac8e9d476bd050cc000c50bd14374510d143b143f1dab523a3239fa239b239b88e6c8e6e239b239b239b239b239b
theorem cn2223 : gSafe mask 38 38 tn2223 2799 13824=true := by decide +kernel
noncomputable def tn2224 : NCover := tree 0x1a13134759c01430017140390050c005c500c759c4c4c4c4d88eac759c759c01430017140340143001714031d67
theorem cn2224 : gSafe mask 38 38 tn2224 9711 13824=true := by decide +kernel
noncomputable def tn2225 : NCover := tree 0x16138f138f138f91383623af23af88ebc8ecc8ebd458ad14131d5b23af23af44e0e23af131323af
theorem cn2225 : gSafe mask 38 38 tn2225 6255 6912=true := by decide +kernel
noncomputable def tn2228 : NCover := tree 0x156a002700830027002700278009e00270006c005c004c009c009c009e002300230023a0006c005c004e0006c005c004c001b001700130006c005c004c001b00170013500930006c005c004d4023c022e00878021c020c020c020c001b001700136001f001f001fa000f000f8003c003c020c003e000f8001b00170013000f000f000f
theorem cn2228 : gSafe mask 38 38 tn2228 27 6912=true := by decide +kernel
noncomputable def tn2229 : NCover := tree 0x16002f800bc00be002f001fc005c01ec00bd400ee002f002f8001b00170013002f002f50037400ce6002f0006c005c004c00be002f002f0006c005c004c00bc00bc00ae003f003f003f
theorem cn2229 : gSafe mask 38 38 tn2229 3483 6912=true := by decide +kernel
noncomputable def tn2230 : NCover := tree 0x168019e00678025c019c019c019c019c019d6006700678019c019c001b00170013006350017c002c016c015d500530006c005c004c013d004b4011c010e006b006b006b
theorem cn2230 : gSafe mask 38 38 tn2230 1755 3456=true := by decide +kernel
noncomputable def tn2231 : NCover := tree 0x5801bc01bc01bea0006c005c004c01cc01cc01cc01cc01ce00730073801ce0073007700730073
theorem cn2231 : gSafe mask 38 38 tn2231 891 1728=true := by decide +kernel
noncomputable def tn2232 : NCover := tree 0x10f77
theorem cn2232 : gSafe mask 38 38 tn2232 151 864=true := by decide +kernel
noncomputable def tn2234 : NCover := tree 0x143a2d83a4c3a4c3a4e0fff0fff0fff
theorem cn2234 : gSafe mask 38 38 tn2234 583 1728=true := by decide +kernel
noncomputable def tn2236 : NCover := tree 0x160e9783a5c3a5c3a5c3a5e1003510070ec750eb3100b8400e1003100310271003950eb70ebb43acc402d0ec7100710031003
theorem cn2236 : gSafe mask 38 38 tn2236 1447 3456=true := by decide +kernel
noncomputable def tn2237 : NCover := tree 0x158403d43c1c403d4403d0f030eff8403c403e50feb100f5100f100f0feb100f100f5583fac3fae10230feb0feb100f8403c403d100f101b50eff0f03100f43c1c403e0f730f730f7360ee30ee30ee360ecb0ecb0ecb90ecf50ed70ed383b6c404c3b6c404d43f6d0fdf0fe360edb0edb83b6c405c3b6d0ed70fd7
theorem cn2237 : gSafe mask 38 38 tn2237 3175 3456=true := by decide +kernel
noncomputable def tn2238 : NCover := tree 0x1560e8b0e8b0e8b90e9311e311e311e38476c476d8476d0e9711df11db50ee34475c3b2d11d30f730f77
theorem cn2238 : gSafe mask 38 38 tn2238 55 432=true := by decide +kernel
noncomputable def tn2239 : NCover := tree 0x611eb511db4479c3a2c3ddd0f774476d0e8b11e7
theorem cn2239 : gSafe mask 38 38 tn2239 199 432=true := by decide +kernel
noncomputable def tn2240 : NCover := tree 0x158476d58476c476c476c3dcd58476c476c476e11db8476c476c476c476c3b2c3b8e11db11db68476e11db8476c476e11db11db11db11db11db11db11db0e9711db65121ba121712130897120f0482c481c480c3a4d0e93a01c0c005c005d5e0343e3d0f8743e1c496d50f874496c3e1c3e3d780c47cc47bc487e0e8b0e8b0e8b0f77
theorem cn2240 : gSafe mask 38 38 tn2240 343 432=true := by decide +kernel
noncomputable def tn2241 : NCover := tree 0x54659c6e2d555193f464fd193f464fd1a13193f193f193f193f193f46d4c652d19631b57
theorem cn2241 : gSafe mask 38 38 tn2241 2175 5184=true := by decide +kernel
noncomputable def tn2242 : NCover := tree 0x14647d61b5b1493852fc530c6d6c63ed68524c524c524d4639d18e3518af462cc6d9c6d8d54613d184b184718434615c614c062f0017185b54649c648d4614c615ea1b8f14bf14bf14bf14bf14c35184f4611c612c610d18e751b638530e14bf14bf852fc52fc6e3d462cc6d9c62bc638d18f7463cd18eb18ef183f
theorem cn2242 : gSafe mask 38 38 tn2242 4767 5184=true := by decide +kernel
noncomputable def tn2243 : NCover := tree 0x54defc652d637bb37bb37bb8994c994c994d562667266726678deccdeccdecda38e738e79130d130e44c344c344c305d5c005c005ce39d8e38ce38ce38e265f265f265f637ab37ab37ab8685c685c685d8dedcdedcdede265726572657
theorem cn2243 : gSafe mask 38 38 tn2243 5119 20736=true := by decide +kernel
noncomputable def tn2244 : NCover := tree 0x14658d550c8d4323541dff1d2b1df752dbf077fc89dc77dc1dff22771df710cbc512d0cad1aa74327431f43334de6d8175700170017845130017001705a9c005c005d4fee44c367db59f7d67ef67e3510cfc54cd0cad10d0c54cd0cac433f1533432b433b
theorem cn2244 : gSafe mask 38 38 tn2244 15487 20736=true := by decide +kernel
noncomputable def t31 : NCover := tree 0x60b375401bd500a34020b001702074177c176e82cbc2cac2cbc2cbc2cac026d5682cbc2cbc2c7c2c7c2cbc007d80143001700130b2f82cbc2cbc2ccd002382c8e0b230b2f0b2f0b2f400fe82c6c2cbc2cbc2cbc2c6d006b5401430017001301fbc1fac03ec018d4015e0b2f0b2760b270b2f0b2f00e7a0b270b2f0b2f0b270b2f04634118d42cac01bd42c9c01ad54008c2c8c01430017001342c7c007d0b1b003f
theorem c31 : gSafe mask 38 38 t31 411 432=true := by decide +kernel
noncomputable def tn2245 : NCover := tree 0x510c6c005c65bd1c071c03
theorem cn2245 : gSafe mask 38 38 tn2245 20671 82944=true := by decide +kernel
noncomputable def tn2248 : NCover := tree 0x61144c005c005d18bc16a700170017
theorem cn2248 : gSafe mask 38 38 tn2248 62143 497664=true := by decide +kernel
noncomputable def tn2251 : NCover := tree 0x1859b35ac762c75567549b
theorem cn2251 : gSafe mask 38 38 tn2251 228031 4478976=true := by decide +kernel
noncomputable def tn2253 : NCover := tree 0x5634f457f300173d676353
theorem cn2253 : gSafe mask 38 38 tn2253 3214015 4478976=true := by decide +kernel
noncomputable def tn2254 : NCover := tree 0x144c3
theorem cn2254 : gSafe mask 38 38 tn2254 725695 1492992=true := by decide +kernel
noncomputable def tn2255 : NCover := tree 0x562df457f300173d6743d63000b3d5f3c3b
theorem cn2255 : gSafe mask 38 38 tn2255 1223359 1492992=true := by decide +kernel
noncomputable def tn2256 : NCover := tree 0x1918dd181e463746374637
theorem cn2256 : gSafe mask 38 38 tn2256 393919 497664=true := by decide +kernel
noncomputable def tn2258 : NCover := tree 0x51f33a0fd5c005cfd4c3f5700173f5344c30fd5c005cfd4c175700170017
theorem cn2258 : gSafe mask 38 38 tn2258 145087 331776=true := by decide +kernel
noncomputable def tn2262 : NCover := tree 0x605a9c005c005d18bc451300170017
theorem cn2262 : gSafe mask 38 38 tn2262 310975 3981312=true := by decide +kernel
noncomputable def tn2263 : NCover := tree 0x14637
theorem cn2263 : gSafe mask 38 38 tn2263 1638079 3981312=true := by decide +kernel
noncomputable def tn2265 : NCover := tree 0x144c3
theorem cn2265 : gSafe mask 38 38 tn2265 2965183 11943936=true := by decide +kernel
noncomputable def tn2267 : NCover := tree 0x54599f582763631667c000d8d8d63378466f00170017165cc005d8cfd0006c005d955d4293428f
theorem cn2267 : gSafe mask 38 38 tn2267 10927807 11943936=true := by decide +kernel
noncomputable def tn2268 : NCover := tree 0x162e3
theorem cn2268 : gSafe mask 38 38 tn2268 974527 1327104=true := by decide +kernel
noncomputable def tn2269 : NCover := tree 0x51f1b51f2ba81f2700171f2346374637460707c9c005c7c8c1f2700171f23a07c9c005c7c8c1f2700171f2307c9c005c7c8d130c1f2700171f231f1f
theorem cn2269 : gSafe mask 38 38 tn2269 642751 663552=true := by decide +kernel
noncomputable def t147 : NCover := tree 0x540e3b0017001740e3b001700175249d555249d49275549275249d549275249d5249d5249d54927549275249d55249d5249d4927524ad492b55492b55492b5492b5492b9249e4927492749279249d249d249d24ad24ad24ad24ad24ad24ad24ad24ad249d249d249d249d249d249d249d249d249d249d249d249d249d249d249d249d249d249d249c0e3b00170017
theorem c147 : gSafe mask 38 38 t147 31231 124416=true := by decide +kernel
noncomputable def t20 : NCover := tree 0x568119c119e04670467811fc119c119e8119e811dc119c119c119c119c119c119c119e8119e0467046b04670467046704676006f006f006f811ed604670467a04670467046b046704674028e04678119c119c046f001702070467009b9009b58046f001702070467046700a38119e011cc005c089c119c119c119c119c119e046304630463
theorem c20 : gSafe mask 38 38 t20 75 432=true := by decide +kernel
noncomputable def t152 : NCover := tree 0x155992fbd2fbc4b9b00174b9784b9b00174b974beb4beb8225e4be74be34bdf4bdb92f4d2f4e4bd74bd34bcf54bcb84bc7000b3cb712f1c002cf2dc4bc7000b3cb74aff196792efe4bbf4bbf92efd2efe4bbf12e6c005d2e5d2efe4bbf92efe4bbfa4bbf519634bbf07c9c005d2f0d2efd2efd2efd2efd2efd2efd6a44bbb4bb74bb352ebc3a2301c74bab4ba74ba308974b9f12e6c005d2e5d2e4d18fb4b8b191f
theorem c152 : gSafe mask 38 38 t152 991 2592=true := by decide +kernel
noncomputable def t154 : NCover := tree 0x144d3d633474c4f4c4f65313d4c4f5313c4edea55313c4edd313d313d314e4c534c534bcf4c534c4f5313d44edd313d313d5313d4c4f13b74c4f4d00d44edc4eee4c4f4c4f40143001714034537c538e9313d4c4f4c4f4c4f4c4f9313d313d313d84d6c4d6c4d6e516071603340b4d02d16071603516031607340b
theorem c154 : gSafe mask 38 38 t154 559 864=true := by decide +kernel
noncomputable def t15 : NCover := tree 0x15a02a702c302c380b0e02c302c300adc005c004c0b0c0b0c01bd680afe02bf02bf00adc005c004c0afe02a702bf02bf02bf006b5680aec0a9c0aec0aee02bb02bb02af001f600adc005c004e02af02b302b380acc0a9c0acd002380aae02ab02a702ab80abc0aac0aad003fa029f02a7029f80a7c007f001702a3029f029f
theorem c15 : gSafe mask 38 38 t15 1179 2592=true := by decide +kernel
noncomputable def t37 : NCover := tree 0x168118c118c118c118e046304630463a5006f9839dc39dc39dc026c39dc39de0e770e77a839ec39dc39dc39dc39dc39dc39dc39dc39de6839de0e770e77839de0e770e830e770e770e770e770e7760e770e7760e770e7f0e77009b006f0e770e770e77
theorem c37 : gSafe mask 38 38 t37 91 144=true := by decide +kernel
noncomputable def t28 : NCover := tree 0x560857085b60857085f08575001f8217c215c215d8215c217c215d8215c217c215c008d5a08570857085f085b085760857085b085700576085b085708570063006b6085b54028c020b001702070857009b0857006f
theorem c28 : gSafe mask 38 38 t28 699 2592=true := by decide +kernel
noncomputable def t151 : NCover := tree 0x14647d5463fd2e3e4b8b4b8b4b8b18fba828eb00170017a125cc005c005d259d256c494f00170017493f493792abe9281c4a33001700174b87a4b4b49d34b8349cb927fc49f7001700171277c005c005e1291c005c005c4a3b001700174b7f49bf4b7b4b77492f
theorem c151 : gSafe mask 38 38 t151 2719 5184=true := by decide +kernel
noncomputable def t114 : NCover := tree 0x154ed3c4d6d4eccd3403513bb13b7514df14e35389f50050c005c500c0143001714034e25ce26d173717333347134f
theorem c114 : gSafe mask 38 38 t114 2383 2592=true := by decide +kernel
noncomputable def t148 : NCover := tree 0x65265337bb924be492f524bc493300170017492f492f492f924bd24be492f492f924bc070300170017492f
theorem c148 : gSafe mask 38 38 t148 72703 124416=true := by decide +kernel
noncomputable def t70 : NCover := tree 0x54703c647c1c0b00170017
theorem c70 : gSafe mask 38 38 t70 1599 2592=true := by decide +kernel
noncomputable def t143 : NCover := tree 0x519635248c491f491b4917
theorem c143 : gSafe mask 38 38 t143 127 20736=true := by decide +kernel
noncomputable def t145 : NCover := tree 0x537bf194b
theorem c145 : gSafe mask 38 38 t145 10495 41472=true := by decide +kernel
noncomputable def t2 : NCover := tree 0x10003
theorem c2 : gSafe mask 38 38 t2 2 2=true := by decide +kernel
noncomputable def t6 : NCover := tree 0x10007
theorem c6 : gSafe mask 38 38 t6 3 16=true := by decide +kernel
noncomputable def t8 : NCover := tree 0x1000b
theorem c8 : gSafe mask 38 38 t8 11 48=true := by decide +kernel
noncomputable def t18 : NCover := tree 0x10463
theorem c18 : gSafe mask 38 38 t18 171 288=true := by decide +kernel
noncomputable def t26 : NCover := tree 0x10463
theorem c26 : gSafe mask 38 38 t26 267 864=true := by decide +kernel
noncomputable def t38 : NCover := tree 0x10e87
theorem c38 : gSafe mask 38 38 t38 139 144=true := by decide +kernel
noncomputable def t47 : NCover := tree 0x10e87
theorem c47 : gSafe mask 38 38 t47 103 144=true := by decide +kernel
noncomputable def t48 : NCover := tree 0x1000b
theorem c48 : gSafe mask 38 38 t48 23 48=true := by decide +kernel
noncomputable def t97 : NCover := tree 0x10e87
theorem c97 : gSafe mask 38 38 t97 31 144=true := by decide +kernel
noncomputable def t129 : NCover := tree 0x11967
theorem c129 : gSafe mask 38 38 t129 10303 20736=true := by decide +kernel
noncomputable def t157 : NCover := tree 0x1000b
theorem c157 : gSafe mask 38 38 t157 47 48=true := by decide +kernel
noncomputable def t158 : NCover := tree 0x12c0b
theorem c158 : gSafe mask 38 38 t158 5 4=true := by decide +kernel
end CollatzConjecture.TriplingEightCommonIntervalData
