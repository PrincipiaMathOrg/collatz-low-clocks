import Collatz.Community.Ledger.Row314Shared54Grants24B00
import Collatz.Community.Ledger.Row314Shared54Grants24B01
import Collatz.Community.Ledger.Row314Shared54Grants24B02
import Collatz.Community.Ledger.Row314Shared54Grants24B03
import Collatz.Community.Ledger.Row314Shared54Grants24B04
import Collatz.Community.Ledger.Row314Shared54Grants24B05
import Collatz.Community.Ledger.Row314Shared54Grants24B06
import Collatz.Community.Ledger.Row314Shared54Grants24B07
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_105_6561 : Span 105 6561 := trits (r:=105) (m:=6561) grant1946 grant1947 grant1945

theorem part_4479_6561 : Span 4479 6561 := trits (r:=4479) (m:=6561) grant1949 grant1950 grant1951

theorem part_105_2187 : Span 105 2187 := trits (r:=105) (m:=2187) part_105_6561 grant1948 part_4479_6561

theorem part_3021_19683 : Span 3021 19683 := trits (r:=3021) (m:=19683) grant1955 grant1956 grant1954

theorem part_3021_6561 : Span 3021 6561 := trits (r:=3021) (m:=6561) part_3021_19683 grant1957 grant5732

theorem part_834_2187 : Span 834 2187 := trits (r:=834) (m:=2187) grant1953 part_3021_6561 grant1952

theorem part_1563_19683 : Span 1563 19683 := trits (r:=1563) (m:=19683) grant1927 grant1925 grant1926

theorem part_8124_19683 : Span 8124 19683 := trits (r:=8124) (m:=19683) grant1928 grant1929 grant1930

theorem part_1563_6561 : Span 1563 6561 := trits (r:=1563) (m:=6561) part_1563_19683 part_8124_19683 grant1924

theorem part_10311_19683 : Span 10311 19683 := trits (r:=10311) (m:=19683) grant1933 grant1931 grant1932

theorem part_16872_19683 : Span 16872 19683 := trits (r:=16872) (m:=19683) grant1934 grant1935 grant1936

theorem part_3750_6561 : Span 3750 6561 := trits (r:=3750) (m:=6561) grant1937 part_10311_19683 part_16872_19683

theorem part_5937_19683 : Span 5937 19683 := trits (r:=5937) (m:=19683) grant1940 grant1938 grant1939

theorem part_19059_19683 : Span 19059 19683 := trits (r:=19059) (m:=19683) grant1943 grant1944 grant1942

theorem part_5937_6561 : Span 5937 6561 := trits (r:=5937) (m:=6561) part_5937_19683 grant1941 part_19059_19683

theorem part_1563_2187 : Span 1563 2187 := trits (r:=1563) (m:=2187) part_1563_6561 part_3750_6561 part_5937_6561

theorem part_105_729 : Span 105 729 := trits (r:=105) (m:=729) part_105_2187 part_834_2187 part_1563_2187

theorem part_20760_59049 : Span 20760 59049 := trits (r:=20760) (m:=59049) grant5960 grant5961 grant5959

theorem part_1077_19683 : Span 1077 19683 := trits (r:=1077) (m:=19683) grant5918 part_20760_59049 grant5919

theorem part_14199_19683 : Span 14199 19683 := trits (r:=14199) (m:=19683) grant1961 grant1959 grant1960

theorem part_1077_6561 : Span 1077 6561 := trits (r:=1077) (m:=6561) part_1077_19683 grant1958 part_14199_19683

theorem part_16386_19683 : Span 16386 19683 := trits (r:=16386) (m:=19683) grant1964 grant1965 grant1966

theorem part_3264_6561 : Span 3264 6561 := trits (r:=3264) (m:=6561) grant1962 grant1963 part_16386_19683

theorem part_5451_6561 : Span 5451 6561 := trits (r:=5451) (m:=6561) grant1968 grant1969 grant1967

theorem part_1077_2187 : Span 1077 2187 := trits (r:=1077) (m:=2187) part_1077_6561 part_3264_6561 part_5451_6561

theorem part_348_729 : Span 348 729 := trits (r:=348) (m:=729) grant1971 part_1077_2187 grant1970

theorem part_1320_6561 : Span 1320 6561 := trits (r:=1320) (m:=6561) grant1921 grant1922 grant1920

theorem part_1320_2187 : Span 1320 2187 := trits (r:=1320) (m:=2187) part_1320_6561 grant1923 grant1919

theorem part_4236_6561 : Span 4236 6561 := trits (r:=4236) (m:=6561) grant1915 grant1916 grant1914

theorem part_2049_2187 : Span 2049 2187 := trits (r:=2049) (m:=2187) grant1913 part_4236_6561 grant1917

theorem part_591_729 : Span 591 729 := trits (r:=591) (m:=729) grant1918 part_1320_2187 part_2049_2187

theorem part_105_243 : Span 105 243 := trits (r:=105) (m:=243) part_105_729 part_348_729 part_591_729

theorem part_13308_19683 : Span 13308 19683 := trits (r:=13308) (m:=19683) grant2025 grant2026 grant2024

theorem part_186_6561 : Span 186 6561 := trits (r:=186) (m:=6561) grant2022 grant2023 part_13308_19683

theorem part_2373_6561 : Span 2373 6561 := trits (r:=2373) (m:=6561) grant2018 grant2016 grant2017

theorem part_4560_6561 : Span 4560 6561 := trits (r:=4560) (m:=6561) grant2019 grant2020 grant2021

theorem part_186_2187 : Span 186 2187 := trits (r:=186) (m:=2187) part_186_6561 part_2373_6561 part_4560_6561

theorem part_915_6561 : Span 915 6561 := trits (r:=915) (m:=6561) grant2011 grant2009 grant2010

theorem part_3102_6561 : Span 3102 6561 := trits (r:=3102) (m:=6561) grant2012 grant2013 grant2014

theorem part_915_2187 : Span 915 2187 := trits (r:=915) (m:=2187) part_915_6561 part_3102_6561 grant5700

theorem part_186_729 : Span 186 729 := trits (r:=186) (m:=729) part_186_2187 part_915_2187 grant2015

theorem part_1158_6561 : Span 1158 6561 := trits (r:=1158) (m:=6561) grant1986 grant1987 grant1985

theorem part_3345_19683 : Span 3345 19683 := trits (r:=3345) (m:=19683) grant1976 grant1977 grant1978

theorem part_9906_19683 : Span 9906 19683 := trits (r:=9906) (m:=19683) grant6007 grant1980 grant1979

theorem part_3345_6561 : Span 3345 6561 := trits (r:=3345) (m:=6561) part_3345_19683 part_9906_19683 grant1981

theorem part_5532_6561 : Span 5532 6561 := trits (r:=5532) (m:=6561) grant1983 grant1984 grant1982

theorem part_1158_2187 : Span 1158 2187 := trits (r:=1158) (m:=2187) part_1158_6561 part_3345_6561 part_5532_6561

theorem part_1887_2187 : Span 1887 2187 := trits (r:=1887) (m:=2187) grant1973 grant1974 grant1972

theorem part_429_729 : Span 429 729 := trits (r:=429) (m:=729) grant1975 part_1158_2187 part_1887_2187

theorem part_1401_19683 : Span 1401 19683 := trits (r:=1401) (m:=19683) grant1993 grant1994 grant1992

theorem part_1401_6561 : Span 1401 6561 := trits (r:=1401) (m:=6561) part_1401_19683 grant1995 grant1991

theorem part_5775_6561 : Span 5775 6561 := trits (r:=5775) (m:=6561) grant1989 grant1990 grant1988

theorem part_1401_2187 : Span 1401 2187 := trits (r:=1401) (m:=2187) part_1401_6561 grant1996 part_5775_6561

theorem part_2130_6561 : Span 2130 6561 := trits (r:=2130) (m:=6561) grant2007 grant2005 grant2006

theorem part_4317_19683 : Span 4317 19683 := trits (r:=4317) (m:=19683) grant2003 grant2001 grant2002

theorem part_56805_59049 : Span 56805 59049 := trits (r:=56805) (m:=59049) grant1999 grant5930 grant1998

theorem part_17439_19683 : Span 17439 19683 := trits (r:=17439) (m:=19683) grant2000 grant1997 part_56805_59049

theorem part_4317_6561 : Span 4317 6561 := trits (r:=4317) (m:=6561) part_4317_19683 grant2004 part_17439_19683

theorem part_2130_2187 : Span 2130 2187 := trits (r:=2130) (m:=2187) part_2130_6561 part_4317_6561 grant5552

theorem part_672_729 : Span 672 729 := trits (r:=672) (m:=729) grant2008 part_1401_2187 part_2130_2187

theorem part_186_243 : Span 186 243 := trits (r:=186) (m:=243) part_186_729 part_429_729 part_672_729

theorem part_24_81 : Span 24 81 := trits (r:=24) (m:=81) grant1912 part_105_243 part_186_243

theorem part_1509_6561 : Span 1509 6561 := trits (r:=1509) (m:=6561) grant1815 grant1816 grant1817

theorem part_1509_2187 : Span 1509 2187 := trits (r:=1509) (m:=2187) part_1509_6561 grant1818 grant1819

theorem part_51_729 : Span 51 729 := trits (r:=51) (m:=729) grant5508 grant1814 part_1509_2187

theorem part_1752_2187 : Span 1752 2187 := trits (r:=1752) (m:=2187) grant1823 grant1824 grant1822

theorem part_294_729 : Span 294 729 := trits (r:=294) (m:=729) grant1820 grant1821 part_1752_2187

theorem part_51_243 : Span 51 243 := trits (r:=51) (m:=243) part_51_729 part_294_729 grant1813

theorem part_861_2187 : Span 861 2187 := trits (r:=861) (m:=2187) grant1765 grant1766 grant1764

theorem part_1590_6561 : Span 1590 6561 := trits (r:=1590) (m:=6561) grant1756 grant1757 grant1758

theorem part_5964_6561 : Span 5964 6561 := trits (r:=5964) (m:=6561) grant1762 grant1760 grant1761

theorem part_1590_2187 : Span 1590 2187 := trits (r:=1590) (m:=2187) part_1590_6561 grant1759 part_5964_6561

theorem part_132_729 : Span 132 729 := trits (r:=132) (m:=729) grant1763 part_861_2187 part_1590_2187

theorem part_375_729 : Span 375 729 := trits (r:=375) (m:=729) grant1768 grant1767 grant5519

theorem part_14469_19683 : Span 14469 19683 := trits (r:=14469) (m:=19683) grant1777 grant1775 grant1776

theorem part_1347_6561 : Span 1347 6561 := trits (r:=1347) (m:=6561) grant1773 grant1774 part_14469_19683

theorem part_10095_19683 : Span 10095 19683 := trits (r:=10095) (m:=19683) grant1781 grant1779 grant1780

theorem part_3534_6561 : Span 3534 6561 := trits (r:=3534) (m:=6561) grant1778 part_10095_19683 grant5873

theorem part_5721_6561 : Span 5721 6561 := trits (r:=5721) (m:=6561) grant1770 grant1771 grant1772

theorem part_1347_2187 : Span 1347 2187 := trits (r:=1347) (m:=2187) part_1347_6561 part_3534_6561 part_5721_6561

theorem part_2076_2187 : Span 2076 2187 := trits (r:=2076) (m:=2187) grant1784 grant1782 grant1783

theorem part_618_729 : Span 618 729 := trits (r:=618) (m:=729) grant1769 part_1347_2187 part_2076_2187

theorem part_132_243 : Span 132 243 := trits (r:=132) (m:=243) part_132_729 part_375_729 part_618_729

theorem part_213_6561 : Span 213 6561 := trits (r:=213) (m:=6561) grant1811 grant1809 grant1810

theorem part_213_2187 : Span 213 2187 := trits (r:=213) (m:=2187) part_213_6561 grant1808 grant5693

theorem part_3129_19683 : Span 3129 19683 := trits (r:=3129) (m:=19683) grant1802 grant1803 grant1804

theorem part_9690_19683 : Span 9690 19683 := trits (r:=9690) (m:=19683) grant1800 grant1798 grant1799

theorem part_3129_6561 : Span 3129 6561 := trits (r:=3129) (m:=6561) part_3129_19683 part_9690_19683 grant1801

theorem part_11877_59049 : Span 11877 59049 := trits (r:=11877) (m:=59049) grant5931 grant5962 grant5963

theorem part_31560_59049 : Span 31560 59049 := trits (r:=31560) (m:=59049) grant5928 grant5964 grant5965

theorem part_11877_19683 : Span 11877 19683 := trits (r:=11877) (m:=19683) part_11877_59049 part_31560_59049 grant5436

theorem part_5316_6561 : Span 5316 6561 := trits (r:=5316) (m:=6561) grant1796 part_11877_19683 grant1795

theorem part_942_2187 : Span 942 2187 := trits (r:=942) (m:=2187) grant1797 part_3129_6561 part_5316_6561

theorem part_1671_2187 : Span 1671 2187 := trits (r:=1671) (m:=2187) grant1807 grant1805 grant1806

theorem part_213_729 : Span 213 729 := trits (r:=213) (m:=729) part_213_2187 part_942_2187 part_1671_2187

theorem part_5073_19683 : Span 5073 19683 := trits (r:=5073) (m:=19683) grant1792 grant1790 grant1791

theorem part_5073_6561 : Span 5073 6561 := trits (r:=5073) (m:=6561) part_5073_19683 grant1793 grant1789

theorem part_699_2187 : Span 699 2187 := trits (r:=699) (m:=2187) grant1794 grant1788 part_5073_6561

theorem part_2157_2187 : Span 2157 2187 := trits (r:=2157) (m:=2187) grant1787 grant1786 grant5543

theorem part_699_729 : Span 699 729 := trits (r:=699) (m:=729) part_699_2187 grant1785 part_2157_2187

theorem part_213_243 : Span 213 243 := trits (r:=213) (m:=243) part_213_729 grant1812 part_699_729

theorem part_51_81 : Span 51 81 := trits (r:=51) (m:=81) part_51_243 part_132_243 part_213_243

theorem part_2508_6561 : Span 2508 6561 := trits (r:=2508) (m:=6561) grant1826 grant5902 grant1827

theorem part_4695_6561 : Span 4695 6561 := trits (r:=4695) (m:=6561) grant1829 grant1830 grant1828

theorem part_321_2187 : Span 321 2187 := trits (r:=321) (m:=2187) grant1831 part_2508_6561 part_4695_6561

theorem part_3237_6561 : Span 3237 6561 := trits (r:=3237) (m:=6561) grant1834 grant1835 grant1833

theorem part_1050_2187 : Span 1050 2187 := trits (r:=1050) (m:=2187) grant1832 part_3237_6561 grant5625

theorem part_1779_2187 : Span 1779 2187 := trits (r:=1779) (m:=2187) grant1837 grant1838 grant1836

theorem part_321_729 : Span 321 729 := trits (r:=321) (m:=729) part_321_2187 part_1050_2187 part_1779_2187

theorem part_78_243 : Span 78 243 := trits (r:=78) (m:=243) grant1825 part_321_729 grant1839

theorem part_8907_19683 : Span 8907 19683 := trits (r:=8907) (m:=19683) grant1849 grant1850 grant1848

theorem part_2346_6561 : Span 2346 6561 := trits (r:=2346) (m:=6561) grant1847 part_8907_19683 grant1851

theorem part_159_2187 : Span 159 2187 := trits (r:=159) (m:=2187) grant1846 part_2346_6561 grant1852

theorem part_888_2187 : Span 888 2187 := trits (r:=888) (m:=2187) grant1853 grant1854 grant5966

theorem part_1617_6561 : Span 1617 6561 := trits (r:=1617) (m:=6561) grant1867 grant1868 grant1866

theorem part_16926_19683 : Span 16926 19683 := trits (r:=16926) (m:=19683) grant1857 grant1858 grant1856

theorem part_3804_6561 : Span 3804 6561 := trits (r:=3804) (m:=6561) grant5740 grant1855 part_16926_19683

theorem part_12552_19683 : Span 12552 19683 := trits (r:=12552) (m:=19683) grant1864 grant1865 grant1863

theorem part_19113_19683 : Span 19113 19683 := trits (r:=19113) (m:=19683) grant1859 grant1860 grant1861

theorem part_5991_6561 : Span 5991 6561 := trits (r:=5991) (m:=6561) grant1862 part_12552_19683 part_19113_19683

theorem part_1617_2187 : Span 1617 2187 := trits (r:=1617) (m:=2187) part_1617_6561 part_3804_6561 part_5991_6561

theorem part_159_729 : Span 159 729 := trits (r:=159) (m:=729) part_159_2187 part_888_2187 part_1617_2187

theorem part_1131_2187 : Span 1131 2187 := trits (r:=1131) (m:=2187) grant1881 grant1879 grant1880

theorem part_1860_6561 : Span 1860 6561 := trits (r:=1860) (m:=6561) grant1875 grant1876 grant1874

theorem part_12795_19683 : Span 12795 19683 := trits (r:=12795) (m:=19683) grant1872 grant1873 grant1871

theorem part_6234_6561 : Span 6234 6561 := trits (r:=6234) (m:=6561) grant1870 part_12795_19683 grant1869

theorem part_1860_2187 : Span 1860 2187 := trits (r:=1860) (m:=2187) part_1860_6561 grant1877 part_6234_6561

theorem part_402_729 : Span 402 729 := trits (r:=402) (m:=729) grant1878 part_1131_2187 part_1860_2187

theorem part_645_6561 : Span 645 6561 := trits (r:=645) (m:=6561) grant1840 grant1841 grant5793

theorem part_2832_6561 : Span 2832 6561 := trits (r:=2832) (m:=6561) grant5766 grant5758 grant1842

theorem part_645_2187 : Span 645 2187 := trits (r:=645) (m:=2187) part_645_6561 part_2832_6561 grant1843

theorem part_645_729 : Span 645 729 := trits (r:=645) (m:=729) part_645_2187 grant1844 grant1845

theorem part_159_243 : Span 159 243 := trits (r:=159) (m:=243) part_159_729 part_402_729 part_645_729

theorem part_4614_19683 : Span 4614 19683 := trits (r:=4614) (m:=19683) grant1897 grant1898 grant1899

theorem part_11175_19683 : Span 11175 19683 := trits (r:=11175) (m:=19683) grant1901 grant1902 grant1900

theorem part_17736_19683 : Span 17736 19683 := trits (r:=17736) (m:=19683) grant1894 grant1895 grant1896

theorem part_4614_6561 : Span 4614 6561 := trits (r:=4614) (m:=6561) part_4614_19683 part_11175_19683 part_17736_19683

theorem part_240_2187 : Span 240 2187 := trits (r:=240) (m:=2187) grant1903 grant5635 part_4614_6561

theorem part_969_59049 : Span 969 59049 := trits (r:=969) (m:=59049) grant5972 grant5973 grant5974

theorem part_99384_177147 : Span 99384 177147 := trits (r:=99384) (m:=177147) grant5968 grant5969 grant5967

theorem part_40335_59049 : Span 40335 59049 := trits (r:=40335) (m:=59049) grant5971 part_99384_177147 grant5970

theorem part_969_19683 : Span 969 19683 := trits (r:=969) (m:=19683) part_969_59049 grant5442 part_40335_59049

theorem part_14091_19683 : Span 14091 19683 := trits (r:=14091) (m:=19683) grant1907 grant1905 grant1906

theorem part_969_6561 : Span 969 6561 := trits (r:=969) (m:=6561) part_969_19683 grant1904 part_14091_19683

theorem part_5343_6561 : Span 5343 6561 := trits (r:=5343) (m:=6561) grant1911 grant1909 grant1910

theorem part_969_2187 : Span 969 2187 := trits (r:=969) (m:=2187) part_969_6561 grant1908 part_5343_6561

theorem part_240_729 : Span 240 729 := trits (r:=240) (m:=729) part_240_2187 part_969_2187 grant1893

theorem part_1212_2187 : Span 1212 2187 := trits (r:=1212) (m:=2187) grant1885 grant1883 grant1884

theorem part_1941_2187 : Span 1941 2187 := trits (r:=1941) (m:=2187) grant1886 grant1887 grant1888

theorem part_483_729 : Span 483 729 := trits (r:=483) (m:=729) grant1882 part_1212_2187 part_1941_2187

theorem part_1455_2187 : Span 1455 2187 := trits (r:=1455) (m:=2187) grant1890 grant1891 grant1892

theorem part_726_729 : Span 726 729 := trits (r:=726) (m:=729) grant1889 part_1455_2187 grant5489

theorem part_240_243 : Span 240 243 := trits (r:=240) (m:=243) part_240_729 part_483_729 part_726_729

theorem part_78_81 : Span 78 81 := trits (r:=78) (m:=81) part_78_243 part_159_243 part_240_243

theorem part_24_27 : Span 24 27 := trits (r:=24) (m:=27) part_24_81 part_51_81 part_78_81

end CollatzConjecture.Row314Shared54Coupons
