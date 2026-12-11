module
public import Data
public import Stack
@[expose] public section
namespace Technical.Kernel
open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Alt
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def edge (a b : Fk) := decide (ValidPenPair oldPenRule bars a b)
def good (x y : Fk) : Prop := y.kind ≠ x.kind ∧ edge x y = true
theorem e0 : f1.kind ≠ f0.kind ∧ edge f0 f1 = true := by decide +kernel
theorem e1 : f2.kind ≠ f1.kind ∧ edge f1 f2 = true := by decide +kernel
theorem e2 : f3.kind ≠ f2.kind ∧ edge f2 f3 = true := by decide +kernel
theorem e3 : f4.kind ≠ f3.kind ∧ edge f3 f4 = true := by decide +kernel
theorem e4 : f5.kind ≠ f4.kind ∧ edge f4 f5 = true := by decide +kernel
theorem e5 : f6.kind ≠ f5.kind ∧ edge f5 f6 = true := by decide +kernel
theorem e6 : f7.kind ≠ f6.kind ∧ edge f6 f7 = true := by decide +kernel
theorem e7 : f8.kind ≠ f7.kind ∧ edge f7 f8 = true := by decide +kernel
theorem e8 : f9.kind ≠ f8.kind ∧ edge f8 f9 = true := by decide +kernel
theorem e9 : f10.kind ≠ f9.kind ∧ edge f9 f10 = true := by decide +kernel
theorem e10 : f11.kind ≠ f10.kind ∧ edge f10 f11 = true := by decide +kernel
theorem e11 : f12.kind ≠ f11.kind ∧ edge f11 f12 = true := by decide +kernel
theorem e12 : f13.kind ≠ f12.kind ∧ edge f12 f13 = true := by decide +kernel
theorem e13 : f14.kind ≠ f13.kind ∧ edge f13 f14 = true := by decide +kernel
theorem e14 : f15.kind ≠ f14.kind ∧ edge f14 f15 = true := by decide +kernel
theorem e15 : f16.kind ≠ f15.kind ∧ edge f15 f16 = true := by decide +kernel
theorem e16 : f17.kind ≠ f16.kind ∧ edge f16 f17 = true := by decide +kernel
theorem e17 : f18.kind ≠ f17.kind ∧ edge f17 f18 = true := by decide +kernel
theorem e18 : f19.kind ≠ f18.kind ∧ edge f18 f19 = true := by decide +kernel
theorem e19 : f20.kind ≠ f19.kind ∧ edge f19 f20 = true := by decide +kernel
theorem e20 : f21.kind ≠ f20.kind ∧ edge f20 f21 = true := by decide +kernel
theorem e21 : f22.kind ≠ f21.kind ∧ edge f21 f22 = true := by decide +kernel
theorem e22 : f23.kind ≠ f22.kind ∧ edge f22 f23 = true := by decide +kernel
theorem e23 : f24.kind ≠ f23.kind ∧ edge f23 f24 = true := by decide +kernel
theorem e24 : f25.kind ≠ f24.kind ∧ edge f24 f25 = true := by decide +kernel
theorem e25 : f26.kind ≠ f25.kind ∧ edge f25 f26 = true := by decide +kernel
theorem e26 : f27.kind ≠ f26.kind ∧ edge f26 f27 = true := by decide +kernel
theorem e27 : f28.kind ≠ f27.kind ∧ edge f27 f28 = true := by decide +kernel
theorem e28 : f29.kind ≠ f28.kind ∧ edge f28 f29 = true := by decide +kernel
theorem e29 : f30.kind ≠ f29.kind ∧ edge f29 f30 = true := by decide +kernel
theorem e30 : f31.kind ≠ f30.kind ∧ edge f30 f31 = true := by decide +kernel
theorem e31 : f32.kind ≠ f31.kind ∧ edge f31 f32 = true := by decide +kernel
theorem e32 : f33.kind ≠ f32.kind ∧ edge f32 f33 = true := by decide +kernel
theorem e33 : f34.kind ≠ f33.kind ∧ edge f33 f34 = true := by decide +kernel
theorem e34 : f35.kind ≠ f34.kind ∧ edge f34 f35 = true := by decide +kernel
theorem e35 : f36.kind ≠ f35.kind ∧ edge f35 f36 = true := by decide +kernel
theorem e36 : f37.kind ≠ f36.kind ∧ edge f36 f37 = true := by decide +kernel
theorem e37 : f38.kind ≠ f37.kind ∧ edge f37 f38 = true := by decide +kernel
theorem e38 : f39.kind ≠ f38.kind ∧ edge f38 f39 = true := by decide +kernel
theorem e39 : f40.kind ≠ f39.kind ∧ edge f39 f40 = true := by decide +kernel
theorem e40 : f41.kind ≠ f40.kind ∧ edge f40 f41 = true := by decide +kernel
theorem e41 : f42.kind ≠ f41.kind ∧ edge f41 f42 = true := by decide +kernel
theorem e42 : f43.kind ≠ f42.kind ∧ edge f42 f43 = true := by decide +kernel
theorem e43 : f44.kind ≠ f43.kind ∧ edge f43 f44 = true := by decide +kernel
theorem e44 : f45.kind ≠ f44.kind ∧ edge f44 f45 = true := by decide +kernel
theorem e45 : f46.kind ≠ f45.kind ∧ edge f45 f46 = true := by decide +kernel
theorem e46 : f47.kind ≠ f46.kind ∧ edge f46 f47 = true := by decide +kernel
theorem e47 : f48.kind ≠ f47.kind ∧ edge f47 f48 = true := by decide +kernel
theorem e48 : f49.kind ≠ f48.kind ∧ edge f48 f49 = true := by decide +kernel
theorem e49 : f50.kind ≠ f49.kind ∧ edge f49 f50 = true := by decide +kernel
theorem e50 : f51.kind ≠ f50.kind ∧ edge f50 f51 = true := by decide +kernel
theorem e51 : f52.kind ≠ f51.kind ∧ edge f51 f52 = true := by decide +kernel
theorem e52 : f53.kind ≠ f52.kind ∧ edge f52 f53 = true := by decide +kernel
theorem e53 : f54.kind ≠ f53.kind ∧ edge f53 f54 = true := by decide +kernel
theorem e54 : f55.kind ≠ f54.kind ∧ edge f54 f55 = true := by decide +kernel
theorem e55 : f56.kind ≠ f55.kind ∧ edge f55 f56 = true := by decide +kernel
theorem e56 : f57.kind ≠ f56.kind ∧ edge f56 f57 = true := by decide +kernel
theorem e57 : f58.kind ≠ f57.kind ∧ edge f57 f58 = true := by decide +kernel
theorem e58 : f59.kind ≠ f58.kind ∧ edge f58 f59 = true := by decide +kernel
theorem e59 : f60.kind ≠ f59.kind ∧ edge f59 f60 = true := by decide +kernel
theorem e60 : f61.kind ≠ f60.kind ∧ edge f60 f61 = true := by decide +kernel
theorem e61 : f62.kind ≠ f61.kind ∧ edge f61 f62 = true := by decide +kernel
theorem e62 : f63.kind ≠ f62.kind ∧ edge f62 f63 = true := by decide +kernel
theorem e63 : f64.kind ≠ f63.kind ∧ edge f63 f64 = true := by decide +kernel
theorem e64 : f65.kind ≠ f64.kind ∧ edge f64 f65 = true := by decide +kernel
theorem e65 : f66.kind ≠ f65.kind ∧ edge f65 f66 = true := by decide +kernel
theorem e66 : f67.kind ≠ f66.kind ∧ edge f66 f67 = true := by decide +kernel
theorem e67 : f68.kind ≠ f67.kind ∧ edge f67 f68 = true := by decide +kernel
theorem e68 : f69.kind ≠ f68.kind ∧ edge f68 f69 = true := by decide +kernel
theorem e69 : f70.kind ≠ f69.kind ∧ edge f69 f70 = true := by decide +kernel
theorem e70 : f71.kind ≠ f70.kind ∧ edge f70 f71 = true := by decide +kernel
theorem e71 : f72.kind ≠ f71.kind ∧ edge f71 f72 = true := by decide +kernel
theorem e72 : f73.kind ≠ f72.kind ∧ edge f72 f73 = true := by decide +kernel
theorem e73 : f74.kind ≠ f73.kind ∧ edge f73 f74 = true := by decide +kernel
theorem e74 : f75.kind ≠ f74.kind ∧ edge f74 f75 = true := by decide +kernel
theorem e75 : f76.kind ≠ f75.kind ∧ edge f75 f76 = true := by decide +kernel
theorem e76 : f77.kind ≠ f76.kind ∧ edge f76 f77 = true := by decide +kernel
theorem e77 : f78.kind ≠ f77.kind ∧ edge f77 f78 = true := by decide +kernel
theorem e78 : f79.kind ≠ f78.kind ∧ edge f78 f79 = true := by decide +kernel
theorem e79 : f80.kind ≠ f79.kind ∧ edge f79 f80 = true := by decide +kernel
theorem e80 : f81.kind ≠ f80.kind ∧ edge f80 f81 = true := by decide +kernel
theorem e81 : f82.kind ≠ f81.kind ∧ edge f81 f82 = true := by decide +kernel
theorem e82 : f83.kind ≠ f82.kind ∧ edge f82 f83 = true := by decide +kernel
theorem e83 : f84.kind ≠ f83.kind ∧ edge f83 f84 = true := by decide +kernel
theorem e84 : f85.kind ≠ f84.kind ∧ edge f84 f85 = true := by decide +kernel
theorem e85 : f86.kind ≠ f85.kind ∧ edge f85 f86 = true := by decide +kernel
theorem e86 : f87.kind ≠ f86.kind ∧ edge f86 f87 = true := by decide +kernel
theorem e87 : f88.kind ≠ f87.kind ∧ edge f87 f88 = true := by decide +kernel
theorem e88 : f89.kind ≠ f88.kind ∧ edge f88 f89 = true := by decide +kernel
theorem e89 : f90.kind ≠ f89.kind ∧ edge f89 f90 = true := by decide +kernel
theorem e90 : f91.kind ≠ f90.kind ∧ edge f90 f91 = true := by decide +kernel
theorem e91 : f92.kind ≠ f91.kind ∧ edge f91 f92 = true := by decide +kernel
theorem e92 : f93.kind ≠ f92.kind ∧ edge f92 f93 = true := by decide +kernel
theorem e93 : f94.kind ≠ f93.kind ∧ edge f93 f94 = true := by decide +kernel
theorem e94 : f95.kind ≠ f94.kind ∧ edge f94 f95 = true := by decide +kernel
theorem e95 : f96.kind ≠ f95.kind ∧ edge f95 f96 = true := by decide +kernel
theorem e96 : f97.kind ≠ f96.kind ∧ edge f96 f97 = true := by decide +kernel
theorem e97 : f98.kind ≠ f97.kind ∧ edge f97 f98 = true := by decide +kernel
theorem e98 : f99.kind ≠ f98.kind ∧ edge f98 f99 = true := by decide +kernel
theorem e99 : f100.kind ≠ f99.kind ∧ edge f99 f100 = true := by decide +kernel
theorem e100 : f101.kind ≠ f100.kind ∧ edge f100 f101 = true := by decide +kernel
theorem e101 : f102.kind ≠ f101.kind ∧ edge f101 f102 = true := by decide +kernel
theorem e102 : f103.kind ≠ f102.kind ∧ edge f102 f103 = true := by decide +kernel
theorem e103 : f104.kind ≠ f103.kind ∧ edge f103 f104 = true := by decide +kernel
theorem e104 : f105.kind ≠ f104.kind ∧ edge f104 f105 = true := by decide +kernel
theorem e105 : f106.kind ≠ f105.kind ∧ edge f105 f106 = true := by decide +kernel
theorem e106 : f107.kind ≠ f106.kind ∧ edge f106 f107 = true := by decide +kernel
theorem e107 : f108.kind ≠ f107.kind ∧ edge f107 f108 = true := by decide +kernel
theorem e108 : f109.kind ≠ f108.kind ∧ edge f108 f109 = true := by decide +kernel
theorem e109 : f110.kind ≠ f109.kind ∧ edge f109 f110 = true := by decide +kernel
theorem e110 : f111.kind ≠ f110.kind ∧ edge f110 f111 = true := by decide +kernel
theorem e111 : f112.kind ≠ f111.kind ∧ edge f111 f112 = true := by decide +kernel
theorem e112 : f113.kind ≠ f112.kind ∧ edge f112 f113 = true := by decide +kernel
theorem e113 : f114.kind ≠ f113.kind ∧ edge f113 f114 = true := by decide +kernel
theorem e114 : f115.kind ≠ f114.kind ∧ edge f114 f115 = true := by decide +kernel
theorem e115 : f116.kind ≠ f115.kind ∧ edge f115 f116 = true := by decide +kernel
theorem e116 : f117.kind ≠ f116.kind ∧ edge f116 f117 = true := by decide +kernel
theorem e117 : f118.kind ≠ f117.kind ∧ edge f117 f118 = true := by decide +kernel
theorem e118 : f119.kind ≠ f118.kind ∧ edge f118 f119 = true := by decide +kernel
theorem e119 : f120.kind ≠ f119.kind ∧ edge f119 f120 = true := by decide +kernel
theorem e120 : f121.kind ≠ f120.kind ∧ edge f120 f121 = true := by decide +kernel
theorem e121 : f122.kind ≠ f121.kind ∧ edge f121 f122 = true := by decide +kernel
theorem e122 : f123.kind ≠ f122.kind ∧ edge f122 f123 = true := by decide +kernel
theorem e123 : f124.kind ≠ f123.kind ∧ edge f123 f124 = true := by decide +kernel
theorem e124 : f125.kind ≠ f124.kind ∧ edge f124 f125 = true := by decide +kernel
theorem e125 : f126.kind ≠ f125.kind ∧ edge f125 f126 = true := by decide +kernel
theorem e126 : f127.kind ≠ f126.kind ∧ edge f126 f127 = true := by decide +kernel
theorem e127 : f128.kind ≠ f127.kind ∧ edge f127 f128 = true := by decide +kernel
theorem e128 : f129.kind ≠ f128.kind ∧ edge f128 f129 = true := by decide +kernel
theorem e129 : f130.kind ≠ f129.kind ∧ edge f129 f130 = true := by decide +kernel
theorem e130 : f131.kind ≠ f130.kind ∧ edge f130 f131 = true := by decide +kernel
theorem e131 : f132.kind ≠ f131.kind ∧ edge f131 f132 = true := by decide +kernel
theorem e132 : f133.kind ≠ f132.kind ∧ edge f132 f133 = true := by decide +kernel
theorem e133 : f134.kind ≠ f133.kind ∧ edge f133 f134 = true := by decide +kernel
theorem e134 : f135.kind ≠ f134.kind ∧ edge f134 f135 = true := by decide +kernel
theorem e135 : f136.kind ≠ f135.kind ∧ edge f135 f136 = true := by decide +kernel
theorem e136 : f137.kind ≠ f136.kind ∧ edge f136 f137 = true := by decide +kernel
theorem e137 : f138.kind ≠ f137.kind ∧ edge f137 f138 = true := by decide +kernel
theorem e138 : f139.kind ≠ f138.kind ∧ edge f138 f139 = true := by decide +kernel
theorem e139 : f140.kind ≠ f139.kind ∧ edge f139 f140 = true := by decide +kernel
theorem e140 : f141.kind ≠ f140.kind ∧ edge f140 f141 = true := by decide +kernel
theorem e141 : f142.kind ≠ f141.kind ∧ edge f141 f142 = true := by decide +kernel
theorem e142 : f143.kind ≠ f142.kind ∧ edge f142 f143 = true := by decide +kernel
theorem e143 : f144.kind ≠ f143.kind ∧ edge f143 f144 = true := by decide +kernel
theorem e144 : f145.kind ≠ f144.kind ∧ edge f144 f145 = true := by decide +kernel
theorem e145 : f146.kind ≠ f145.kind ∧ edge f145 f146 = true := by decide +kernel
theorem e146 : f147.kind ≠ f146.kind ∧ edge f146 f147 = true := by decide +kernel
theorem e147 : f148.kind ≠ f147.kind ∧ edge f147 f148 = true := by decide +kernel
theorem e148 : f149.kind ≠ f148.kind ∧ edge f148 f149 = true := by decide +kernel
theorem e149 : f150.kind ≠ f149.kind ∧ edge f149 f150 = true := by decide +kernel
theorem e150 : f151.kind ≠ f150.kind ∧ edge f150 f151 = true := by decide +kernel
theorem e151 : f152.kind ≠ f151.kind ∧ edge f151 f152 = true := by decide +kernel
theorem e152 : f153.kind ≠ f152.kind ∧ edge f152 f153 = true := by decide +kernel
theorem e153 : f154.kind ≠ f153.kind ∧ edge f153 f154 = true := by decide +kernel
theorem e154 : f155.kind ≠ f154.kind ∧ edge f154 f155 = true := by decide +kernel
theorem e155 : f156.kind ≠ f155.kind ∧ edge f155 f156 = true := by decide +kernel
theorem e156 : f157.kind ≠ f156.kind ∧ edge f156 f157 = true := by decide +kernel
theorem e157 : f158.kind ≠ f157.kind ∧ edge f157 f158 = true := by decide +kernel
theorem e158 : f159.kind ≠ f158.kind ∧ edge f158 f159 = true := by decide +kernel
theorem e159 : f160.kind ≠ f159.kind ∧ edge f159 f160 = true := by decide +kernel
theorem e160 : f161.kind ≠ f160.kind ∧ edge f160 f161 = true := by decide +kernel
theorem e161 : f162.kind ≠ f161.kind ∧ edge f161 f162 = true := by decide +kernel
theorem e162 : f163.kind ≠ f162.kind ∧ edge f162 f163 = true := by decide +kernel
theorem e163 : f164.kind ≠ f163.kind ∧ edge f163 f164 = true := by decide +kernel
theorem e164 : f165.kind ≠ f164.kind ∧ edge f164 f165 = true := by decide +kernel
theorem e165 : f166.kind ≠ f165.kind ∧ edge f165 f166 = true := by decide +kernel
theorem e166 : f167.kind ≠ f166.kind ∧ edge f166 f167 = true := by decide +kernel
theorem e167 : f168.kind ≠ f167.kind ∧ edge f167 f168 = true := by decide +kernel
theorem e168 : f169.kind ≠ f168.kind ∧ edge f168 f169 = true := by decide +kernel
theorem e169 : f170.kind ≠ f169.kind ∧ edge f169 f170 = true := by decide +kernel
theorem e170 : f171.kind ≠ f170.kind ∧ edge f170 f171 = true := by decide +kernel
theorem e171 : f172.kind ≠ f171.kind ∧ edge f171 f172 = true := by decide +kernel
theorem e172 : f173.kind ≠ f172.kind ∧ edge f172 f173 = true := by decide +kernel
theorem e173 : f174.kind ≠ f173.kind ∧ edge f173 f174 = true := by decide +kernel
theorem e174 : f175.kind ≠ f174.kind ∧ edge f174 f175 = true := by decide +kernel
theorem e175 : f176.kind ≠ f175.kind ∧ edge f175 f176 = true := by decide +kernel
theorem e176 : f177.kind ≠ f176.kind ∧ edge f176 f177 = true := by decide +kernel
theorem e177 : f178.kind ≠ f177.kind ∧ edge f177 f178 = true := by decide +kernel
theorem e178 : f179.kind ≠ f178.kind ∧ edge f178 f179 = true := by decide +kernel
theorem e179 : f180.kind ≠ f179.kind ∧ edge f179 f180 = true := by decide +kernel
theorem e180 : f181.kind ≠ f180.kind ∧ edge f180 f181 = true := by decide +kernel
theorem e181 : f182.kind ≠ f181.kind ∧ edge f181 f182 = true := by decide +kernel
theorem e182 : f183.kind ≠ f182.kind ∧ edge f182 f183 = true := by decide +kernel
theorem e183 : f184.kind ≠ f183.kind ∧ edge f183 f184 = true := by decide +kernel
theorem e184 : f185.kind ≠ f184.kind ∧ edge f184 f185 = true := by decide +kernel
theorem e185 : f186.kind ≠ f185.kind ∧ edge f185 f186 = true := by decide +kernel
theorem e186 : f187.kind ≠ f186.kind ∧ edge f186 f187 = true := by decide +kernel
theorem e187 : f188.kind ≠ f187.kind ∧ edge f187 f188 = true := by decide +kernel
theorem e188 : f189.kind ≠ f188.kind ∧ edge f188 f189 = true := by decide +kernel
theorem e189 : f190.kind ≠ f189.kind ∧ edge f189 f190 = true := by decide +kernel
theorem e190 : f191.kind ≠ f190.kind ∧ edge f190 f191 = true := by decide +kernel
theorem e191 : f192.kind ≠ f191.kind ∧ edge f191 f192 = true := by decide +kernel
theorem e192 : f193.kind ≠ f192.kind ∧ edge f192 f193 = true := by decide +kernel
theorem e193 : f194.kind ≠ f193.kind ∧ edge f193 f194 = true := by decide +kernel
theorem e194 : f195.kind ≠ f194.kind ∧ edge f194 f195 = true := by decide +kernel
theorem e195 : f196.kind ≠ f195.kind ∧ edge f195 f196 = true := by decide +kernel
theorem e196 : f197.kind ≠ f196.kind ∧ edge f196 f197 = true := by decide +kernel
theorem e197 : f198.kind ≠ f197.kind ∧ edge f197 f198 = true := by decide +kernel
theorem e198 : f199.kind ≠ f198.kind ∧ edge f198 f199 = true := by decide +kernel
theorem e199 : f200.kind ≠ f199.kind ∧ edge f199 f200 = true := by decide +kernel
theorem e200 : f201.kind ≠ f200.kind ∧ edge f200 f201 = true := by decide +kernel
theorem e201 : f202.kind ≠ f201.kind ∧ edge f201 f202 = true := by decide +kernel
theorem e202 : f203.kind ≠ f202.kind ∧ edge f202 f203 = true := by decide +kernel
theorem e203 : f204.kind ≠ f203.kind ∧ edge f203 f204 = true := by decide +kernel
theorem e204 : f205.kind ≠ f204.kind ∧ edge f204 f205 = true := by decide +kernel
theorem e205 : f206.kind ≠ f205.kind ∧ edge f205 f206 = true := by decide +kernel
theorem e206 : f207.kind ≠ f206.kind ∧ edge f206 f207 = true := by decide +kernel
theorem e207 : f208.kind ≠ f207.kind ∧ edge f207 f208 = true := by decide +kernel
theorem e208 : f209.kind ≠ f208.kind ∧ edge f208 f209 = true := by decide +kernel
theorem e209 : f210.kind ≠ f209.kind ∧ edge f209 f210 = true := by decide +kernel
theorem e210 : f211.kind ≠ f210.kind ∧ edge f210 f211 = true := by decide +kernel
theorem e211 : f212.kind ≠ f211.kind ∧ edge f211 f212 = true := by decide +kernel
theorem e212 : f213.kind ≠ f212.kind ∧ edge f212 f213 = true := by decide +kernel
theorem e213 : f214.kind ≠ f213.kind ∧ edge f213 f214 = true := by decide +kernel
theorem e214 : f215.kind ≠ f214.kind ∧ edge f214 f215 = true := by decide +kernel
theorem e215 : f216.kind ≠ f215.kind ∧ edge f215 f216 = true := by decide +kernel
theorem e216 : f217.kind ≠ f216.kind ∧ edge f216 f217 = true := by decide +kernel
theorem e217 : f218.kind ≠ f217.kind ∧ edge f217 f218 = true := by decide +kernel
theorem e218 : f219.kind ≠ f218.kind ∧ edge f218 f219 = true := by decide +kernel
theorem e219 : f220.kind ≠ f219.kind ∧ edge f219 f220 = true := by decide +kernel
theorem e220 : f221.kind ≠ f220.kind ∧ edge f220 f221 = true := by decide +kernel
theorem e221 : f222.kind ≠ f221.kind ∧ edge f221 f222 = true := by decide +kernel
theorem e222 : f223.kind ≠ f222.kind ∧ edge f222 f223 = true := by decide +kernel
theorem e223 : f224.kind ≠ f223.kind ∧ edge f223 f224 = true := by decide +kernel
theorem e224 : f225.kind ≠ f224.kind ∧ edge f224 f225 = true := by decide +kernel
theorem e225 : f226.kind ≠ f225.kind ∧ edge f225 f226 = true := by decide +kernel
theorem e226 : f227.kind ≠ f226.kind ∧ edge f226 f227 = true := by decide +kernel
theorem e227 : f228.kind ≠ f227.kind ∧ edge f227 f228 = true := by decide +kernel
theorem e228 : f229.kind ≠ f228.kind ∧ edge f228 f229 = true := by decide +kernel
theorem e229 : f230.kind ≠ f229.kind ∧ edge f229 f230 = true := by decide +kernel
theorem e230 : f231.kind ≠ f230.kind ∧ edge f230 f231 = true := by decide +kernel
theorem e231 : f232.kind ≠ f231.kind ∧ edge f231 f232 = true := by decide +kernel
theorem e232 : f233.kind ≠ f232.kind ∧ edge f232 f233 = true := by decide +kernel
theorem e233 : f234.kind ≠ f233.kind ∧ edge f233 f234 = true := by decide +kernel
theorem e234 : f235.kind ≠ f234.kind ∧ edge f234 f235 = true := by decide +kernel
theorem e235 : f236.kind ≠ f235.kind ∧ edge f235 f236 = true := by decide +kernel
theorem e236 : f237.kind ≠ f236.kind ∧ edge f236 f237 = true := by decide +kernel
theorem e237 : f238.kind ≠ f237.kind ∧ edge f237 f238 = true := by decide +kernel
theorem e238 : f239.kind ≠ f238.kind ∧ edge f238 f239 = true := by decide +kernel
theorem e239 : f240.kind ≠ f239.kind ∧ edge f239 f240 = true := by decide +kernel
theorem e240 : f241.kind ≠ f240.kind ∧ edge f240 f241 = true := by decide +kernel
theorem e241 : f242.kind ≠ f241.kind ∧ edge f241 f242 = true := by decide +kernel
theorem e242 : f243.kind ≠ f242.kind ∧ edge f242 f243 = true := by decide +kernel
theorem e243 : f244.kind ≠ f243.kind ∧ edge f243 f244 = true := by decide +kernel
theorem e244 : f245.kind ≠ f244.kind ∧ edge f244 f245 = true := by decide +kernel
theorem e245 : f246.kind ≠ f245.kind ∧ edge f245 f246 = true := by decide +kernel
theorem e246 : f247.kind ≠ f246.kind ∧ edge f246 f247 = true := by decide +kernel
theorem e247 : f248.kind ≠ f247.kind ∧ edge f247 f248 = true := by decide +kernel
theorem e248 : f249.kind ≠ f248.kind ∧ edge f248 f249 = true := by decide +kernel
theorem e249 : f250.kind ≠ f249.kind ∧ edge f249 f250 = true := by decide +kernel
theorem e250 : f251.kind ≠ f250.kind ∧ edge f250 f251 = true := by decide +kernel
theorem e251 : f252.kind ≠ f251.kind ∧ edge f251 f252 = true := by decide +kernel
theorem e252 : f253.kind ≠ f252.kind ∧ edge f252 f253 = true := by decide +kernel
theorem e253 : f254.kind ≠ f253.kind ∧ edge f253 f254 = true := by decide +kernel
theorem e254 : f255.kind ≠ f254.kind ∧ edge f254 f255 = true := by decide +kernel
theorem e255 : f256.kind ≠ f255.kind ∧ edge f255 f256 = true := by decide +kernel
theorem e256 : f257.kind ≠ f256.kind ∧ edge f256 f257 = true := by decide +kernel
theorem e257 : f258.kind ≠ f257.kind ∧ edge f257 f258 = true := by decide +kernel
theorem e258 : f259.kind ≠ f258.kind ∧ edge f258 f259 = true := by decide +kernel
theorem e259 : f260.kind ≠ f259.kind ∧ edge f259 f260 = true := by decide +kernel
theorem e260 : f261.kind ≠ f260.kind ∧ edge f260 f261 = true := by decide +kernel
theorem e261 : f262.kind ≠ f261.kind ∧ edge f261 f262 = true := by decide +kernel
theorem e262 : f263.kind ≠ f262.kind ∧ edge f262 f263 = true := by decide +kernel
theorem e263 : f264.kind ≠ f263.kind ∧ edge f263 f264 = true := by decide +kernel
theorem e264 : f265.kind ≠ f264.kind ∧ edge f264 f265 = true := by decide +kernel
theorem e265 : f266.kind ≠ f265.kind ∧ edge f265 f266 = true := by decide +kernel
theorem e266 : f267.kind ≠ f266.kind ∧ edge f266 f267 = true := by decide +kernel
theorem e267 : f268.kind ≠ f267.kind ∧ edge f267 f268 = true := by decide +kernel
theorem e268 : f269.kind ≠ f268.kind ∧ edge f268 f269 = true := by decide +kernel
theorem e269 : f270.kind ≠ f269.kind ∧ edge f269 f270 = true := by decide +kernel
theorem e270 : f271.kind ≠ f270.kind ∧ edge f270 f271 = true := by decide +kernel
theorem e271 : f272.kind ≠ f271.kind ∧ edge f271 f272 = true := by decide +kernel
theorem e272 : f273.kind ≠ f272.kind ∧ edge f272 f273 = true := by decide +kernel
theorem e273 : f274.kind ≠ f273.kind ∧ edge f273 f274 = true := by decide +kernel
theorem e274 : f275.kind ≠ f274.kind ∧ edge f274 f275 = true := by decide +kernel
theorem e275 : f276.kind ≠ f275.kind ∧ edge f275 f276 = true := by decide +kernel
theorem e276 : f277.kind ≠ f276.kind ∧ edge f276 f277 = true := by decide +kernel
theorem e277 : f278.kind ≠ f277.kind ∧ edge f277 f278 = true := by decide +kernel
theorem e278 : f279.kind ≠ f278.kind ∧ edge f278 f279 = true := by decide +kernel
theorem e279 : f280.kind ≠ f279.kind ∧ edge f279 f280 = true := by decide +kernel
theorem e280 : f281.kind ≠ f280.kind ∧ edge f280 f281 = true := by decide +kernel
theorem e281 : f282.kind ≠ f281.kind ∧ edge f281 f282 = true := by decide +kernel
theorem e282 : f283.kind ≠ f282.kind ∧ edge f282 f283 = true := by decide +kernel
theorem e283 : f284.kind ≠ f283.kind ∧ edge f283 f284 = true := by decide +kernel
theorem e284 : f285.kind ≠ f284.kind ∧ edge f284 f285 = true := by decide +kernel
theorem e285 : f286.kind ≠ f285.kind ∧ edge f285 f286 = true := by decide +kernel
theorem e286 : f287.kind ≠ f286.kind ∧ edge f286 f287 = true := by decide +kernel
theorem e287 : f288.kind ≠ f287.kind ∧ edge f287 f288 = true := by decide +kernel
theorem e288 : f289.kind ≠ f288.kind ∧ edge f288 f289 = true := by decide +kernel
theorem e289 : f290.kind ≠ f289.kind ∧ edge f289 f290 = true := by decide +kernel
theorem e290 : f291.kind ≠ f290.kind ∧ edge f290 f291 = true := by decide +kernel
theorem e291 : f292.kind ≠ f291.kind ∧ edge f291 f292 = true := by decide +kernel
theorem e292 : f293.kind ≠ f292.kind ∧ edge f292 f293 = true := by decide +kernel
theorem e293 : f294.kind ≠ f293.kind ∧ edge f293 f294 = true := by decide +kernel
theorem e294 : f295.kind ≠ f294.kind ∧ edge f294 f295 = true := by decide +kernel
theorem e295 : f296.kind ≠ f295.kind ∧ edge f295 f296 = true := by decide +kernel
theorem e296 : f297.kind ≠ f296.kind ∧ edge f296 f297 = true := by decide +kernel
theorem e297 : f298.kind ≠ f297.kind ∧ edge f297 f298 = true := by decide +kernel
theorem e298 : f299.kind ≠ f298.kind ∧ edge f298 f299 = true := by decide +kernel
theorem e299 : f300.kind ≠ f299.kind ∧ edge f299 f300 = true := by decide +kernel
theorem e300 : f301.kind ≠ f300.kind ∧ edge f300 f301 = true := by decide +kernel
theorem e301 : f302.kind ≠ f301.kind ∧ edge f301 f302 = true := by decide +kernel
theorem e302 : f303.kind ≠ f302.kind ∧ edge f302 f303 = true := by decide +kernel
theorem e303 : f304.kind ≠ f303.kind ∧ edge f303 f304 = true := by decide +kernel
theorem e304 : f305.kind ≠ f304.kind ∧ edge f304 f305 = true := by decide +kernel
theorem e305 : f306.kind ≠ f305.kind ∧ edge f305 f306 = true := by decide +kernel
theorem e306 : f307.kind ≠ f306.kind ∧ edge f306 f307 = true := by decide +kernel
theorem e307 : f308.kind ≠ f307.kind ∧ edge f307 f308 = true := by decide +kernel
theorem e308 : f309.kind ≠ f308.kind ∧ edge f308 f309 = true := by decide +kernel
theorem e309 : f310.kind ≠ f309.kind ∧ edge f309 f310 = true := by decide +kernel
theorem e310 : f311.kind ≠ f310.kind ∧ edge f310 f311 = true := by decide +kernel
theorem e311 : f312.kind ≠ f311.kind ∧ edge f311 f312 = true := by decide +kernel
theorem e312 : f313.kind ≠ f312.kind ∧ edge f312 f313 = true := by decide +kernel
theorem e313 : f314.kind ≠ f313.kind ∧ edge f313 f314 = true := by decide +kernel
theorem e314 : f315.kind ≠ f314.kind ∧ edge f314 f315 = true := by decide +kernel
theorem e315 : f316.kind ≠ f315.kind ∧ edge f315 f316 = true := by decide +kernel
theorem e316 : f317.kind ≠ f316.kind ∧ edge f316 f317 = true := by decide +kernel
theorem e317 : f318.kind ≠ f317.kind ∧ edge f317 f318 = true := by decide +kernel
theorem e318 : f319.kind ≠ f318.kind ∧ edge f318 f319 = true := by decide +kernel
theorem e319 : f320.kind ≠ f319.kind ∧ edge f319 f320 = true := by decide +kernel
theorem e320 : f321.kind ≠ f320.kind ∧ edge f320 f321 = true := by decide +kernel
theorem e321 : f322.kind ≠ f321.kind ∧ edge f321 f322 = true := by decide +kernel
theorem e322 : f323.kind ≠ f322.kind ∧ edge f322 f323 = true := by decide +kernel
theorem e323 : f324.kind ≠ f323.kind ∧ edge f323 f324 = true := by decide +kernel
theorem e324 : f325.kind ≠ f324.kind ∧ edge f324 f325 = true := by decide +kernel
theorem e325 : f326.kind ≠ f325.kind ∧ edge f325 f326 = true := by decide +kernel
theorem e326 : f327.kind ≠ f326.kind ∧ edge f326 f327 = true := by decide +kernel
theorem e327 : f328.kind ≠ f327.kind ∧ edge f327 f328 = true := by decide +kernel
theorem e328 : f329.kind ≠ f328.kind ∧ edge f328 f329 = true := by decide +kernel
theorem e329 : f330.kind ≠ f329.kind ∧ edge f329 f330 = true := by decide +kernel
theorem e330 : f331.kind ≠ f330.kind ∧ edge f330 f331 = true := by decide +kernel
theorem e331 : f332.kind ≠ f331.kind ∧ edge f331 f332 = true := by decide +kernel
theorem e332 : f333.kind ≠ f332.kind ∧ edge f332 f333 = true := by decide +kernel
theorem e333 : f334.kind ≠ f333.kind ∧ edge f333 f334 = true := by decide +kernel
theorem e334 : f335.kind ≠ f334.kind ∧ edge f334 f335 = true := by decide +kernel
theorem e335 : f336.kind ≠ f335.kind ∧ edge f335 f336 = true := by decide +kernel
theorem e336 : f337.kind ≠ f336.kind ∧ edge f336 f337 = true := by decide +kernel
theorem e337 : f338.kind ≠ f337.kind ∧ edge f337 f338 = true := by decide +kernel
theorem e338 : f339.kind ≠ f338.kind ∧ edge f338 f339 = true := by decide +kernel
theorem e339 : f340.kind ≠ f339.kind ∧ edge f339 f340 = true := by decide +kernel
theorem e340 : f341.kind ≠ f340.kind ∧ edge f340 f341 = true := by decide +kernel
theorem e341 : f342.kind ≠ f341.kind ∧ edge f341 f342 = true := by decide +kernel
theorem e342 : f343.kind ≠ f342.kind ∧ edge f342 f343 = true := by decide +kernel
theorem e343 : f344.kind ≠ f343.kind ∧ edge f343 f344 = true := by decide +kernel
theorem e344 : f345.kind ≠ f344.kind ∧ edge f344 f345 = true := by decide +kernel
theorem e345 : f346.kind ≠ f345.kind ∧ edge f345 f346 = true := by decide +kernel
theorem e346 : f347.kind ≠ f346.kind ∧ edge f346 f347 = true := by decide +kernel
theorem e347 : f348.kind ≠ f347.kind ∧ edge f347 f348 = true := by decide +kernel
theorem e348 : f349.kind ≠ f348.kind ∧ edge f348 f349 = true := by decide +kernel
theorem e349 : f350.kind ≠ f349.kind ∧ edge f349 f350 = true := by decide +kernel
theorem e350 : f351.kind ≠ f350.kind ∧ edge f350 f351 = true := by decide +kernel
theorem e351 : f352.kind ≠ f351.kind ∧ edge f351 f352 = true := by decide +kernel
theorem e352 : f353.kind ≠ f352.kind ∧ edge f352 f353 = true := by decide +kernel
theorem e353 : f354.kind ≠ f353.kind ∧ edge f353 f354 = true := by decide +kernel
theorem e354 : f355.kind ≠ f354.kind ∧ edge f354 f355 = true := by decide +kernel
theorem e355 : f356.kind ≠ f355.kind ∧ edge f355 f356 = true := by decide +kernel
theorem e356 : f357.kind ≠ f356.kind ∧ edge f356 f357 = true := by decide +kernel
theorem e357 : f358.kind ≠ f357.kind ∧ edge f357 f358 = true := by decide +kernel
theorem e358 : f359.kind ≠ f358.kind ∧ edge f358 f359 = true := by decide +kernel
theorem e359 : f360.kind ≠ f359.kind ∧ edge f359 f360 = true := by decide +kernel
theorem e360 : f361.kind ≠ f360.kind ∧ edge f360 f361 = true := by decide +kernel
theorem e361 : f362.kind ≠ f361.kind ∧ edge f361 f362 = true := by decide +kernel
theorem e362 : f363.kind ≠ f362.kind ∧ edge f362 f363 = true := by decide +kernel
theorem e363 : f364.kind ≠ f363.kind ∧ edge f363 f364 = true := by decide +kernel
theorem e364 : f365.kind ≠ f364.kind ∧ edge f364 f365 = true := by decide +kernel
theorem e365 : f366.kind ≠ f365.kind ∧ edge f365 f366 = true := by decide +kernel
theorem e366 : f367.kind ≠ f366.kind ∧ edge f366 f367 = true := by decide +kernel
theorem e367 : f368.kind ≠ f367.kind ∧ edge f367 f368 = true := by decide +kernel
theorem e368 : f369.kind ≠ f368.kind ∧ edge f368 f369 = true := by decide +kernel
theorem e369 : f370.kind ≠ f369.kind ∧ edge f369 f370 = true := by decide +kernel
theorem e370 : f371.kind ≠ f370.kind ∧ edge f370 f371 = true := by decide +kernel
theorem e371 : f372.kind ≠ f371.kind ∧ edge f371 f372 = true := by decide +kernel
theorem e372 : f373.kind ≠ f372.kind ∧ edge f372 f373 = true := by decide +kernel
theorem e373 : f374.kind ≠ f373.kind ∧ edge f373 f374 = true := by decide +kernel
theorem e374 : f375.kind ≠ f374.kind ∧ edge f374 f375 = true := by decide +kernel
theorem e375 : f376.kind ≠ f375.kind ∧ edge f375 f376 = true := by decide +kernel
theorem e376 : f377.kind ≠ f376.kind ∧ edge f376 f377 = true := by decide +kernel
theorem e377 : f378.kind ≠ f377.kind ∧ edge f377 f378 = true := by decide +kernel
theorem e378 : f379.kind ≠ f378.kind ∧ edge f378 f379 = true := by decide +kernel
theorem e379 : f380.kind ≠ f379.kind ∧ edge f379 f380 = true := by decide +kernel
theorem e380 : f381.kind ≠ f380.kind ∧ edge f380 f381 = true := by decide +kernel
theorem e381 : f382.kind ≠ f381.kind ∧ edge f381 f382 = true := by decide +kernel
theorem e382 : f383.kind ≠ f382.kind ∧ edge f382 f383 = true := by decide +kernel
theorem e383 : f384.kind ≠ f383.kind ∧ edge f383 f384 = true := by decide +kernel
theorem e384 : f385.kind ≠ f384.kind ∧ edge f384 f385 = true := by decide +kernel
theorem e385 : f386.kind ≠ f385.kind ∧ edge f385 f386 = true := by decide +kernel
theorem e386 : f387.kind ≠ f386.kind ∧ edge f386 f387 = true := by decide +kernel
theorem e387 : f388.kind ≠ f387.kind ∧ edge f387 f388 = true := by decide +kernel
theorem e388 : f389.kind ≠ f388.kind ∧ edge f388 f389 = true := by decide +kernel
theorem e389 : f390.kind ≠ f389.kind ∧ edge f389 f390 = true := by decide +kernel
theorem e390 : f391.kind ≠ f390.kind ∧ edge f390 f391 = true := by decide +kernel
theorem e391 : f392.kind ≠ f391.kind ∧ edge f391 f392 = true := by decide +kernel
theorem e392 : f393.kind ≠ f392.kind ∧ edge f392 f393 = true := by decide +kernel
theorem e393 : f394.kind ≠ f393.kind ∧ edge f393 f394 = true := by decide +kernel
theorem e394 : f395.kind ≠ f394.kind ∧ edge f394 f395 = true := by decide +kernel
theorem e395 : f396.kind ≠ f395.kind ∧ edge f395 f396 = true := by decide +kernel
theorem e396 : f397.kind ≠ f396.kind ∧ edge f396 f397 = true := by decide +kernel
theorem e397 : f398.kind ≠ f397.kind ∧ edge f397 f398 = true := by decide +kernel
theorem e398 : f399.kind ≠ f398.kind ∧ edge f398 f399 = true := by decide +kernel
theorem e399 : f400.kind ≠ f399.kind ∧ edge f399 f400 = true := by decide +kernel
theorem e400 : f401.kind ≠ f400.kind ∧ edge f400 f401 = true := by decide +kernel
theorem e401 : f402.kind ≠ f401.kind ∧ edge f401 f402 = true := by decide +kernel
theorem e402 : f403.kind ≠ f402.kind ∧ edge f402 f403 = true := by decide +kernel
theorem e403 : f404.kind ≠ f403.kind ∧ edge f403 f404 = true := by decide +kernel
theorem e404 : f405.kind ≠ f404.kind ∧ edge f404 f405 = true := by decide +kernel
theorem e405 : f406.kind ≠ f405.kind ∧ edge f405 f406 = true := by decide +kernel
theorem e406 : f407.kind ≠ f406.kind ∧ edge f406 f407 = true := by decide +kernel
theorem e407 : f408.kind ≠ f407.kind ∧ edge f407 f408 = true := by decide +kernel
theorem e408 : f409.kind ≠ f408.kind ∧ edge f408 f409 = true := by decide +kernel
theorem e409 : f410.kind ≠ f409.kind ∧ edge f409 f410 = true := by decide +kernel
theorem e410 : f411.kind ≠ f410.kind ∧ edge f410 f411 = true := by decide +kernel
theorem e411 : f412.kind ≠ f411.kind ∧ edge f411 f412 = true := by decide +kernel
theorem e412 : f413.kind ≠ f412.kind ∧ edge f412 f413 = true := by decide +kernel
theorem e413 : f414.kind ≠ f413.kind ∧ edge f413 f414 = true := by decide +kernel
theorem e414 : f415.kind ≠ f414.kind ∧ edge f414 f415 = true := by decide +kernel
theorem e415 : f416.kind ≠ f415.kind ∧ edge f415 f416 = true := by decide +kernel
theorem e416 : f417.kind ≠ f416.kind ∧ edge f416 f417 = true := by decide +kernel
theorem e417 : f418.kind ≠ f417.kind ∧ edge f417 f418 = true := by decide +kernel
theorem e418 : f419.kind ≠ f418.kind ∧ edge f418 f419 = true := by decide +kernel
theorem e419 : f420.kind ≠ f419.kind ∧ edge f419 f420 = true := by decide +kernel
theorem e420 : f421.kind ≠ f420.kind ∧ edge f420 f421 = true := by decide +kernel
theorem e421 : f422.kind ≠ f421.kind ∧ edge f421 f422 = true := by decide +kernel
theorem e422 : f423.kind ≠ f422.kind ∧ edge f422 f423 = true := by decide +kernel
theorem e423 : f424.kind ≠ f423.kind ∧ edge f423 f424 = true := by decide +kernel
theorem e424 : f425.kind ≠ f424.kind ∧ edge f424 f425 = true := by decide +kernel
theorem e425 : f426.kind ≠ f425.kind ∧ edge f425 f426 = true := by decide +kernel
theorem chain426 : ([f426] : List Fk).IsChain good := List.isChain_singleton _
def tail426 : List Fk := [f426]
def tail425 := f425 :: tail426
theorem chain425 : tail425.IsChain good := List.isChain_cons_cons.mpr ⟨e425,chain426⟩
def tail424 := f424 :: tail425
theorem chain424 : tail424.IsChain good := List.isChain_cons_cons.mpr ⟨e424,chain425⟩
def tail423 := f423 :: tail424
theorem chain423 : tail423.IsChain good := List.isChain_cons_cons.mpr ⟨e423,chain424⟩
def tail422 := f422 :: tail423
theorem chain422 : tail422.IsChain good := List.isChain_cons_cons.mpr ⟨e422,chain423⟩
def tail421 := f421 :: tail422
theorem chain421 : tail421.IsChain good := List.isChain_cons_cons.mpr ⟨e421,chain422⟩
def tail420 := f420 :: tail421
theorem chain420 : tail420.IsChain good := List.isChain_cons_cons.mpr ⟨e420,chain421⟩
def tail419 := f419 :: tail420
theorem chain419 : tail419.IsChain good := List.isChain_cons_cons.mpr ⟨e419,chain420⟩
def tail418 := f418 :: tail419
theorem chain418 : tail418.IsChain good := List.isChain_cons_cons.mpr ⟨e418,chain419⟩
def tail417 := f417 :: tail418
theorem chain417 : tail417.IsChain good := List.isChain_cons_cons.mpr ⟨e417,chain418⟩
def tail416 := f416 :: tail417
theorem chain416 : tail416.IsChain good := List.isChain_cons_cons.mpr ⟨e416,chain417⟩
def tail415 := f415 :: tail416
theorem chain415 : tail415.IsChain good := List.isChain_cons_cons.mpr ⟨e415,chain416⟩
def tail414 := f414 :: tail415
theorem chain414 : tail414.IsChain good := List.isChain_cons_cons.mpr ⟨e414,chain415⟩
def tail413 := f413 :: tail414
theorem chain413 : tail413.IsChain good := List.isChain_cons_cons.mpr ⟨e413,chain414⟩
def tail412 := f412 :: tail413
theorem chain412 : tail412.IsChain good := List.isChain_cons_cons.mpr ⟨e412,chain413⟩
def tail411 := f411 :: tail412
theorem chain411 : tail411.IsChain good := List.isChain_cons_cons.mpr ⟨e411,chain412⟩
def tail410 := f410 :: tail411
theorem chain410 : tail410.IsChain good := List.isChain_cons_cons.mpr ⟨e410,chain411⟩
def tail409 := f409 :: tail410
theorem chain409 : tail409.IsChain good := List.isChain_cons_cons.mpr ⟨e409,chain410⟩
def tail408 := f408 :: tail409
theorem chain408 : tail408.IsChain good := List.isChain_cons_cons.mpr ⟨e408,chain409⟩
def tail407 := f407 :: tail408
theorem chain407 : tail407.IsChain good := List.isChain_cons_cons.mpr ⟨e407,chain408⟩
def tail406 := f406 :: tail407
theorem chain406 : tail406.IsChain good := List.isChain_cons_cons.mpr ⟨e406,chain407⟩
def tail405 := f405 :: tail406
theorem chain405 : tail405.IsChain good := List.isChain_cons_cons.mpr ⟨e405,chain406⟩
def tail404 := f404 :: tail405
theorem chain404 : tail404.IsChain good := List.isChain_cons_cons.mpr ⟨e404,chain405⟩
def tail403 := f403 :: tail404
theorem chain403 : tail403.IsChain good := List.isChain_cons_cons.mpr ⟨e403,chain404⟩
def tail402 := f402 :: tail403
theorem chain402 : tail402.IsChain good := List.isChain_cons_cons.mpr ⟨e402,chain403⟩
def tail401 := f401 :: tail402
theorem chain401 : tail401.IsChain good := List.isChain_cons_cons.mpr ⟨e401,chain402⟩
def tail400 := f400 :: tail401
theorem chain400 : tail400.IsChain good := List.isChain_cons_cons.mpr ⟨e400,chain401⟩
def tail399 := f399 :: tail400
theorem chain399 : tail399.IsChain good := List.isChain_cons_cons.mpr ⟨e399,chain400⟩
def tail398 := f398 :: tail399
theorem chain398 : tail398.IsChain good := List.isChain_cons_cons.mpr ⟨e398,chain399⟩
def tail397 := f397 :: tail398
theorem chain397 : tail397.IsChain good := List.isChain_cons_cons.mpr ⟨e397,chain398⟩
def tail396 := f396 :: tail397
theorem chain396 : tail396.IsChain good := List.isChain_cons_cons.mpr ⟨e396,chain397⟩
def tail395 := f395 :: tail396
theorem chain395 : tail395.IsChain good := List.isChain_cons_cons.mpr ⟨e395,chain396⟩
def tail394 := f394 :: tail395
theorem chain394 : tail394.IsChain good := List.isChain_cons_cons.mpr ⟨e394,chain395⟩
def tail393 := f393 :: tail394
theorem chain393 : tail393.IsChain good := List.isChain_cons_cons.mpr ⟨e393,chain394⟩
def tail392 := f392 :: tail393
theorem chain392 : tail392.IsChain good := List.isChain_cons_cons.mpr ⟨e392,chain393⟩
def tail391 := f391 :: tail392
theorem chain391 : tail391.IsChain good := List.isChain_cons_cons.mpr ⟨e391,chain392⟩
def tail390 := f390 :: tail391
theorem chain390 : tail390.IsChain good := List.isChain_cons_cons.mpr ⟨e390,chain391⟩
def tail389 := f389 :: tail390
theorem chain389 : tail389.IsChain good := List.isChain_cons_cons.mpr ⟨e389,chain390⟩
def tail388 := f388 :: tail389
theorem chain388 : tail388.IsChain good := List.isChain_cons_cons.mpr ⟨e388,chain389⟩
def tail387 := f387 :: tail388
theorem chain387 : tail387.IsChain good := List.isChain_cons_cons.mpr ⟨e387,chain388⟩
def tail386 := f386 :: tail387
theorem chain386 : tail386.IsChain good := List.isChain_cons_cons.mpr ⟨e386,chain387⟩
def tail385 := f385 :: tail386
theorem chain385 : tail385.IsChain good := List.isChain_cons_cons.mpr ⟨e385,chain386⟩
def tail384 := f384 :: tail385
theorem chain384 : tail384.IsChain good := List.isChain_cons_cons.mpr ⟨e384,chain385⟩
def tail383 := f383 :: tail384
theorem chain383 : tail383.IsChain good := List.isChain_cons_cons.mpr ⟨e383,chain384⟩
def tail382 := f382 :: tail383
theorem chain382 : tail382.IsChain good := List.isChain_cons_cons.mpr ⟨e382,chain383⟩
def tail381 := f381 :: tail382
theorem chain381 : tail381.IsChain good := List.isChain_cons_cons.mpr ⟨e381,chain382⟩
def tail380 := f380 :: tail381
theorem chain380 : tail380.IsChain good := List.isChain_cons_cons.mpr ⟨e380,chain381⟩
def tail379 := f379 :: tail380
theorem chain379 : tail379.IsChain good := List.isChain_cons_cons.mpr ⟨e379,chain380⟩
def tail378 := f378 :: tail379
theorem chain378 : tail378.IsChain good := List.isChain_cons_cons.mpr ⟨e378,chain379⟩
def tail377 := f377 :: tail378
theorem chain377 : tail377.IsChain good := List.isChain_cons_cons.mpr ⟨e377,chain378⟩
def tail376 := f376 :: tail377
theorem chain376 : tail376.IsChain good := List.isChain_cons_cons.mpr ⟨e376,chain377⟩
def tail375 := f375 :: tail376
theorem chain375 : tail375.IsChain good := List.isChain_cons_cons.mpr ⟨e375,chain376⟩
def tail374 := f374 :: tail375
theorem chain374 : tail374.IsChain good := List.isChain_cons_cons.mpr ⟨e374,chain375⟩
def tail373 := f373 :: tail374
theorem chain373 : tail373.IsChain good := List.isChain_cons_cons.mpr ⟨e373,chain374⟩
def tail372 := f372 :: tail373
theorem chain372 : tail372.IsChain good := List.isChain_cons_cons.mpr ⟨e372,chain373⟩
def tail371 := f371 :: tail372
theorem chain371 : tail371.IsChain good := List.isChain_cons_cons.mpr ⟨e371,chain372⟩
def tail370 := f370 :: tail371
theorem chain370 : tail370.IsChain good := List.isChain_cons_cons.mpr ⟨e370,chain371⟩
def tail369 := f369 :: tail370
theorem chain369 : tail369.IsChain good := List.isChain_cons_cons.mpr ⟨e369,chain370⟩
def tail368 := f368 :: tail369
theorem chain368 : tail368.IsChain good := List.isChain_cons_cons.mpr ⟨e368,chain369⟩
def tail367 := f367 :: tail368
theorem chain367 : tail367.IsChain good := List.isChain_cons_cons.mpr ⟨e367,chain368⟩
def tail366 := f366 :: tail367
theorem chain366 : tail366.IsChain good := List.isChain_cons_cons.mpr ⟨e366,chain367⟩
def tail365 := f365 :: tail366
theorem chain365 : tail365.IsChain good := List.isChain_cons_cons.mpr ⟨e365,chain366⟩
def tail364 := f364 :: tail365
theorem chain364 : tail364.IsChain good := List.isChain_cons_cons.mpr ⟨e364,chain365⟩
def tail363 := f363 :: tail364
theorem chain363 : tail363.IsChain good := List.isChain_cons_cons.mpr ⟨e363,chain364⟩
def tail362 := f362 :: tail363
theorem chain362 : tail362.IsChain good := List.isChain_cons_cons.mpr ⟨e362,chain363⟩
def tail361 := f361 :: tail362
theorem chain361 : tail361.IsChain good := List.isChain_cons_cons.mpr ⟨e361,chain362⟩
def tail360 := f360 :: tail361
theorem chain360 : tail360.IsChain good := List.isChain_cons_cons.mpr ⟨e360,chain361⟩
def tail359 := f359 :: tail360
theorem chain359 : tail359.IsChain good := List.isChain_cons_cons.mpr ⟨e359,chain360⟩
def tail358 := f358 :: tail359
theorem chain358 : tail358.IsChain good := List.isChain_cons_cons.mpr ⟨e358,chain359⟩
def tail357 := f357 :: tail358
theorem chain357 : tail357.IsChain good := List.isChain_cons_cons.mpr ⟨e357,chain358⟩
def tail356 := f356 :: tail357
theorem chain356 : tail356.IsChain good := List.isChain_cons_cons.mpr ⟨e356,chain357⟩
def tail355 := f355 :: tail356
theorem chain355 : tail355.IsChain good := List.isChain_cons_cons.mpr ⟨e355,chain356⟩
def tail354 := f354 :: tail355
theorem chain354 : tail354.IsChain good := List.isChain_cons_cons.mpr ⟨e354,chain355⟩
def tail353 := f353 :: tail354
theorem chain353 : tail353.IsChain good := List.isChain_cons_cons.mpr ⟨e353,chain354⟩
def tail352 := f352 :: tail353
theorem chain352 : tail352.IsChain good := List.isChain_cons_cons.mpr ⟨e352,chain353⟩
def tail351 := f351 :: tail352
theorem chain351 : tail351.IsChain good := List.isChain_cons_cons.mpr ⟨e351,chain352⟩
def tail350 := f350 :: tail351
theorem chain350 : tail350.IsChain good := List.isChain_cons_cons.mpr ⟨e350,chain351⟩
def tail349 := f349 :: tail350
theorem chain349 : tail349.IsChain good := List.isChain_cons_cons.mpr ⟨e349,chain350⟩
def tail348 := f348 :: tail349
theorem chain348 : tail348.IsChain good := List.isChain_cons_cons.mpr ⟨e348,chain349⟩
def tail347 := f347 :: tail348
theorem chain347 : tail347.IsChain good := List.isChain_cons_cons.mpr ⟨e347,chain348⟩
def tail346 := f346 :: tail347
theorem chain346 : tail346.IsChain good := List.isChain_cons_cons.mpr ⟨e346,chain347⟩
def tail345 := f345 :: tail346
theorem chain345 : tail345.IsChain good := List.isChain_cons_cons.mpr ⟨e345,chain346⟩
def tail344 := f344 :: tail345
theorem chain344 : tail344.IsChain good := List.isChain_cons_cons.mpr ⟨e344,chain345⟩
def tail343 := f343 :: tail344
theorem chain343 : tail343.IsChain good := List.isChain_cons_cons.mpr ⟨e343,chain344⟩
def tail342 := f342 :: tail343
theorem chain342 : tail342.IsChain good := List.isChain_cons_cons.mpr ⟨e342,chain343⟩
def tail341 := f341 :: tail342
theorem chain341 : tail341.IsChain good := List.isChain_cons_cons.mpr ⟨e341,chain342⟩
def tail340 := f340 :: tail341
theorem chain340 : tail340.IsChain good := List.isChain_cons_cons.mpr ⟨e340,chain341⟩
def tail339 := f339 :: tail340
theorem chain339 : tail339.IsChain good := List.isChain_cons_cons.mpr ⟨e339,chain340⟩
def tail338 := f338 :: tail339
theorem chain338 : tail338.IsChain good := List.isChain_cons_cons.mpr ⟨e338,chain339⟩
def tail337 := f337 :: tail338
theorem chain337 : tail337.IsChain good := List.isChain_cons_cons.mpr ⟨e337,chain338⟩
def tail336 := f336 :: tail337
theorem chain336 : tail336.IsChain good := List.isChain_cons_cons.mpr ⟨e336,chain337⟩
def tail335 := f335 :: tail336
theorem chain335 : tail335.IsChain good := List.isChain_cons_cons.mpr ⟨e335,chain336⟩
def tail334 := f334 :: tail335
theorem chain334 : tail334.IsChain good := List.isChain_cons_cons.mpr ⟨e334,chain335⟩
def tail333 := f333 :: tail334
theorem chain333 : tail333.IsChain good := List.isChain_cons_cons.mpr ⟨e333,chain334⟩
def tail332 := f332 :: tail333
theorem chain332 : tail332.IsChain good := List.isChain_cons_cons.mpr ⟨e332,chain333⟩
def tail331 := f331 :: tail332
theorem chain331 : tail331.IsChain good := List.isChain_cons_cons.mpr ⟨e331,chain332⟩
def tail330 := f330 :: tail331
theorem chain330 : tail330.IsChain good := List.isChain_cons_cons.mpr ⟨e330,chain331⟩
def tail329 := f329 :: tail330
theorem chain329 : tail329.IsChain good := List.isChain_cons_cons.mpr ⟨e329,chain330⟩
def tail328 := f328 :: tail329
theorem chain328 : tail328.IsChain good := List.isChain_cons_cons.mpr ⟨e328,chain329⟩
def tail327 := f327 :: tail328
theorem chain327 : tail327.IsChain good := List.isChain_cons_cons.mpr ⟨e327,chain328⟩
def tail326 := f326 :: tail327
theorem chain326 : tail326.IsChain good := List.isChain_cons_cons.mpr ⟨e326,chain327⟩
def tail325 := f325 :: tail326
theorem chain325 : tail325.IsChain good := List.isChain_cons_cons.mpr ⟨e325,chain326⟩
def tail324 := f324 :: tail325
theorem chain324 : tail324.IsChain good := List.isChain_cons_cons.mpr ⟨e324,chain325⟩
def tail323 := f323 :: tail324
theorem chain323 : tail323.IsChain good := List.isChain_cons_cons.mpr ⟨e323,chain324⟩
def tail322 := f322 :: tail323
theorem chain322 : tail322.IsChain good := List.isChain_cons_cons.mpr ⟨e322,chain323⟩
def tail321 := f321 :: tail322
theorem chain321 : tail321.IsChain good := List.isChain_cons_cons.mpr ⟨e321,chain322⟩
def tail320 := f320 :: tail321
theorem chain320 : tail320.IsChain good := List.isChain_cons_cons.mpr ⟨e320,chain321⟩
def tail319 := f319 :: tail320
theorem chain319 : tail319.IsChain good := List.isChain_cons_cons.mpr ⟨e319,chain320⟩
def tail318 := f318 :: tail319
theorem chain318 : tail318.IsChain good := List.isChain_cons_cons.mpr ⟨e318,chain319⟩
def tail317 := f317 :: tail318
theorem chain317 : tail317.IsChain good := List.isChain_cons_cons.mpr ⟨e317,chain318⟩
def tail316 := f316 :: tail317
theorem chain316 : tail316.IsChain good := List.isChain_cons_cons.mpr ⟨e316,chain317⟩
def tail315 := f315 :: tail316
theorem chain315 : tail315.IsChain good := List.isChain_cons_cons.mpr ⟨e315,chain316⟩
def tail314 := f314 :: tail315
theorem chain314 : tail314.IsChain good := List.isChain_cons_cons.mpr ⟨e314,chain315⟩
def tail313 := f313 :: tail314
theorem chain313 : tail313.IsChain good := List.isChain_cons_cons.mpr ⟨e313,chain314⟩
def tail312 := f312 :: tail313
theorem chain312 : tail312.IsChain good := List.isChain_cons_cons.mpr ⟨e312,chain313⟩
def tail311 := f311 :: tail312
theorem chain311 : tail311.IsChain good := List.isChain_cons_cons.mpr ⟨e311,chain312⟩
def tail310 := f310 :: tail311
theorem chain310 : tail310.IsChain good := List.isChain_cons_cons.mpr ⟨e310,chain311⟩
def tail309 := f309 :: tail310
theorem chain309 : tail309.IsChain good := List.isChain_cons_cons.mpr ⟨e309,chain310⟩
def tail308 := f308 :: tail309
theorem chain308 : tail308.IsChain good := List.isChain_cons_cons.mpr ⟨e308,chain309⟩
def tail307 := f307 :: tail308
theorem chain307 : tail307.IsChain good := List.isChain_cons_cons.mpr ⟨e307,chain308⟩
def tail306 := f306 :: tail307
theorem chain306 : tail306.IsChain good := List.isChain_cons_cons.mpr ⟨e306,chain307⟩
def tail305 := f305 :: tail306
theorem chain305 : tail305.IsChain good := List.isChain_cons_cons.mpr ⟨e305,chain306⟩
def tail304 := f304 :: tail305
theorem chain304 : tail304.IsChain good := List.isChain_cons_cons.mpr ⟨e304,chain305⟩
def tail303 := f303 :: tail304
theorem chain303 : tail303.IsChain good := List.isChain_cons_cons.mpr ⟨e303,chain304⟩
def tail302 := f302 :: tail303
theorem chain302 : tail302.IsChain good := List.isChain_cons_cons.mpr ⟨e302,chain303⟩
def tail301 := f301 :: tail302
theorem chain301 : tail301.IsChain good := List.isChain_cons_cons.mpr ⟨e301,chain302⟩
def tail300 := f300 :: tail301
theorem chain300 : tail300.IsChain good := List.isChain_cons_cons.mpr ⟨e300,chain301⟩
def tail299 := f299 :: tail300
theorem chain299 : tail299.IsChain good := List.isChain_cons_cons.mpr ⟨e299,chain300⟩
def tail298 := f298 :: tail299
theorem chain298 : tail298.IsChain good := List.isChain_cons_cons.mpr ⟨e298,chain299⟩
def tail297 := f297 :: tail298
theorem chain297 : tail297.IsChain good := List.isChain_cons_cons.mpr ⟨e297,chain298⟩
def tail296 := f296 :: tail297
theorem chain296 : tail296.IsChain good := List.isChain_cons_cons.mpr ⟨e296,chain297⟩
def tail295 := f295 :: tail296
theorem chain295 : tail295.IsChain good := List.isChain_cons_cons.mpr ⟨e295,chain296⟩
def tail294 := f294 :: tail295
theorem chain294 : tail294.IsChain good := List.isChain_cons_cons.mpr ⟨e294,chain295⟩
def tail293 := f293 :: tail294
theorem chain293 : tail293.IsChain good := List.isChain_cons_cons.mpr ⟨e293,chain294⟩
def tail292 := f292 :: tail293
theorem chain292 : tail292.IsChain good := List.isChain_cons_cons.mpr ⟨e292,chain293⟩
def tail291 := f291 :: tail292
theorem chain291 : tail291.IsChain good := List.isChain_cons_cons.mpr ⟨e291,chain292⟩
def tail290 := f290 :: tail291
theorem chain290 : tail290.IsChain good := List.isChain_cons_cons.mpr ⟨e290,chain291⟩
def tail289 := f289 :: tail290
theorem chain289 : tail289.IsChain good := List.isChain_cons_cons.mpr ⟨e289,chain290⟩
def tail288 := f288 :: tail289
theorem chain288 : tail288.IsChain good := List.isChain_cons_cons.mpr ⟨e288,chain289⟩
def tail287 := f287 :: tail288
theorem chain287 : tail287.IsChain good := List.isChain_cons_cons.mpr ⟨e287,chain288⟩
def tail286 := f286 :: tail287
theorem chain286 : tail286.IsChain good := List.isChain_cons_cons.mpr ⟨e286,chain287⟩
def tail285 := f285 :: tail286
theorem chain285 : tail285.IsChain good := List.isChain_cons_cons.mpr ⟨e285,chain286⟩
def tail284 := f284 :: tail285
theorem chain284 : tail284.IsChain good := List.isChain_cons_cons.mpr ⟨e284,chain285⟩
def tail283 := f283 :: tail284
theorem chain283 : tail283.IsChain good := List.isChain_cons_cons.mpr ⟨e283,chain284⟩
def tail282 := f282 :: tail283
theorem chain282 : tail282.IsChain good := List.isChain_cons_cons.mpr ⟨e282,chain283⟩
def tail281 := f281 :: tail282
theorem chain281 : tail281.IsChain good := List.isChain_cons_cons.mpr ⟨e281,chain282⟩
def tail280 := f280 :: tail281
theorem chain280 : tail280.IsChain good := List.isChain_cons_cons.mpr ⟨e280,chain281⟩
def tail279 := f279 :: tail280
theorem chain279 : tail279.IsChain good := List.isChain_cons_cons.mpr ⟨e279,chain280⟩
def tail278 := f278 :: tail279
theorem chain278 : tail278.IsChain good := List.isChain_cons_cons.mpr ⟨e278,chain279⟩
def tail277 := f277 :: tail278
theorem chain277 : tail277.IsChain good := List.isChain_cons_cons.mpr ⟨e277,chain278⟩
def tail276 := f276 :: tail277
theorem chain276 : tail276.IsChain good := List.isChain_cons_cons.mpr ⟨e276,chain277⟩
def tail275 := f275 :: tail276
theorem chain275 : tail275.IsChain good := List.isChain_cons_cons.mpr ⟨e275,chain276⟩
def tail274 := f274 :: tail275
theorem chain274 : tail274.IsChain good := List.isChain_cons_cons.mpr ⟨e274,chain275⟩
def tail273 := f273 :: tail274
theorem chain273 : tail273.IsChain good := List.isChain_cons_cons.mpr ⟨e273,chain274⟩
def tail272 := f272 :: tail273
theorem chain272 : tail272.IsChain good := List.isChain_cons_cons.mpr ⟨e272,chain273⟩
def tail271 := f271 :: tail272
theorem chain271 : tail271.IsChain good := List.isChain_cons_cons.mpr ⟨e271,chain272⟩
def tail270 := f270 :: tail271
theorem chain270 : tail270.IsChain good := List.isChain_cons_cons.mpr ⟨e270,chain271⟩
def tail269 := f269 :: tail270
theorem chain269 : tail269.IsChain good := List.isChain_cons_cons.mpr ⟨e269,chain270⟩
def tail268 := f268 :: tail269
theorem chain268 : tail268.IsChain good := List.isChain_cons_cons.mpr ⟨e268,chain269⟩
def tail267 := f267 :: tail268
theorem chain267 : tail267.IsChain good := List.isChain_cons_cons.mpr ⟨e267,chain268⟩
def tail266 := f266 :: tail267
theorem chain266 : tail266.IsChain good := List.isChain_cons_cons.mpr ⟨e266,chain267⟩
def tail265 := f265 :: tail266
theorem chain265 : tail265.IsChain good := List.isChain_cons_cons.mpr ⟨e265,chain266⟩
def tail264 := f264 :: tail265
theorem chain264 : tail264.IsChain good := List.isChain_cons_cons.mpr ⟨e264,chain265⟩
def tail263 := f263 :: tail264
theorem chain263 : tail263.IsChain good := List.isChain_cons_cons.mpr ⟨e263,chain264⟩
def tail262 := f262 :: tail263
theorem chain262 : tail262.IsChain good := List.isChain_cons_cons.mpr ⟨e262,chain263⟩
def tail261 := f261 :: tail262
theorem chain261 : tail261.IsChain good := List.isChain_cons_cons.mpr ⟨e261,chain262⟩
def tail260 := f260 :: tail261
theorem chain260 : tail260.IsChain good := List.isChain_cons_cons.mpr ⟨e260,chain261⟩
def tail259 := f259 :: tail260
theorem chain259 : tail259.IsChain good := List.isChain_cons_cons.mpr ⟨e259,chain260⟩
def tail258 := f258 :: tail259
theorem chain258 : tail258.IsChain good := List.isChain_cons_cons.mpr ⟨e258,chain259⟩
def tail257 := f257 :: tail258
theorem chain257 : tail257.IsChain good := List.isChain_cons_cons.mpr ⟨e257,chain258⟩
def tail256 := f256 :: tail257
theorem chain256 : tail256.IsChain good := List.isChain_cons_cons.mpr ⟨e256,chain257⟩
def tail255 := f255 :: tail256
theorem chain255 : tail255.IsChain good := List.isChain_cons_cons.mpr ⟨e255,chain256⟩
def tail254 := f254 :: tail255
theorem chain254 : tail254.IsChain good := List.isChain_cons_cons.mpr ⟨e254,chain255⟩
def tail253 := f253 :: tail254
theorem chain253 : tail253.IsChain good := List.isChain_cons_cons.mpr ⟨e253,chain254⟩
def tail252 := f252 :: tail253
theorem chain252 : tail252.IsChain good := List.isChain_cons_cons.mpr ⟨e252,chain253⟩
def tail251 := f251 :: tail252
theorem chain251 : tail251.IsChain good := List.isChain_cons_cons.mpr ⟨e251,chain252⟩
def tail250 := f250 :: tail251
theorem chain250 : tail250.IsChain good := List.isChain_cons_cons.mpr ⟨e250,chain251⟩
def tail249 := f249 :: tail250
theorem chain249 : tail249.IsChain good := List.isChain_cons_cons.mpr ⟨e249,chain250⟩
def tail248 := f248 :: tail249
theorem chain248 : tail248.IsChain good := List.isChain_cons_cons.mpr ⟨e248,chain249⟩
def tail247 := f247 :: tail248
theorem chain247 : tail247.IsChain good := List.isChain_cons_cons.mpr ⟨e247,chain248⟩
def tail246 := f246 :: tail247
theorem chain246 : tail246.IsChain good := List.isChain_cons_cons.mpr ⟨e246,chain247⟩
def tail245 := f245 :: tail246
theorem chain245 : tail245.IsChain good := List.isChain_cons_cons.mpr ⟨e245,chain246⟩
def tail244 := f244 :: tail245
theorem chain244 : tail244.IsChain good := List.isChain_cons_cons.mpr ⟨e244,chain245⟩
def tail243 := f243 :: tail244
theorem chain243 : tail243.IsChain good := List.isChain_cons_cons.mpr ⟨e243,chain244⟩
def tail242 := f242 :: tail243
theorem chain242 : tail242.IsChain good := List.isChain_cons_cons.mpr ⟨e242,chain243⟩
def tail241 := f241 :: tail242
theorem chain241 : tail241.IsChain good := List.isChain_cons_cons.mpr ⟨e241,chain242⟩
def tail240 := f240 :: tail241
theorem chain240 : tail240.IsChain good := List.isChain_cons_cons.mpr ⟨e240,chain241⟩
def tail239 := f239 :: tail240
theorem chain239 : tail239.IsChain good := List.isChain_cons_cons.mpr ⟨e239,chain240⟩
def tail238 := f238 :: tail239
theorem chain238 : tail238.IsChain good := List.isChain_cons_cons.mpr ⟨e238,chain239⟩
def tail237 := f237 :: tail238
theorem chain237 : tail237.IsChain good := List.isChain_cons_cons.mpr ⟨e237,chain238⟩
def tail236 := f236 :: tail237
theorem chain236 : tail236.IsChain good := List.isChain_cons_cons.mpr ⟨e236,chain237⟩
def tail235 := f235 :: tail236
theorem chain235 : tail235.IsChain good := List.isChain_cons_cons.mpr ⟨e235,chain236⟩
def tail234 := f234 :: tail235
theorem chain234 : tail234.IsChain good := List.isChain_cons_cons.mpr ⟨e234,chain235⟩
def tail233 := f233 :: tail234
theorem chain233 : tail233.IsChain good := List.isChain_cons_cons.mpr ⟨e233,chain234⟩
def tail232 := f232 :: tail233
theorem chain232 : tail232.IsChain good := List.isChain_cons_cons.mpr ⟨e232,chain233⟩
def tail231 := f231 :: tail232
theorem chain231 : tail231.IsChain good := List.isChain_cons_cons.mpr ⟨e231,chain232⟩
def tail230 := f230 :: tail231
theorem chain230 : tail230.IsChain good := List.isChain_cons_cons.mpr ⟨e230,chain231⟩
def tail229 := f229 :: tail230
theorem chain229 : tail229.IsChain good := List.isChain_cons_cons.mpr ⟨e229,chain230⟩
def tail228 := f228 :: tail229
theorem chain228 : tail228.IsChain good := List.isChain_cons_cons.mpr ⟨e228,chain229⟩
def tail227 := f227 :: tail228
theorem chain227 : tail227.IsChain good := List.isChain_cons_cons.mpr ⟨e227,chain228⟩
def tail226 := f226 :: tail227
theorem chain226 : tail226.IsChain good := List.isChain_cons_cons.mpr ⟨e226,chain227⟩
def tail225 := f225 :: tail226
theorem chain225 : tail225.IsChain good := List.isChain_cons_cons.mpr ⟨e225,chain226⟩
def tail224 := f224 :: tail225
theorem chain224 : tail224.IsChain good := List.isChain_cons_cons.mpr ⟨e224,chain225⟩
def tail223 := f223 :: tail224
theorem chain223 : tail223.IsChain good := List.isChain_cons_cons.mpr ⟨e223,chain224⟩
def tail222 := f222 :: tail223
theorem chain222 : tail222.IsChain good := List.isChain_cons_cons.mpr ⟨e222,chain223⟩
def tail221 := f221 :: tail222
theorem chain221 : tail221.IsChain good := List.isChain_cons_cons.mpr ⟨e221,chain222⟩
def tail220 := f220 :: tail221
theorem chain220 : tail220.IsChain good := List.isChain_cons_cons.mpr ⟨e220,chain221⟩
def tail219 := f219 :: tail220
theorem chain219 : tail219.IsChain good := List.isChain_cons_cons.mpr ⟨e219,chain220⟩
def tail218 := f218 :: tail219
theorem chain218 : tail218.IsChain good := List.isChain_cons_cons.mpr ⟨e218,chain219⟩
def tail217 := f217 :: tail218
theorem chain217 : tail217.IsChain good := List.isChain_cons_cons.mpr ⟨e217,chain218⟩
def tail216 := f216 :: tail217
theorem chain216 : tail216.IsChain good := List.isChain_cons_cons.mpr ⟨e216,chain217⟩
def tail215 := f215 :: tail216
theorem chain215 : tail215.IsChain good := List.isChain_cons_cons.mpr ⟨e215,chain216⟩
def tail214 := f214 :: tail215
theorem chain214 : tail214.IsChain good := List.isChain_cons_cons.mpr ⟨e214,chain215⟩
def tail213 := f213 :: tail214
theorem chain213 : tail213.IsChain good := List.isChain_cons_cons.mpr ⟨e213,chain214⟩
def tail212 := f212 :: tail213
theorem chain212 : tail212.IsChain good := List.isChain_cons_cons.mpr ⟨e212,chain213⟩
def tail211 := f211 :: tail212
theorem chain211 : tail211.IsChain good := List.isChain_cons_cons.mpr ⟨e211,chain212⟩
def tail210 := f210 :: tail211
theorem chain210 : tail210.IsChain good := List.isChain_cons_cons.mpr ⟨e210,chain211⟩
def tail209 := f209 :: tail210
theorem chain209 : tail209.IsChain good := List.isChain_cons_cons.mpr ⟨e209,chain210⟩
def tail208 := f208 :: tail209
theorem chain208 : tail208.IsChain good := List.isChain_cons_cons.mpr ⟨e208,chain209⟩
def tail207 := f207 :: tail208
theorem chain207 : tail207.IsChain good := List.isChain_cons_cons.mpr ⟨e207,chain208⟩
def tail206 := f206 :: tail207
theorem chain206 : tail206.IsChain good := List.isChain_cons_cons.mpr ⟨e206,chain207⟩
def tail205 := f205 :: tail206
theorem chain205 : tail205.IsChain good := List.isChain_cons_cons.mpr ⟨e205,chain206⟩
def tail204 := f204 :: tail205
theorem chain204 : tail204.IsChain good := List.isChain_cons_cons.mpr ⟨e204,chain205⟩
def tail203 := f203 :: tail204
theorem chain203 : tail203.IsChain good := List.isChain_cons_cons.mpr ⟨e203,chain204⟩
def tail202 := f202 :: tail203
theorem chain202 : tail202.IsChain good := List.isChain_cons_cons.mpr ⟨e202,chain203⟩
def tail201 := f201 :: tail202
theorem chain201 : tail201.IsChain good := List.isChain_cons_cons.mpr ⟨e201,chain202⟩
def tail200 := f200 :: tail201
theorem chain200 : tail200.IsChain good := List.isChain_cons_cons.mpr ⟨e200,chain201⟩
def tail199 := f199 :: tail200
theorem chain199 : tail199.IsChain good := List.isChain_cons_cons.mpr ⟨e199,chain200⟩
def tail198 := f198 :: tail199
theorem chain198 : tail198.IsChain good := List.isChain_cons_cons.mpr ⟨e198,chain199⟩
def tail197 := f197 :: tail198
theorem chain197 : tail197.IsChain good := List.isChain_cons_cons.mpr ⟨e197,chain198⟩
def tail196 := f196 :: tail197
theorem chain196 : tail196.IsChain good := List.isChain_cons_cons.mpr ⟨e196,chain197⟩
def tail195 := f195 :: tail196
theorem chain195 : tail195.IsChain good := List.isChain_cons_cons.mpr ⟨e195,chain196⟩
def tail194 := f194 :: tail195
theorem chain194 : tail194.IsChain good := List.isChain_cons_cons.mpr ⟨e194,chain195⟩
def tail193 := f193 :: tail194
theorem chain193 : tail193.IsChain good := List.isChain_cons_cons.mpr ⟨e193,chain194⟩
def tail192 := f192 :: tail193
theorem chain192 : tail192.IsChain good := List.isChain_cons_cons.mpr ⟨e192,chain193⟩
def tail191 := f191 :: tail192
theorem chain191 : tail191.IsChain good := List.isChain_cons_cons.mpr ⟨e191,chain192⟩
def tail190 := f190 :: tail191
theorem chain190 : tail190.IsChain good := List.isChain_cons_cons.mpr ⟨e190,chain191⟩
def tail189 := f189 :: tail190
theorem chain189 : tail189.IsChain good := List.isChain_cons_cons.mpr ⟨e189,chain190⟩
def tail188 := f188 :: tail189
theorem chain188 : tail188.IsChain good := List.isChain_cons_cons.mpr ⟨e188,chain189⟩
def tail187 := f187 :: tail188
theorem chain187 : tail187.IsChain good := List.isChain_cons_cons.mpr ⟨e187,chain188⟩
def tail186 := f186 :: tail187
theorem chain186 : tail186.IsChain good := List.isChain_cons_cons.mpr ⟨e186,chain187⟩
def tail185 := f185 :: tail186
theorem chain185 : tail185.IsChain good := List.isChain_cons_cons.mpr ⟨e185,chain186⟩
def tail184 := f184 :: tail185
theorem chain184 : tail184.IsChain good := List.isChain_cons_cons.mpr ⟨e184,chain185⟩
def tail183 := f183 :: tail184
theorem chain183 : tail183.IsChain good := List.isChain_cons_cons.mpr ⟨e183,chain184⟩
def tail182 := f182 :: tail183
theorem chain182 : tail182.IsChain good := List.isChain_cons_cons.mpr ⟨e182,chain183⟩
def tail181 := f181 :: tail182
theorem chain181 : tail181.IsChain good := List.isChain_cons_cons.mpr ⟨e181,chain182⟩
def tail180 := f180 :: tail181
theorem chain180 : tail180.IsChain good := List.isChain_cons_cons.mpr ⟨e180,chain181⟩
def tail179 := f179 :: tail180
theorem chain179 : tail179.IsChain good := List.isChain_cons_cons.mpr ⟨e179,chain180⟩
def tail178 := f178 :: tail179
theorem chain178 : tail178.IsChain good := List.isChain_cons_cons.mpr ⟨e178,chain179⟩
def tail177 := f177 :: tail178
theorem chain177 : tail177.IsChain good := List.isChain_cons_cons.mpr ⟨e177,chain178⟩
def tail176 := f176 :: tail177
theorem chain176 : tail176.IsChain good := List.isChain_cons_cons.mpr ⟨e176,chain177⟩
def tail175 := f175 :: tail176
theorem chain175 : tail175.IsChain good := List.isChain_cons_cons.mpr ⟨e175,chain176⟩
def tail174 := f174 :: tail175
theorem chain174 : tail174.IsChain good := List.isChain_cons_cons.mpr ⟨e174,chain175⟩
def tail173 := f173 :: tail174
theorem chain173 : tail173.IsChain good := List.isChain_cons_cons.mpr ⟨e173,chain174⟩
def tail172 := f172 :: tail173
theorem chain172 : tail172.IsChain good := List.isChain_cons_cons.mpr ⟨e172,chain173⟩
def tail171 := f171 :: tail172
theorem chain171 : tail171.IsChain good := List.isChain_cons_cons.mpr ⟨e171,chain172⟩
def tail170 := f170 :: tail171
theorem chain170 : tail170.IsChain good := List.isChain_cons_cons.mpr ⟨e170,chain171⟩
def tail169 := f169 :: tail170
theorem chain169 : tail169.IsChain good := List.isChain_cons_cons.mpr ⟨e169,chain170⟩
def tail168 := f168 :: tail169
theorem chain168 : tail168.IsChain good := List.isChain_cons_cons.mpr ⟨e168,chain169⟩
def tail167 := f167 :: tail168
theorem chain167 : tail167.IsChain good := List.isChain_cons_cons.mpr ⟨e167,chain168⟩
def tail166 := f166 :: tail167
theorem chain166 : tail166.IsChain good := List.isChain_cons_cons.mpr ⟨e166,chain167⟩
def tail165 := f165 :: tail166
theorem chain165 : tail165.IsChain good := List.isChain_cons_cons.mpr ⟨e165,chain166⟩
def tail164 := f164 :: tail165
theorem chain164 : tail164.IsChain good := List.isChain_cons_cons.mpr ⟨e164,chain165⟩
def tail163 := f163 :: tail164
theorem chain163 : tail163.IsChain good := List.isChain_cons_cons.mpr ⟨e163,chain164⟩
def tail162 := f162 :: tail163
theorem chain162 : tail162.IsChain good := List.isChain_cons_cons.mpr ⟨e162,chain163⟩
def tail161 := f161 :: tail162
theorem chain161 : tail161.IsChain good := List.isChain_cons_cons.mpr ⟨e161,chain162⟩
def tail160 := f160 :: tail161
theorem chain160 : tail160.IsChain good := List.isChain_cons_cons.mpr ⟨e160,chain161⟩
def tail159 := f159 :: tail160
theorem chain159 : tail159.IsChain good := List.isChain_cons_cons.mpr ⟨e159,chain160⟩
def tail158 := f158 :: tail159
theorem chain158 : tail158.IsChain good := List.isChain_cons_cons.mpr ⟨e158,chain159⟩
def tail157 := f157 :: tail158
theorem chain157 : tail157.IsChain good := List.isChain_cons_cons.mpr ⟨e157,chain158⟩
def tail156 := f156 :: tail157
theorem chain156 : tail156.IsChain good := List.isChain_cons_cons.mpr ⟨e156,chain157⟩
def tail155 := f155 :: tail156
theorem chain155 : tail155.IsChain good := List.isChain_cons_cons.mpr ⟨e155,chain156⟩
def tail154 := f154 :: tail155
theorem chain154 : tail154.IsChain good := List.isChain_cons_cons.mpr ⟨e154,chain155⟩
def tail153 := f153 :: tail154
theorem chain153 : tail153.IsChain good := List.isChain_cons_cons.mpr ⟨e153,chain154⟩
def tail152 := f152 :: tail153
theorem chain152 : tail152.IsChain good := List.isChain_cons_cons.mpr ⟨e152,chain153⟩
def tail151 := f151 :: tail152
theorem chain151 : tail151.IsChain good := List.isChain_cons_cons.mpr ⟨e151,chain152⟩
def tail150 := f150 :: tail151
theorem chain150 : tail150.IsChain good := List.isChain_cons_cons.mpr ⟨e150,chain151⟩
def tail149 := f149 :: tail150
theorem chain149 : tail149.IsChain good := List.isChain_cons_cons.mpr ⟨e149,chain150⟩
def tail148 := f148 :: tail149
theorem chain148 : tail148.IsChain good := List.isChain_cons_cons.mpr ⟨e148,chain149⟩
def tail147 := f147 :: tail148
theorem chain147 : tail147.IsChain good := List.isChain_cons_cons.mpr ⟨e147,chain148⟩
def tail146 := f146 :: tail147
theorem chain146 : tail146.IsChain good := List.isChain_cons_cons.mpr ⟨e146,chain147⟩
def tail145 := f145 :: tail146
theorem chain145 : tail145.IsChain good := List.isChain_cons_cons.mpr ⟨e145,chain146⟩
def tail144 := f144 :: tail145
theorem chain144 : tail144.IsChain good := List.isChain_cons_cons.mpr ⟨e144,chain145⟩
def tail143 := f143 :: tail144
theorem chain143 : tail143.IsChain good := List.isChain_cons_cons.mpr ⟨e143,chain144⟩
def tail142 := f142 :: tail143
theorem chain142 : tail142.IsChain good := List.isChain_cons_cons.mpr ⟨e142,chain143⟩
def tail141 := f141 :: tail142
theorem chain141 : tail141.IsChain good := List.isChain_cons_cons.mpr ⟨e141,chain142⟩
def tail140 := f140 :: tail141
theorem chain140 : tail140.IsChain good := List.isChain_cons_cons.mpr ⟨e140,chain141⟩
def tail139 := f139 :: tail140
theorem chain139 : tail139.IsChain good := List.isChain_cons_cons.mpr ⟨e139,chain140⟩
def tail138 := f138 :: tail139
theorem chain138 : tail138.IsChain good := List.isChain_cons_cons.mpr ⟨e138,chain139⟩
def tail137 := f137 :: tail138
theorem chain137 : tail137.IsChain good := List.isChain_cons_cons.mpr ⟨e137,chain138⟩
def tail136 := f136 :: tail137
theorem chain136 : tail136.IsChain good := List.isChain_cons_cons.mpr ⟨e136,chain137⟩
def tail135 := f135 :: tail136
theorem chain135 : tail135.IsChain good := List.isChain_cons_cons.mpr ⟨e135,chain136⟩
def tail134 := f134 :: tail135
theorem chain134 : tail134.IsChain good := List.isChain_cons_cons.mpr ⟨e134,chain135⟩
def tail133 := f133 :: tail134
theorem chain133 : tail133.IsChain good := List.isChain_cons_cons.mpr ⟨e133,chain134⟩
def tail132 := f132 :: tail133
theorem chain132 : tail132.IsChain good := List.isChain_cons_cons.mpr ⟨e132,chain133⟩
def tail131 := f131 :: tail132
theorem chain131 : tail131.IsChain good := List.isChain_cons_cons.mpr ⟨e131,chain132⟩
def tail130 := f130 :: tail131
theorem chain130 : tail130.IsChain good := List.isChain_cons_cons.mpr ⟨e130,chain131⟩
def tail129 := f129 :: tail130
theorem chain129 : tail129.IsChain good := List.isChain_cons_cons.mpr ⟨e129,chain130⟩
def tail128 := f128 :: tail129
theorem chain128 : tail128.IsChain good := List.isChain_cons_cons.mpr ⟨e128,chain129⟩
def tail127 := f127 :: tail128
theorem chain127 : tail127.IsChain good := List.isChain_cons_cons.mpr ⟨e127,chain128⟩
def tail126 := f126 :: tail127
theorem chain126 : tail126.IsChain good := List.isChain_cons_cons.mpr ⟨e126,chain127⟩
def tail125 := f125 :: tail126
theorem chain125 : tail125.IsChain good := List.isChain_cons_cons.mpr ⟨e125,chain126⟩
def tail124 := f124 :: tail125
theorem chain124 : tail124.IsChain good := List.isChain_cons_cons.mpr ⟨e124,chain125⟩
def tail123 := f123 :: tail124
theorem chain123 : tail123.IsChain good := List.isChain_cons_cons.mpr ⟨e123,chain124⟩
def tail122 := f122 :: tail123
theorem chain122 : tail122.IsChain good := List.isChain_cons_cons.mpr ⟨e122,chain123⟩
def tail121 := f121 :: tail122
theorem chain121 : tail121.IsChain good := List.isChain_cons_cons.mpr ⟨e121,chain122⟩
def tail120 := f120 :: tail121
theorem chain120 : tail120.IsChain good := List.isChain_cons_cons.mpr ⟨e120,chain121⟩
def tail119 := f119 :: tail120
theorem chain119 : tail119.IsChain good := List.isChain_cons_cons.mpr ⟨e119,chain120⟩
def tail118 := f118 :: tail119
theorem chain118 : tail118.IsChain good := List.isChain_cons_cons.mpr ⟨e118,chain119⟩
def tail117 := f117 :: tail118
theorem chain117 : tail117.IsChain good := List.isChain_cons_cons.mpr ⟨e117,chain118⟩
def tail116 := f116 :: tail117
theorem chain116 : tail116.IsChain good := List.isChain_cons_cons.mpr ⟨e116,chain117⟩
def tail115 := f115 :: tail116
theorem chain115 : tail115.IsChain good := List.isChain_cons_cons.mpr ⟨e115,chain116⟩
def tail114 := f114 :: tail115
theorem chain114 : tail114.IsChain good := List.isChain_cons_cons.mpr ⟨e114,chain115⟩
def tail113 := f113 :: tail114
theorem chain113 : tail113.IsChain good := List.isChain_cons_cons.mpr ⟨e113,chain114⟩
def tail112 := f112 :: tail113
theorem chain112 : tail112.IsChain good := List.isChain_cons_cons.mpr ⟨e112,chain113⟩
def tail111 := f111 :: tail112
theorem chain111 : tail111.IsChain good := List.isChain_cons_cons.mpr ⟨e111,chain112⟩
def tail110 := f110 :: tail111
theorem chain110 : tail110.IsChain good := List.isChain_cons_cons.mpr ⟨e110,chain111⟩
def tail109 := f109 :: tail110
theorem chain109 : tail109.IsChain good := List.isChain_cons_cons.mpr ⟨e109,chain110⟩
def tail108 := f108 :: tail109
theorem chain108 : tail108.IsChain good := List.isChain_cons_cons.mpr ⟨e108,chain109⟩
def tail107 := f107 :: tail108
theorem chain107 : tail107.IsChain good := List.isChain_cons_cons.mpr ⟨e107,chain108⟩
def tail106 := f106 :: tail107
theorem chain106 : tail106.IsChain good := List.isChain_cons_cons.mpr ⟨e106,chain107⟩
def tail105 := f105 :: tail106
theorem chain105 : tail105.IsChain good := List.isChain_cons_cons.mpr ⟨e105,chain106⟩
def tail104 := f104 :: tail105
theorem chain104 : tail104.IsChain good := List.isChain_cons_cons.mpr ⟨e104,chain105⟩
def tail103 := f103 :: tail104
theorem chain103 : tail103.IsChain good := List.isChain_cons_cons.mpr ⟨e103,chain104⟩
def tail102 := f102 :: tail103
theorem chain102 : tail102.IsChain good := List.isChain_cons_cons.mpr ⟨e102,chain103⟩
def tail101 := f101 :: tail102
theorem chain101 : tail101.IsChain good := List.isChain_cons_cons.mpr ⟨e101,chain102⟩
def tail100 := f100 :: tail101
theorem chain100 : tail100.IsChain good := List.isChain_cons_cons.mpr ⟨e100,chain101⟩
def tail99 := f99 :: tail100
theorem chain99 : tail99.IsChain good := List.isChain_cons_cons.mpr ⟨e99,chain100⟩
def tail98 := f98 :: tail99
theorem chain98 : tail98.IsChain good := List.isChain_cons_cons.mpr ⟨e98,chain99⟩
def tail97 := f97 :: tail98
theorem chain97 : tail97.IsChain good := List.isChain_cons_cons.mpr ⟨e97,chain98⟩
def tail96 := f96 :: tail97
theorem chain96 : tail96.IsChain good := List.isChain_cons_cons.mpr ⟨e96,chain97⟩
def tail95 := f95 :: tail96
theorem chain95 : tail95.IsChain good := List.isChain_cons_cons.mpr ⟨e95,chain96⟩
def tail94 := f94 :: tail95
theorem chain94 : tail94.IsChain good := List.isChain_cons_cons.mpr ⟨e94,chain95⟩
def tail93 := f93 :: tail94
theorem chain93 : tail93.IsChain good := List.isChain_cons_cons.mpr ⟨e93,chain94⟩
def tail92 := f92 :: tail93
theorem chain92 : tail92.IsChain good := List.isChain_cons_cons.mpr ⟨e92,chain93⟩
def tail91 := f91 :: tail92
theorem chain91 : tail91.IsChain good := List.isChain_cons_cons.mpr ⟨e91,chain92⟩
def tail90 := f90 :: tail91
theorem chain90 : tail90.IsChain good := List.isChain_cons_cons.mpr ⟨e90,chain91⟩
def tail89 := f89 :: tail90
theorem chain89 : tail89.IsChain good := List.isChain_cons_cons.mpr ⟨e89,chain90⟩
def tail88 := f88 :: tail89
theorem chain88 : tail88.IsChain good := List.isChain_cons_cons.mpr ⟨e88,chain89⟩
def tail87 := f87 :: tail88
theorem chain87 : tail87.IsChain good := List.isChain_cons_cons.mpr ⟨e87,chain88⟩
def tail86 := f86 :: tail87
theorem chain86 : tail86.IsChain good := List.isChain_cons_cons.mpr ⟨e86,chain87⟩
def tail85 := f85 :: tail86
theorem chain85 : tail85.IsChain good := List.isChain_cons_cons.mpr ⟨e85,chain86⟩
def tail84 := f84 :: tail85
theorem chain84 : tail84.IsChain good := List.isChain_cons_cons.mpr ⟨e84,chain85⟩
def tail83 := f83 :: tail84
theorem chain83 : tail83.IsChain good := List.isChain_cons_cons.mpr ⟨e83,chain84⟩
def tail82 := f82 :: tail83
theorem chain82 : tail82.IsChain good := List.isChain_cons_cons.mpr ⟨e82,chain83⟩
def tail81 := f81 :: tail82
theorem chain81 : tail81.IsChain good := List.isChain_cons_cons.mpr ⟨e81,chain82⟩
def tail80 := f80 :: tail81
theorem chain80 : tail80.IsChain good := List.isChain_cons_cons.mpr ⟨e80,chain81⟩
def tail79 := f79 :: tail80
theorem chain79 : tail79.IsChain good := List.isChain_cons_cons.mpr ⟨e79,chain80⟩
def tail78 := f78 :: tail79
theorem chain78 : tail78.IsChain good := List.isChain_cons_cons.mpr ⟨e78,chain79⟩
def tail77 := f77 :: tail78
theorem chain77 : tail77.IsChain good := List.isChain_cons_cons.mpr ⟨e77,chain78⟩
def tail76 := f76 :: tail77
theorem chain76 : tail76.IsChain good := List.isChain_cons_cons.mpr ⟨e76,chain77⟩
def tail75 := f75 :: tail76
theorem chain75 : tail75.IsChain good := List.isChain_cons_cons.mpr ⟨e75,chain76⟩
def tail74 := f74 :: tail75
theorem chain74 : tail74.IsChain good := List.isChain_cons_cons.mpr ⟨e74,chain75⟩
def tail73 := f73 :: tail74
theorem chain73 : tail73.IsChain good := List.isChain_cons_cons.mpr ⟨e73,chain74⟩
def tail72 := f72 :: tail73
theorem chain72 : tail72.IsChain good := List.isChain_cons_cons.mpr ⟨e72,chain73⟩
def tail71 := f71 :: tail72
theorem chain71 : tail71.IsChain good := List.isChain_cons_cons.mpr ⟨e71,chain72⟩
def tail70 := f70 :: tail71
theorem chain70 : tail70.IsChain good := List.isChain_cons_cons.mpr ⟨e70,chain71⟩
def tail69 := f69 :: tail70
theorem chain69 : tail69.IsChain good := List.isChain_cons_cons.mpr ⟨e69,chain70⟩
def tail68 := f68 :: tail69
theorem chain68 : tail68.IsChain good := List.isChain_cons_cons.mpr ⟨e68,chain69⟩
def tail67 := f67 :: tail68
theorem chain67 : tail67.IsChain good := List.isChain_cons_cons.mpr ⟨e67,chain68⟩
def tail66 := f66 :: tail67
theorem chain66 : tail66.IsChain good := List.isChain_cons_cons.mpr ⟨e66,chain67⟩
def tail65 := f65 :: tail66
theorem chain65 : tail65.IsChain good := List.isChain_cons_cons.mpr ⟨e65,chain66⟩
def tail64 := f64 :: tail65
theorem chain64 : tail64.IsChain good := List.isChain_cons_cons.mpr ⟨e64,chain65⟩
def tail63 := f63 :: tail64
theorem chain63 : tail63.IsChain good := List.isChain_cons_cons.mpr ⟨e63,chain64⟩
def tail62 := f62 :: tail63
theorem chain62 : tail62.IsChain good := List.isChain_cons_cons.mpr ⟨e62,chain63⟩
def tail61 := f61 :: tail62
theorem chain61 : tail61.IsChain good := List.isChain_cons_cons.mpr ⟨e61,chain62⟩
def tail60 := f60 :: tail61
theorem chain60 : tail60.IsChain good := List.isChain_cons_cons.mpr ⟨e60,chain61⟩
def tail59 := f59 :: tail60
theorem chain59 : tail59.IsChain good := List.isChain_cons_cons.mpr ⟨e59,chain60⟩
def tail58 := f58 :: tail59
theorem chain58 : tail58.IsChain good := List.isChain_cons_cons.mpr ⟨e58,chain59⟩
def tail57 := f57 :: tail58
theorem chain57 : tail57.IsChain good := List.isChain_cons_cons.mpr ⟨e57,chain58⟩
def tail56 := f56 :: tail57
theorem chain56 : tail56.IsChain good := List.isChain_cons_cons.mpr ⟨e56,chain57⟩
def tail55 := f55 :: tail56
theorem chain55 : tail55.IsChain good := List.isChain_cons_cons.mpr ⟨e55,chain56⟩
def tail54 := f54 :: tail55
theorem chain54 : tail54.IsChain good := List.isChain_cons_cons.mpr ⟨e54,chain55⟩
def tail53 := f53 :: tail54
theorem chain53 : tail53.IsChain good := List.isChain_cons_cons.mpr ⟨e53,chain54⟩
def tail52 := f52 :: tail53
theorem chain52 : tail52.IsChain good := List.isChain_cons_cons.mpr ⟨e52,chain53⟩
def tail51 := f51 :: tail52
theorem chain51 : tail51.IsChain good := List.isChain_cons_cons.mpr ⟨e51,chain52⟩
def tail50 := f50 :: tail51
theorem chain50 : tail50.IsChain good := List.isChain_cons_cons.mpr ⟨e50,chain51⟩
def tail49 := f49 :: tail50
theorem chain49 : tail49.IsChain good := List.isChain_cons_cons.mpr ⟨e49,chain50⟩
def tail48 := f48 :: tail49
theorem chain48 : tail48.IsChain good := List.isChain_cons_cons.mpr ⟨e48,chain49⟩
def tail47 := f47 :: tail48
theorem chain47 : tail47.IsChain good := List.isChain_cons_cons.mpr ⟨e47,chain48⟩
def tail46 := f46 :: tail47
theorem chain46 : tail46.IsChain good := List.isChain_cons_cons.mpr ⟨e46,chain47⟩
def tail45 := f45 :: tail46
theorem chain45 : tail45.IsChain good := List.isChain_cons_cons.mpr ⟨e45,chain46⟩
def tail44 := f44 :: tail45
theorem chain44 : tail44.IsChain good := List.isChain_cons_cons.mpr ⟨e44,chain45⟩
def tail43 := f43 :: tail44
theorem chain43 : tail43.IsChain good := List.isChain_cons_cons.mpr ⟨e43,chain44⟩
def tail42 := f42 :: tail43
theorem chain42 : tail42.IsChain good := List.isChain_cons_cons.mpr ⟨e42,chain43⟩
def tail41 := f41 :: tail42
theorem chain41 : tail41.IsChain good := List.isChain_cons_cons.mpr ⟨e41,chain42⟩
def tail40 := f40 :: tail41
theorem chain40 : tail40.IsChain good := List.isChain_cons_cons.mpr ⟨e40,chain41⟩
def tail39 := f39 :: tail40
theorem chain39 : tail39.IsChain good := List.isChain_cons_cons.mpr ⟨e39,chain40⟩
def tail38 := f38 :: tail39
theorem chain38 : tail38.IsChain good := List.isChain_cons_cons.mpr ⟨e38,chain39⟩
def tail37 := f37 :: tail38
theorem chain37 : tail37.IsChain good := List.isChain_cons_cons.mpr ⟨e37,chain38⟩
def tail36 := f36 :: tail37
theorem chain36 : tail36.IsChain good := List.isChain_cons_cons.mpr ⟨e36,chain37⟩
def tail35 := f35 :: tail36
theorem chain35 : tail35.IsChain good := List.isChain_cons_cons.mpr ⟨e35,chain36⟩
def tail34 := f34 :: tail35
theorem chain34 : tail34.IsChain good := List.isChain_cons_cons.mpr ⟨e34,chain35⟩
def tail33 := f33 :: tail34
theorem chain33 : tail33.IsChain good := List.isChain_cons_cons.mpr ⟨e33,chain34⟩
def tail32 := f32 :: tail33
theorem chain32 : tail32.IsChain good := List.isChain_cons_cons.mpr ⟨e32,chain33⟩
def tail31 := f31 :: tail32
theorem chain31 : tail31.IsChain good := List.isChain_cons_cons.mpr ⟨e31,chain32⟩
def tail30 := f30 :: tail31
theorem chain30 : tail30.IsChain good := List.isChain_cons_cons.mpr ⟨e30,chain31⟩
def tail29 := f29 :: tail30
theorem chain29 : tail29.IsChain good := List.isChain_cons_cons.mpr ⟨e29,chain30⟩
def tail28 := f28 :: tail29
theorem chain28 : tail28.IsChain good := List.isChain_cons_cons.mpr ⟨e28,chain29⟩
def tail27 := f27 :: tail28
theorem chain27 : tail27.IsChain good := List.isChain_cons_cons.mpr ⟨e27,chain28⟩
def tail26 := f26 :: tail27
theorem chain26 : tail26.IsChain good := List.isChain_cons_cons.mpr ⟨e26,chain27⟩
def tail25 := f25 :: tail26
theorem chain25 : tail25.IsChain good := List.isChain_cons_cons.mpr ⟨e25,chain26⟩
def tail24 := f24 :: tail25
theorem chain24 : tail24.IsChain good := List.isChain_cons_cons.mpr ⟨e24,chain25⟩
def tail23 := f23 :: tail24
theorem chain23 : tail23.IsChain good := List.isChain_cons_cons.mpr ⟨e23,chain24⟩
def tail22 := f22 :: tail23
theorem chain22 : tail22.IsChain good := List.isChain_cons_cons.mpr ⟨e22,chain23⟩
def tail21 := f21 :: tail22
theorem chain21 : tail21.IsChain good := List.isChain_cons_cons.mpr ⟨e21,chain22⟩
def tail20 := f20 :: tail21
theorem chain20 : tail20.IsChain good := List.isChain_cons_cons.mpr ⟨e20,chain21⟩
def tail19 := f19 :: tail20
theorem chain19 : tail19.IsChain good := List.isChain_cons_cons.mpr ⟨e19,chain20⟩
def tail18 := f18 :: tail19
theorem chain18 : tail18.IsChain good := List.isChain_cons_cons.mpr ⟨e18,chain19⟩
def tail17 := f17 :: tail18
theorem chain17 : tail17.IsChain good := List.isChain_cons_cons.mpr ⟨e17,chain18⟩
def tail16 := f16 :: tail17
theorem chain16 : tail16.IsChain good := List.isChain_cons_cons.mpr ⟨e16,chain17⟩
def tail15 := f15 :: tail16
theorem chain15 : tail15.IsChain good := List.isChain_cons_cons.mpr ⟨e15,chain16⟩
def tail14 := f14 :: tail15
theorem chain14 : tail14.IsChain good := List.isChain_cons_cons.mpr ⟨e14,chain15⟩
def tail13 := f13 :: tail14
theorem chain13 : tail13.IsChain good := List.isChain_cons_cons.mpr ⟨e13,chain14⟩
def tail12 := f12 :: tail13
theorem chain12 : tail12.IsChain good := List.isChain_cons_cons.mpr ⟨e12,chain13⟩
def tail11 := f11 :: tail12
theorem chain11 : tail11.IsChain good := List.isChain_cons_cons.mpr ⟨e11,chain12⟩
def tail10 := f10 :: tail11
theorem chain10 : tail10.IsChain good := List.isChain_cons_cons.mpr ⟨e10,chain11⟩
def tail9 := f9 :: tail10
theorem chain9 : tail9.IsChain good := List.isChain_cons_cons.mpr ⟨e9,chain10⟩
def tail8 := f8 :: tail9
theorem chain8 : tail8.IsChain good := List.isChain_cons_cons.mpr ⟨e8,chain9⟩
def tail7 := f7 :: tail8
theorem chain7 : tail7.IsChain good := List.isChain_cons_cons.mpr ⟨e7,chain8⟩
def tail6 := f6 :: tail7
theorem chain6 : tail6.IsChain good := List.isChain_cons_cons.mpr ⟨e6,chain7⟩
def tail5 := f5 :: tail6
theorem chain5 : tail5.IsChain good := List.isChain_cons_cons.mpr ⟨e5,chain6⟩
def tail4 := f4 :: tail5
theorem chain4 : tail4.IsChain good := List.isChain_cons_cons.mpr ⟨e4,chain5⟩
def tail3 := f3 :: tail4
theorem chain3 : tail3.IsChain good := List.isChain_cons_cons.mpr ⟨e3,chain4⟩
def tail2 := f2 :: tail3
theorem chain2 : tail2.IsChain good := List.isChain_cons_cons.mpr ⟨e2,chain3⟩
def tail1 := f1 :: tail2
theorem chain1 : tail1.IsChain good := List.isChain_cons_cons.mpr ⟨e1,chain2⟩
def tail0 := f0 :: tail1
theorem chain0 : tail0.IsChain good := List.isChain_cons_cons.mpr ⟨e0,chain1⟩
theorem fs_chain : fs.IsChain good := chain0
theorem anchor_eq : anchorOf edge fs = fs := anchor_complete _ _ fs_chain
end Technical.Kernel
