import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97745__k7
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN
-- The gate-elimination block (stepGate to size_ge_add_one_of_restrict) is by flixen5, from step L-meta-70709 (pull request 74583 of this repository), reused under the repository licence, Apache 2.0.

def fn (x : Fin 4 → Bool) : Bool := (64672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,3,4,7,8,9,11,12]

def F : List (List ℕ) := enc2 4 3 (rowFun 4 fn) rows

set_option maxRecDepth 1000000 in
def c_Kw_0 : List Nat := [
0x8000000000000000000000000000000000280000000000004e098128240460880000000000010800000000000000400000f81e0000000e81c0360680c8000000000c0170000580a80000000000000000050000000000000000000004c09011000000080000000000000001e0380000d01802c0500901001c0300500800c01001,
0x80000013025800094124000000001200000008e0000004608a00022000086108000410000000000000010000000000000000000000001f80007c000000000000f40003c0760e8000000000000000007200000038000000000000000dc000000000d81a8000000d0198320620c01782e000000168000000b01580000000015029,
0x800000000000000000000006d0d81ac35069000000000000d019c33000000000328000000000006400018c31000000000308600be00000000000178000000ba000000000b80000005b0b41640005800015c2b0550a8000000000a6148000000a2000000000a00000000000013c00000000000270000000000000009a00000000,
0x8000000000008b114000000001120000000000022043800000000430850000000000010820c00000104000000811001fc3f0000001f4000000001f0000000001ec00000000000000000000003d0000000003c800000000000780ee1d83a874000000000000e6000000000001c8000000001c400000000000000700de00037000,
0x80000000055000000000548a8000000000a714c000000a5148000518a200000000000142280000000000004f8000002784e8000000000009c1360004d0000002644c0000000004b8000000004b0950000000000000025000093124000000000002444800000000000000000000478000000000008e0000000000011a00046000,
0x8cd000000000cc196328000001920000000019031c000000000000000018c00000000000000000c518830c00000184000000c1000000000c017e000000000002f85e8bc000000000000000005d8ba172000000001702dc000b616a2d00000000000000000166000000b21622c0000000002bc5700015a2b00000000000055800,
0x9012003fc7f0fd1f83ec00000000000000000000007d0f91f03dc7b0f51e83cc790001e23c0778ee000000768ec1d63a8748000003a0738e61ca000000e41c6388708000003806f8001bc000000000000006e8000000006e000000000000db000000000da1b2000000d81ae000000d61aa000000d41a6348688d019e33800000,
0x800000000000000000000000000047800000000000000000000000000000000000000000000000000000008e91c0000000011b0004688c91800045c8b115000000000000000000011400000000000000000000002264488891021e438868000000000000021842c8500021242000107000000000000000000010620a41081902,
0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049492123000000000000000000012224200000000000000000000000000000024047c000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

set_option maxRecDepth 1000000 in
def c_P_0 : List Nat := [
0x8005a24bc6d4be24c0016792e1b12f8930005984b46b4be24c0016392c1a92f89300058a4ac68cbe24c0015f92a1d577c928004064a474ddf24a0009d9281d177c928000d649c6f5df24a0025f12619f2e86725a1092f4680061bea304d4bf1a35e8758381c6af85b5ac1d81a873cb31a52d469cb71ab2e46bcc11b2002ef925,
0xc540de7e0041f726419c659fd1007ec3f9391de804781371da7fc7757a1d64ec942bf2541ac93ac525777c92a03252b5898800b5b198998b770e0b43600225c014348ba26a4249990726241a2a06e2723bc9b8edaf43ad5f92a0d649c9d92858a4aeef9250016b4331f72643765f126000b58988dc97c498002d426036e5f126,
0x9f70fb198999ff1dc4dc76a011e04e477d7a1d64ec942bf2541ac93acf25cb3096a03252002d693500a4cc179312304bc8bb8616e1b00106718e1a45e9352171943dc560e24e4779371db5e8759f70fa7e43f4662664ec942bf2541ac93ad4260b1c965df24a002d69fb2680149882e25e45dc30b70d8008348ba26a42899908,
0x8ff0323f40c10726e0008235527601ce386638a194e486a3961ace79380007321a432274020ff9113fa440fd90f3f2438fb90d27044d01929bbe496d69350008009c8e6b5a4d4001cf270396d693500041c9b8e4b5a4d40003926c0149a83026246097917266465c30b70d8008348c40ce2fe2f0788ba1ccfe0083f64d0fc87e,
0x85438a14c8213b838261aa0970680041b93c076471460330d8448e7938b5a4d41c936bbe49500139000e1c9c93d20a410021cc27440c149010463fc110fd0430d45943315cdac56b631460ec8e29b078e5460aa3086e7464aa508ee7c6686c2256b49a90726eb5898a0027377c92ad4260b30968002720dc9e00420606c8081a,
0x92219e4786691d6b4074038e01a6386bd8ed20a4f94d0768b82fd3403a7282f96292b4004e56612d0004dd2d86706e7307e9400083fc158fd05440414103048db05836a156d885090726e0014daa354a4101a93f20a0ec531cc00ed88131cb208724819c720471480dad26a73c9c0004d2a6c8293e00e734829cb0ac7242a9c7,
0xacc25a0e49b2d4260b589880070e19c7f943006334070cb01a000690ce1a0ca0a1006332124cb84832a12cc984a7d420df8886004000028874b40c4038e033638abd8ed26c0149c93d25e0b49a8302620b89982f2764a0003874c00219494110e0100026106c02446803104e345c330020ca006b23013150380ca006a484e0d1,
0x8cb020000690d019ccc0a200319a04465810662234041416505093083671a2e22a0705242706892319e47dad01e1a6386bd8ed39a15e0e89906c0041a93f548206330cb5441f2320c707626daa93b20a4f94d0768b82fd3403a7282f94686d89e2cd2d03126c0149c93d25e0b49a8302620b89982f58a4ad001392764a15f92a,
0x84f7e6229fe8900080000188232a3c8c98f1646028660031965140488d6605112d03100e380698e133638abd8ed26c0149c93d25e0b49a8302620b89982f2764a0003874d23413126c19c5180000511e00c41334026c8c04a5a06201c7057b1da4d80293927a4bc169350604c41713305e4ec9400070e9b0040cb28a00c66811,
0x8d12487247e1c71f67147d35c04001c7057b1da7342bc1d1320d80083527ea9040c66196a883e46418e0ec4db552764149f29a0ed1705fa68074e505f28d0db13c59a5a0624d80293927a4bc169350604c41713305eb4497a00272b1c961cf2716b49a93b250afc952cc25a0e49b2d4260b589880070e19c8094700c65c26199,
0xa8d0db19865c6418f1705fb9417d13c598660041b48d25a0624d80293927a1a45a1350604cc1793105c4bc169cf2716b49a90726e0e49b200272b5898ad4260b3096abf2541ac9393b250000ff3872900000488d00a224018826600499500f64602c671464da0fdcc8c58c01e93183853c2a9c78bb85c1922b07239401d4a09f,
0x81d1f8010819491a6386bd8ed58a4ad6b1310d649d0013920e4dc0006c4d24dc031043984007f0372944001d8a939401d4e0a73923fce38fe38a3f5b2027b5a4d4e79380007301b90329201ce59003923fce38fe38a3f48100420251c7f9431fa500e685783a2641b00106a4fc1d89b6aa4ec8293e5482055107c5341d93403a,
0x8ed6aa4ed6b1314004e41c93658a4ad5f92a0d649c001cc06c9a43613700c4107e94c0020d45803b14ca9040a9a0ed19865c5c17ed8810b6d0540e49b200272b5898acc25a0001b0fd0ce52c0000510e00c4a26106c9c82338d170e78650660041a45d00911acec0b4540e0cc0a232828432801a92138344910cf23c3348eb5a,
0x8447180d0359275ac4c56292b0001b09794f00a4dc1893927a4d41813305e4c41712f05a4ec940004b4e1ca700319a05c65816000348670d06765346639f08d19c40a73128a94580020000d00080510e0ec4da6106ca3436b8d17313c5a86800419ca580911acec0b330288ca0a10ca006344910cf23c3348eb6d05434c70d7b,
0xd7b2a4000039530041a46186717ce581eb950724d0029332a24c4a812f29e4e48906d16ee1ca41ff1dc4dc7686b24eb3c972cc25a4ec945df24a8009cabf254002bd95200419c63069178e742038e06e1ac93ad4260b1c960000d84cca88020ce328348b973e115c60350d649d6b13158a4ac0006c262540010671941a45cb9f,
0x93600a4e49e9350604cc1793105c4bc16b9d192e5460b8616e34caa0072a64ec942d4260b3096abf2540000106d2b0520ff90c70c0c89b00526a558999512625409794f27244aef9252764a10013900096c361570041a46186717ce581eb950721ac93acf25cb30968000d84d4ab0e2af65480019b2aa386bd95200034caa0e0,
0x83b14ca9040a9a0ed19865c5c17ed881136d0568009cac72580e49b2d6262b30968001fee3e128672b40041b89c06a2c01d8a65261c1520815341da2a8b88cc32e2e0bf0cc008348b96b4079b10226da0ac1c9364004e56292b5ac4c56612d0d649c0006c1fee34ac8151a05106781267224d9888c008001388424d20ec0491b,
0x953000009300ce2ba3e4cc006012214cb8f832a3dcc98f6646032bd9523365540025a1a25700106917819cad4240bae381c2621120100000910a7308fb2a01ec8c05a5b2ae4d8029352ac4bca79312a04cca89392241b4ac06b24eb1c960072a75eca913b2508009cddf24a000011041fe33cad8725282822b8bb06c0041a8b0,
0x90726f5eca95ad26a000820cf1fc664e61c92be010819152024507e94b074004e486106e280e585e85818e1205d8541801a93f548206330cb5441f2320c75341da2e0bf20e4dc1c9364004e56612d5a84c16b1310004107f2694c69ac33a9439a578018cd01432c04b2210a0200000510eca0a10d12b896cab86d2b034caa007,
0x8f5008000048851fe56cca8f43263cd9801265403d9180b4b655c9b00526a5589794f26254099951272448369580724d88393700e54ebd9524004e56392c5ac4c56a1305984b4359273365549d928bbe4940000220833cb0807396484e38fb38a3e8e7938af654ad693500041067805332730e41012c0010809202063fc7e91e,
0x9512724488393700e54c1c9362764a100139bbe4940006c2083f934a9b068730810362c60041d89e06e525ad81f0724d8002920687308196215eda81483a00240802037294404b01c92be3f48f1cd2bc0d49fa950e4a9040aa20f8a683b45717719865c6418f1705f8660049a847069178fe82738e070660032621129a046197,
0x8fb38a3e9ae0206b62708014a06c58c8196226c0149a95625e53c989502665449c91206a4fd520818cc32d5107c8c831d4d0768b82fccd95559e4b90013958e4b0e7938b5a4d4039535984b56a1305ac4c49d928bbe4940006c2080147f2690cea48c919439859011900008d8c530fd2980e80093600a4d4ab12f29e4c4a8133,
0x8360122213015d6605119d94d6505086796126c0149a95625e53c989502665449c9121a25712d9570da560839370724d90013958a4ad6b1315a84c16612d0d649c039531a65509d928bbe49400002208594473fa09c9ac1f19800ce5c611970991783cbf3114a70542630710b03138f17672803c560e47247e29413e0ec4f1c7,
0xa5b2ae4d4ab1332a24c4a812f29e4e48906d2b08009cacc25a1ac93abf2556b49a9cf2704ec945df24a000011660084048a10322a3f4a583a0020dc4e9c90b472c2f4220b70a8301cc2c8654291930a20d49fc0212ca4c382a41029c8232a20f8a683b45517119865b9e19519063c5c17e198012681183fcac8691720100038c,
0x80020a0ecb40b50d000a2706d0ce2f94609b72a0e9aa81c26c0152d95726a558999512625409794f272448368b770e520ff8744d24fa2e07757e4a8359274004e56612d2764a2ef9250004141da9b2ce4f94d0764d00ea2e0bf7282f8330020d22d62706d51826c1d10539801ce590439240ce390238a405aa81c2085949b005,
0xabf254e1cb60000da5bc42b232d496cb58000125b8ae25b2d60006896d29c96cb580070e5b0410022ccc8cb50004b65ac018d101833c058cd01432c048d32a80019196a2d00e882dad26a000e69052d21b54609b89e2d5aa81c0d00092d9570da2ddc39483fe1d4338bf4d00962e8766c42954d9675984b43592757e4a900139,
0xc4f2f00083696f0d649c339760001a0bb94d19e0519d094670245390464e0105cf0ca7383186896d1a65500116626c5d56b1315a84c0000672ec0149d9282725c0999732625c89797126a5d0001362ea5583696f0004d4ba1510da5bc001332e65403696f0004c4b914f0da5bc0012f2e244900139bbe4943696f0004e4b80b7,
0xb55276a74c083926c41c9ba8d2fa0008229b6c46083ca0027317cbe00053a6043920027315cbd80052a60038200273154bd0005265fc1b1362eae34bc8004c25f836a0027313cbc00051a5f4622cf25c1a0bb8008be5f05eac72581a0bb8008ae5ec5d2c52561a0bb8008aa5e85cac52561a0bb80071a5e45aabf2541a0bb800,
0x9cd53661840aa5163198664350d8e7c232002721a0bbad62624d8ba80039a0d53918500c65c7a9950a464c288ce29b0084ab3a12866caad7b2a4024b70d12da34caa0022cc000cc273308010808201fe0787e81d6ba27dad89c20e4dd4a9805265fc001042040dcc18a76c809c1b0012040101a8a120208c7f8221fa0841d89b,
0x891800248cd9554c25f8011661a25b4699540006613898830a0d000a733080dc5219909b0a8303f81169a01d3941811743b29b30c0ec4db55276414b483926c008b31362ea1a0bbacc25a8009ca8d2fa000e6987116fe426a680be660c242a1449c8c28340020dcc1903048d88c103b136d549d9052d2008b303926ca34be800,
0xad62620e49b00006c9c8c593b6a826c8291651a5f4e69870000ecc510039401c8100439219c808288642b1b50ab38e1a4e286820a0b07f82b1fa0aa1a0b16d82c01a001548206330cc73e11ad693539a61ce793820e4dc1c9364004e56b1310d05dc9b1750000d9392a30746240319509664c253f110cca0a10cf02865c28338,
0x92d26c5d4011661a25b4699540766281c9360000d8c60fc39001c8000439617881824854289b11825341da2e0c072a0e93488b7f2134cc18838e1a4e286820a0b07f82b1fa0a9380418682c5b60b0738321520818ca1f2330cc546625cf846068006d6935076628e698739e4e0839374004e4341775984b49b1750045996a130,
0xc2331a000e39910b108cc680038a6405429d3020d8c600085a63c502953000d8c600084a6384ea932fe0d8c6000846634020fd23c3fc8f90105041412903048da855b62142a883e29a0ed1906445c180e7420b950749c448a69116ce40a3f909a338a6998308ce84a2723160d00090726f5eca91cd30e8009c8682eeb50982cc,
0x100e73c9c1c732272cc99cd30e714c81c9324000ca06285a63c001cb3261721298e000724c9059]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem sub_lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (64672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
    4 ≤ t :=
  size_of_unsat2 4 3 fn rows (by decide) unsat

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

inductive WVal where
  | const (b : Bool)
  | wire (idx : ℕ)

def evalWVal (w : List Bool) : WVal → Bool
  | .const b => b
  | .wire idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .wire idx :: rest => idx :: extractWires rest
  | .const _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .const c :: rest => (c == b) || hasConst b rest
  | .wire _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.const false))
  match g.op with
  | .not =>
    match vs.headD (.const false) with
    | .const b => (gs', m ++ [.const (!b)])
    | .wire idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.wire (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.const false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.const true])
      | [idx] => (gs', m ++ [.wire idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.wire (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.const true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.const false])
      | [idx] => (gs', m ++ [.wire idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.wire (n + gs'.length)])
  | _ => (gs', m ++ [.const false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .const c else if k < i then .wire k else .wire (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .wire a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | const _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | wire idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .const b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .const _ => True | .wire idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | const c => rfl
  | wire idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .const _ => True | .wire idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.const false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | const _ => trivial
  | wire idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.const false) ∈ m ∨ m.getD k (.const false) = .const false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.const false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.const false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.const false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .const _ => True | .wire idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .const _ => True | .wire idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.wire (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.const false) with | .const _ => True | .wire idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.const false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.const true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .wire a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.wire a) ha
          simpa [hop] using hsame (.wire a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.const true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.const false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .wire a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.wire a) ha
          simpa [hop] using hsame (.wire a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.const false) with
    | const b =>
      simpa [hop] using hsame (.const (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | wire idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.const false) = .const b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .const b ∈ g.inputs.map (fun v => m.getD v (.const false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.const false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.const false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.const false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .const b ∈ g.inputs.map (fun v => m.getD v (.const false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.const false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.const false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.const false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.const false) = .const b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.const false) = .const b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.const false) with
  | const b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | wire out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.const false) = .const c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.const false) = .const c →
            (l.foldl (stepGate n) a).2.getD i.val (.const false) = .const c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.const false) = .const c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.const false) = .const c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega

def f0 (x : Fin 7 → Bool) : Bool := (340282365732515954637206353204171767808 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18445899429651152896 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 5 → Bool) : Bool := (4244414464 : ℕ).testBit (tableIndex x)

theorem eq1 : (fun x : Fin 6 → Bool => f0 (insertBit ⟨0, by omega⟩ false x)) = f1 := by
  funext x
  revert x
  decide +kernel

theorem eq2 : (fun x : Fin 5 → Bool => f1 (insertBit ⟨2, by omega⟩ false x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem eq3 : (fun x : Fin 4 → Bool => f2 (insertBit ⟨3, by omega⟩ true x)) = fn := by
  funext x
  revert x
  decide +kernel

theorem lower2 : ∀ t : ℕ, HasCircuitSize 5 f2 t → 5 ≤ t := by
  have h := size_ge_add_one_of_restrict f2 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    4 (by rw [eq3]; exact sub_lower)
  exact h

theorem lower1 : ∀ t : ℕ, HasCircuitSize 6 f1 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f1 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 5 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (13 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq2]; exact lower2)
  exact h

theorem lower : ∀ t : ℕ, HasCircuitSize 7 f0 t → 7 ≤ t := by
  have h := size_ge_add_one_of_restrict f0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 6 => (24 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (20 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq1]; exact lower1)
  exact h

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [2, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 12]] 13

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 f0 7 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97745__k7

theorem PEqualNP.Outside.V_meta_97745__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515954637206353204171767808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732515954637206353204171767808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97745__k7.upper, PEqualNP.Outside.V_meta_97745__k7.lower⟩
