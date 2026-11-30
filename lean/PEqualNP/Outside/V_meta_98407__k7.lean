import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_98407__k7
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN
-- The gate-elimination block (stepGate to size_ge_add_one_of_restrict) is by flixen5, from step L-meta-70709 (pull request 74583 of this repository), reused under the repository licence, Apache 2.0.

def fn (x : Fin 4 → Bool) : Bool := (63656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,2,3,4,5,9,10,11,12]

def F : List (List ℕ) := enc2 4 3 (rowFun 4 fn) rows

set_option maxRecDepth 1000000 in
def c_Kw_0 : List Nat := [
0x834000000198000640c41802f05c0000000000000016800000000160000560a8148280000000002700009812800000090118220420800001f03c0740e0000000000d81a000064000180000000000002e05800000000054000000000500000000004c090110200000780e01a0300000000002c0500901001c0300500800c01001,
0x8560aa00000000000000000000a8000000000000000000000014c290510000002800009e0002704d000000260000000000004b000000250000000002480009011c230450000000000000011021800000108000000001042003f07c0f41e03b000000000000000e81c8000000001c000000000000000000dc0003600000000035,
0x8770001d83a8740001cc000000e41c4000700000000006f0dc1b43606b0d4000000000001a43400000019c000660ca190318000000003100000000000000000000308000c000000000000000000000be0002f0000000002e8000000002e05b000000000000000000000000000000000000168000000b2000000000b00002b800,
0x8000000000009d000000000000000000000013826c4d0001320000009800025c4b095128000000000000004980000000000092000000000911200004788e11a0000000011822c450000000004480000022043886000000000000000004280010820c41081000200000000fe1f83e8000f80003d8000000000007a0001e43c000,
0x8bc00000000000176000000000000005d000000000000000000005c8b8000000000b716c0000000016a000000b4000000000b3000000000b2162000000000002c05780000000057000000000000ad0002b05580015400000000152000000000002a0538000000000000014c000000a5000000520a3144284000a013e0004f000,
0x8001d43a4000e81ce39800000000000000e51c8000000001c63880000000038470000000000000000000006f8de1ba000000dc1b6000000da1b2360000001ae358000d5000350698d21a20000000000034067800000000670cd000330000cb194324640c718c000000c51880000000000030c610c1180000000bf17c2f400000,
0x80000000089000000000889100000008790e21a0000010c2164288490820e000001060000000010520840c000000000000000020440400000000000800ff1fc000000001fa000000fc1f63e8000001f2000000f8000000000f71ec000000000003d47a0f3000000790000003c4000000003c0778001dc000000ed1d83ac00000,
0x8002804fc0013e000000000000000000013d2784ec9d1392704dc9b1352684cc991312604bc0000000000000000000000000000000009712d2584ac951292500000012724c494921230000009112124047c0000023c4748e11b0000008d1190004600000000000000117000000001160000000000022a0000000022800089800,
0x800000000000002b65680000000000000000000000ac8000005600000000000000000000000ab80000000000000000000001560000000015500000000000000000001542a6000000002a4000a895029e0000000029c534a6000000000000002960000000000000000000000528a494828e518a29440000000000000050ca1141,
0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af15d2b800000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

set_option maxRecDepth 1000000 in
def c_P_0 : List Nat := [
0x8005a25a0894be2be001641672232f8af80058e59887cbe2be001621652192f8af800586590854be2be0015f96324977caf00040658891ddf2bc0009d96124577caf0000d65808c5df2bc0025f15f2112e883a5a14d2f484806232a3060cbf2155e89283823aaf8745ac24c1a890cb52172dc86cb921d2cc89cc1220002ef95e,
0x8672087f4519fb1444e494a012544dc939ff2515e89293b2c2afcb186b2c0b0cb25df2bc80cb12d62d6002d6c662da3a5c383a0d8008970050d23ec9a9402664f89893d8c025c9c92926e49ebd12557e58c3596027658568968bbe578005ad0cc7dcb611797c57c002d62d645a5f15f000b50b511597c57c002d32d24525f15f,
0x93724e804951392535e89293b2c2afcb186b2c0b44b42c42ca80cb1000b5a5bc029330784c4a792f29ce187486c0041a47a0671de4d4a1456123154461392524dc93d7a24a7dc501f9143198b693b2c2afcb186b2c0b1cb32c42cb77caf000b5a7ecb70052620ec9794e70c3a4360020d23b09a9412664fe290883f0020fb96c,
0x800208d54ba80738e1f4e287c392208e588339e5c8001cc8690c8ba0083fe520fe9473f6518fc9453ee5109c14a40658aef95eb5a5bc002002e6482d696f00073cb911fb5a5bc001072e247ad696f0000e4b800526a0f49894f25e5389995070c3a4360020d23ec338ef8c02622a88d3f8020fd96e3f2284fb8a08cc5b4ff928,
0x9535181003614939e5cad696f0725c2ef95e4005cc003872725dc9e104008730ba10306e404170ff0503f413c351c70cc7036b1bed7c69b5b1940eca9a93090e3478a9709ce447c2a30ace74812a50b2e7c8306c2936b4b79072e2b58b5a002e777caf2d42d4b20b3ac42ca0009c8372ec010818222020847f8201fa07c83971,
0x97852423e2a0ef4c0119c60ee5a25a100173588594001374b619c1b9cc1fa5e8020fd0703fc1690305440414b6c1c4d786835a18e41cb8800526a5d5290406a5e49e03b19a73003b5a05672c9d9c927471c9c9c52716b4b79cf2e400130a9320a5e0039cd27872c329c90c871c319c50c4410bac1c17cd505e8340020dcbb03b,
0x83c2765840038719c3412f26c2f8000048a90062959380b6460246500300a2d0668164b40f80391a1a646ebd92726c0149c97725e0e89a83d2620ec9983c2765840038719c3412f26c66a5ec5a0040009b42900915a00c52b991f2cd00ab2801ec8c04c6013632801a9e1b0344ad8cf2b2334ab36606401c8d0d32375ec93905,
0x83b2660f1639664005cd6996939e5c961964b5a5bc9d96157e58d621650725c1641675ac5ac003870ce3fcbf0000122b4028a86500419300c19800c018b3196054000061a4984670d04bc9b59a17d0000145400314ac98063230143300180916a32c0ab352f69681f00723434c8dd7b24e4d8029392ee4bc1d13507a4c41d933,
0xa9419e9bc29c240de97c21b9b1fa72003b8b1d51884e1cb0e714845aa01bb0986a290186344ae0cf2b471c981c525eda01ab5f05ad601280723434c8d99b2395ec939cd0cd0745f8360020d4bcaa41491988229612b1607b03b184d54ba9052f0a4847c541de9802338c1dca3443c4f1ca9681f13600a4e4bb92f0744d41e931,
0xb873021b0e500784432ce493338e4c8e29316b60a4e7972b5a5bc002930740dce610130001ce493338e4c8800043961e0e28762060ce178d96ce360e7972b5a5bc839710004101d0373983f07f29e2fe018cb85c332180ca85f7e62bdff8b8008000018a5646024c992b19400c048b619a0599a17d4d85f13184a71e3ca2b092,
0x9373924d8e393538a4d0810042026007f97e1fa5e8e686683a2fc1b00106a5e41d8c26aa5d4829785482914b09552423d3004651a21e331048b03da2a0ef7183ba278e50cc008369514b40f89b0052725dc348e626a0f49983c2620ec9783a39e5cad696f20e5c41c9704005cd6b16b59059d6216557e58c35960276584001fe,
0x8ee2765856b16b59059d621650004e09b06730a412338a40cc009528e40d23b1b68388a422c7e0045203108093286a206100675ac5ad001730d65816196420e5c6d696f0001b0820fe2040dce3984008404988fd25c41cb8dad2de000820fe074408e298300e72c9b9c926c71c9a9c526873cb95ad2de000e603a206608039cb,
0xb6c0d8e78c48041fe5707e95b20e5c40057a398408801041a2620000031740145a00914ecec0db3402ac8c0480714c0012d26c4e632cc380526a1409784f266124988417323e9c78f37163ac340020ce6149c9492765856896858e599619640d658100173bbe5780006c26c6180292f0ae4c42593508a4cc2239e206e407ab8c,
0xad42d577caf00026e32dc398b00c654309972a90085d80400000c5d2720b0e78c499325602453a5b07e1b47480723466c8e323012cec0dc240dedb41c1992ab5ec93905274afcb1dad2de0009b8cb3980e8e48fd70c628008351c40dc67aa4148a544946620b15c7a06800419c818392e0800b9ad62d6b1cb306b2c00001d425,
0x80026e724361cd31c2e4020004e21fc018ba01229ce61566760719c01a6460280391a8661f88293ab5a5bc0057a3923f52d27319a6343ca6c30e730c542f0ee96c1fa720b0e78c486d1d2db41c4240deafcb180026e0e8e48fd70c32cc60b94e215402000012549ce902006294361434b40f8ff18100e46abd9276460259c019,
0x8cb3169681f38631e34c8dd7b24f0743210126640c9b1052756b4b780026e0e8e48fd32000c679591a2620e698e19a6346598c4e4161cf1894b60fc368e91a646ebd9278481bc809332064d88293a6da0e15f963b5a5bc001370747247eb8631e008348f30ce401c704a73a151310704e21fe1206f8661f83596058e5996a16a,
0x8686aa5d48293a59059d001730d65815f96320e5c6d696f0007247e06c07664814900008d68660ff298a4c4803a003154470371800d45ea6108ea304338d1e31384286c2869681f1fe3030743210326c71c33c210d0d54ba90527441cb8a002e60e4b82c42cb77caf5ad2de0009b9c91f8e1cc880319e564669561a2620e6866,
0xa5a4ca9786699425a6500300914e65cab9992b064c96323014330018cb30e9b4293991f41a0010671df15447a9319108c358cf2b4734c710527434c8d99b2395ec9393630cb44b406b2c0b10b2a002e76b4b78003923fc360d04e69681a9931ed1644a866004a5c6b0691ced781744e10e4000228c1843fca610326c71c33c21,
0xc5612514845aa01baa5067a901860d80083532696c1f99b23834c8d8072349c82c0cf2b4344c43873235ec93b9e312734c713630d09037b5804ada01ab6d0723f80210126640c9b105274b1cb32d32d2b0cb22c82ce1acb02002e60e4b81072e36b4b78003923f01d06c32a000018b000a2a0048a765a0519300c64602800006,
0x80026c664cb86d1d2e1ccb2bf2c6000e48fc3306541d9920007247e06c32e0149b9912725dc9a83d2660f09883b25e0e89d9610007247e38732c018cb85c332180ca8617e62bdff8b88042ec020003264ac018ba01229d9d81b6460246500319a6513184a4de14d2f8434c8131c78f27363f5c58ea7203d4330020d23b23109c,
0xa6c0a298423a5a07c7f8a8b981f8e3478b861d2d540fb5a04ed98190392e0800b9936332b44b42c42caafcb18001fa1b4cf99007652ce28691f86621186b26c664001c933c472bd99a00066cce91baf6668000d333846abd99a00001ccd92726c6640057b3340149c97726a0f49983c2620ec9783a70c3a4361862765855f963,
0x9a11a66700399b00098937273194984661a3006344090cf02234cce000194331949a200633c098d1030cac5733716e34cce0004c49b8650cc00a684371cc00e980231c70d4e3078423193154479c933c73cb9136332b10b2a002e6001ad9c406a1a4e52923400041d8db06e3281a8bd53c2694989051821a300998aa23a27085,
0x8fe8c23edcc8fa71e3cdc58eb0d0008339048ce291528e26b409db30326da0e12d83f70e604ff9430da67c6999caf66689b1994005cd6b16b5a65a56896858e599619640d6582ef95e0003f4e203534a000018ba00a2a0048a76760719300c6460280399b0009692f27319a690018d103c33c0eb3b17802000003154ca4d1005,
0xa002e6b1cb31363336b4b78392e01acb02d12d0b10b2ddf2bcb58b58001fa0e8661a700e7343d9cb0f50c46f2a113918c7eb9a0a6724cf1cf2e4800b9ad32d24d8cc8003880dc339c64de698018d12b633cac9cd0da984d18cd3490886429234072c3c42f1ae4141a0cb30e9c82c26f0a6a7c4da6d0a498c2525f086e7882b9b,
0xac42ca1acb02d12d0800b98392e16b4b7ddf2bc0007e83a35000c6895b19e564e687184a33d4a8928ae3c9c704a4c468c659874da149cc8f94e4161cf1034b60fdc39813fe50d379a638e610829784c0119c60ee5243288182a6b409c7f8256b2090330020d23ee3009b53c361b30320da67c1b00106a694e292e1a6672bd99a,
0x887526335460c20746a03699f6b409daa81f0d65816216557e58d001730003f4d480000a2dc018b001229d9b01765a0519180a19869d379a638e610829784c8131300467203d5c60ee0cc008348fb8c026d490ca53c3601b00106a694e292e6cc0c87f8256b20908182a6b409d2d83f70e604ff9430da67c0399b26c66564167,
0x86d1e202456b8c08ec9806328020cb40a33602e64c960fd35241cb88392e0800b9ac72cc4d8cc99b33ab4cb4ac32c8b58b5ac82ceb10b286b2c001ccdd7b33400066a613580107f828206099ad8cd6b03148094d1fa6a483971392678002935204101d9ab00c6642d9970b466cce800324651f89aa00419c778691cf15447c4e,
0x83518ed6c148392e00013003a202a4cd68042060d88082c1fe095b48dd6ba339ac8c306c0041d9ab52a24a2b8f271c129310af7e4170cb0063321781a9797e82c8829785422714888b5482914b0954c81314908f8c63f6298ea8cc4122c0f67203d62a0ef0cc008348fe71410dcd0534bc2a1370b7008000018ab7e26a8ca92d,
0xb5f05ad6012a9111714c7629612b1607bb91098994ca25f086e2c75a5b07ee1cc09ff2861a00106d35c19c7738d08c984d60392e0800b9ac82ceb10b29363321acb000733777caf2c32c80006683a1fe6bc528020009681f0092a4e1874b2301401456261358ca0080073364d8ccabf2c60006686d35c1b6110cb3986001b001,
0x8dd6d00d81b0012040101a979542272318ff52c2562c0f7722131329945482923310573e161399a44be10dc58eb4b60fdc39813fe50c809ad52423e2a0f00d0008369ae0ce3b9c68464c26b07f9af0725c07e9a920e5c5001735885949b1990d65816b16bbbe5796196459059c0399b5a65a4000cd074410d800106a3401b8c3,
0x8940ce3d9320308b2255af0d54005cd5f9630d65809b19959059c0003b20aa58d98342086adb30da0746c54908f53e26d3685252222e2a0f08c23edcc8fa8a63b0340020da6b8338ee71a119309ac4005cc9b1995885956896858659035960000334d900739a4f0e593b38e4e4e29382086c2d696f39e5c8e499e0003341d1b1,
0x8ff050dac70b5b19aa884f29211f19080c541de404a69053683f4d49072e2800b9ad42d4b10b29c933c0001d86736a21d460c289e39daa8230d00092d83f0da545c39810ce3d4ff893722131328316be35a2c09652c6cd6416726c6643596057e58d001730000ec829b410ea306144f1ced541186800496c1f86d2a2e1cc09ff,
0x9fe2a23f4d49072e20e4b803b36c800b9936332b50b52c82ceafcb1ac42ca0003690436e0107f8252060a9ac8c66b43314808a526242290898aa239308474bc108ff15171a3c5c50ed0d8008339b50d239e27087518309aa97520a6d08094d1fa6a4839714005cc9b199588595619640d65815f9633926780003b36c01081837,
0x9813fe6e80038737650c9b199bbe578369b90007fcdd1b720a6e00006d37201ce693c3964ece393938a4e0e499e39e5cad696f0766d800105370010818372020b87f8286d637daf8d36b63281b00106a2f5aa9755262422a88e4c211dc68f151821a270854b40f9c30e952e25a2c8934ca135c88f854627e3289d4e2155ce902,
0x99a20a6e09b19959059d001735885941d9b60725c16396658659000069202a58df8151946859a8b44c6129c78f34da149cc8fa4de14dcd8fe19a6c89b1995a65a56896858e5980006900a6f8031932566542e9990b665c2d00915a328d13f4162fc055b2815466cced7b334334d90004c2994019bd07e4d8ccb873760012d9bc,
0x807336724cf1cf2e44d8ccac42ca800b98392e00ecdb5ad2de414dc0fd35241cb8ac72ccb0cb20000d24087f1c000633c068cb01ec9854b2915a0200000337a344ae9cd0ea990263901ef09c6945912a97c21b8b1d6014df35e05c9802338c1e115447a9318e0d00083719cd701629512515c7a35b052334d90d333801ccdd7b,
0x8cd36496cde136332b58b59c933c73cb92002e60e4b803b36d6b4b7ad32d2b44b42c72ccb0cb20000d23fce08031a20386780d19603d930a96522b4040000066f53207439801ce587384c3454b1bf4c0119c60f08aa23d498c70680041b8ce38e4c9ae02c6b60a4e29832000112f8437163ad4a8928ae3d0029be19a6c86999c,
0x9be53e26d2f8438c23edc58eb19a6c86999c00e66c9b199588595641674005cc1c9700766d9689685865900006938468c659874c01b539058844321cf105524680e60078ce290e587a54a38a188dc0680041b8c338e4c0e292f6da0e5b40356b40a1ac02552222e298ec4c6129c78f34da149cc8fa4de14dcd8fe542272318ff,
0x866386001cf1c81ecb20b38663860022c1c71eab20b3866386001c81c61deb10b28663860022a1c51dcb10b2866386001c61c40041b4dc86b2c01a4e10000cc70c018d101c33c068cb01ec9854b2915a0200000337a98023264098e30783901ef15447c5912aa4c63a971a00d0008371b0d9819b5f05ed6c151023803fce0805,
0xa60394334d903b36d6b4b780019440ce90010766d81c97006a740000363a25e5491cb52c734829b854873c000353a0291001738cc724002a439e1609b19973c7200027239c255001738b071c0029639a1309b1997207180026439823d001738a8714002923961189b199718710002603944116b16b0cc70c0046639240d6b16b,
0x8d33395eccd1053703f4d49072e20d8e883b36ca48e58001947504929419f15c794240e2e38252623469bcd31c510071c394341090983aa002e60d8e8ac72cc198e19363329c8e7260394334d9264398000651cd3a62494a0cf8ae3ca1207171c129311a34de698e618238e4d4e29344005cc1b1d158e598331c326c665391ce,
0x80739e5c8e499e39a770e29da39676c001c63ba1e5361d585e764001cd3b81e2179d900072ced87685e764001c53b43641b1d153e7600042f3b226d001738c275c0029f3b03e4331c35a25a1cc1d6001184eb85226c665361d5000e60eb1874b66f1391ce1947500026c3aa00c6795a1a26207f004202600e69d3206748669b2,
0x24c01d9b6b5a5bce31dd1fc778001df2fe414dc03b36c3f4d48363a2a7cec1cd3b80007f1de]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem sub_lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (63656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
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

def f0 (x : Fin 7 → Bool) : Bool := (340281920767581325464054253560822497280 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (18410865360027779072 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 5 → Bool) : Bool := (4171759616 : ℕ).testBit (tableIndex x)

theorem eq1 : (fun x : Fin 6 → Bool => f0 (insertBit ⟨0, by omega⟩ false x)) = f1 := by
  funext x
  revert x
  decide +kernel

theorem eq2 : (fun x : Fin 5 → Bool => f1 (insertBit ⟨0, by omega⟩ true x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem eq3 : (fun x : Fin 4 → Bool => f2 (insertBit ⟨4, by omega⟩ true x)) = fn := by
  funext x
  revert x
  decide +kernel

theorem lower2 : ∀ t : ℕ, HasCircuitSize 5 f2 t → 5 ≤ t := by
  have h := size_ge_add_one_of_restrict f2 ⟨4, by omega⟩ true
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    4 (by rw [eq3]; exact sub_lower)
  exact h

theorem lower1 : ∀ t : ℕ, HasCircuitSize 6 f1 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f1 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (19 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (19 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq2]; exact lower2)
  exact h

theorem lower : ∀ t : ℕ, HasCircuitSize 7 f0 t → 7 ≤ t := by
  have h := size_ge_add_one_of_restrict f0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 6 => (52 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (39 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq1]; exact lower1)
  exact h

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [6, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [11, 12]] 13

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 f0 7 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_98407__k7

theorem PEqualNP.Outside.V_meta_98407__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281920767581325464054253560822497280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281920767581325464054253560822497280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_98407__k7.upper, PEqualNP.Outside.V_meta_98407__k7.lower⟩
