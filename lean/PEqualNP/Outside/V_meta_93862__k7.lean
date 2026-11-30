import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_93862__k7
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN
-- The gate-elimination block (stepGate to size_ge_add_one_of_restrict) is by flixen5, from step L-meta-70709 (pull request 74583 of this repository), reused under the repository licence, Apache 2.0.

def fn (x : Fin 4 → Bool) : Bool := (273 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [4,5,6,8,9,10,12,15]

def F : List (List ℕ) := enc2 4 3 (rowFun 4 fn) rows

set_option maxRecDepth 1000000 in
def c_Kw_0 : List Nat := [
0x83907000000000000000000370000000003606a0d000000000000198320620c0000000000bc1702d0580001582a0520a013826000094120230440841000000007c0f01d0000000001c03600000000000068000000320600000002e0580a814000000098000240000881001e0380000d01802c0500901001c0300500800c01001,
0x863000188308000c017c2f0000000000005d000000000000000000005c0b616800000000000000000b21602b800000000000000001582a8000a80000000000014c000520a2000280000000000004f09c0000000009a130000000961282484808e11822800088000218420821001f83e0000f400000000000000000000f01d83a,
0x80011822c450891100000000000000000000000000438000002180000010a2100000000020c0000010400040800000000400000fe1f8000000000003e800000000000000f81ec3d0000f21e0000770001d83a8740e6000390710e01bc000000001b8000000001b4360000001ac35000000000348680000003386600019400064,
0x80016800000000166000590001622c0578000002b8000ad0002b0558aa1522a00000014e2980000014a000000a41462885080014027c0000013c2740000000027000000000000000000000004d800000000000000000000009a1320004c00012e0000000012c2540000000025049800000248488000000004800011e0004708d,
0x800000000000e2000384000e000037c6f0dd1b80006d8da1b2000000d81ae358000d5000350000001a6348688d019e3386680019832c650c9000320638c600000062800000000000c418630800000000304000c0000000000bf0000005f0000002f400000178000000bb0000005d0000002e4000b816e0005b0b500000000000,
0x800202400000000000007f8000003f8000fd000000000fc000000000001f6000000001f4000000f91f03dc000001ec00000000000000000f51e800079800000000790f1000000000f01de000770ed1d8000000eb00000000000000000750e91d0000000000000000000000039c730001ca000000000000000000000039071800,
0x931000000000000004c09792e25a4b09592a2524a09392624a490919220004849011f23c4740000023846c8d1190000008c11722c4548a000226448888000000000000000044000000000000878000000000010e00000000000000434000000000000010c000000000002164288490800041c830000004148210320400000000,
0x8002b400000000000000000000000000000000000000000000000ac800000560ab956000000aa9542a6548a8800000000000002a00000014f29c534a6000000000000000000000014b294524a414728c0000014500000000144286508001412800009f800000000000000000009f13d2784ec9d1392704dc9b00026a4d099932,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

set_option maxRecDepth 1000000 in
def c_P_0 : List Nat := [
0x8005a659086cbe2b6001689632192f8ad80059c58885cbe2b6001659612152f8ad80059258082cbe2b60016315f23d77cad0004065788eddf2b40009d95d23977cad0000d657088ddf2b40025f15b2112e880a6415d2f484806224a5867cbf2155e88f83822eb20775ac2401a88dcb32052d481cb92092dc83cc120c002ef95a,
0xac92c01acae2c62bf77cad2dd2cc002d69f92d23c9c984b0d8008970050ce3a49a9412664fc9893e8ae21c9c92426e48abd11f0d2402361675965843595c2765756315fbbe5696e9660016b4fb9680107f4519fb1447e4509f7140804929ff2475e88fa032bc002d6c6c2ce4425f15b000b74b310f97c56c002d72ca43a5f15b,
0x93b2bab24b006b2b8b18afa032bcb74b3000b5a5ac0293307e4c4a892f2a0e3c7506c00419c7a13528717c4b1392484dc9157a23e1a48046c2ce7dcb41f92d24ecaeac62be1acae2ce2c577cad2dd2cc002d69fb2d40149884525e541c80ef0d8008338e926a508999408ae2209c92426e48abd11f0d2402361673ee5a09d95d,
0x9331fe4c47e93020e5b6d696b0000e8821c52e0020ff9493fa520fd9473f2518fb94527052d0195ebbe56ad696b000800b791ab5a5ac001cf2dc466d696b00041cb6918b5a5ac000392d80149a8472665489895125e541c80ef0d8008338e98ae228fe0083f65a8fc9693ee5a0349008d859cff92326e48900925272492bd11f,
0x80027272cb980106a3781b8c685e2021207407655d4a84371e3a94f0557303e43614a0725b1689634005beef95a58c57c001393925c87236d06e0d8008fc0080d46590326c4049a0ff2650d442c270f00ecaba96094e4077aa40b6e787f06c2940e4b61072db6b4b5ad72ca800b7ddf2b4b24b0000272410e397100840c9a901,
0xa9809ce487929e0aae607c90527a730039c72ea714ba1c92e472cb983b2ae1b0a51072da800b7ddf2b56b4b59cf2dcb44b1acb2c2b24b00002720d4bb17120a4ead696b0004e4e39752e04149cdad2d60001d1c52e80041b8d906a32e1607e84e1e41d95752c129c80ef53a149cb8f50d85281c96c59c5890016fbbe56964960,
0x995004020bc8aa0104999580919400c6892c19e4a4669271a6456bd9214c61da128c606c0041a97652a10dc78ea39801ce397538a5d01d9570d8528e49723965cce796e4005beef95a58c57c1c96c0004e4c997800c664389970e0654379930dc000cd4082ee010808341fa0ac818281fe099b30dd6c0349af0ca52c129c80ef,
0x800272651369972f600c6680a196531950aa0105e4018ac1a24b46792a7ea18469915af64853187684a3181b00106a5d94a84371e3a8e600738e5d4e297407655c3614a3925c8e59733265e0e796e4005beef95a58c57c1c96c0004e539a6532a5e80d0ca006ce85f8cd2500100000722834c8ac030da33c950d125a002bd273,
0x9cf2dc800b7ddf2b4b38b10392d8b18af800272994ca1962f800c678151965306694d6642d8040000062e0028a71a24b9fe8697e4178039141a6456bd9214c61da128c652a10dc78ea4d61fe168d906c0041a97653a149cb8f539801ce397538a5d01d9570d8528e49723965ccc997839e5b90016fbbe569671620725b16315f,
0x9570d8528e49723965ccc997839e5b90016fbbe569671620725b16315f0004e5379972fa00c6880c1965306694d19e539950aa010000028b40062b1fd0687ea188cc00600e4506991533645abd9214c61da128c652a10dc78ea4d61fe168d906c0041a97653a149cb8f539801ce397538a5d01d9570d8528e49723965ccc9978,
0x8352ec730039c72ea714ba03b2ae1b0a51c92e472cb99cf2dc800b7ddf2b40e4b62d32c8b2cb0ace2c4b18af8002723f4ca17e00633c0a8cb298334a6b3216c02000003176014539950ba344973ff0d8fc82f00722834c8ad7b24298c3b42518ca5421b8f1d49ac3fc2d1b20d8008352eca74293971ea730039c72ea714ba03b,
0x9cb2e664cbc1cf2dc800b7ddf2b4b18af8392d8b5cb28002723f4bf8031a20306594c19a5346794e6542a80400000a2d0018b17f41a1fb865330018039141a6454cd916af64853187684a3194a84371e3a93587f85a3654e85272e3d4c99784cc1f2140d46c20ad4c04e7243c8cb97d4dc20e180e36d20d9500587343ec1b001,
0x8fe7303e5cb8f57203bdc78ea0d85288396d0725b2d696b39e5b96b9655a258d671625925816315fbbe5690016f0004e4c000319a0286594c6542a8041790062f86892d19e4aa0186d3285f939086868391b683754816dcf0fe1a6456bd9214c61da128c606c0041a97652a10dc78ea39801ce397538a5d01d9570d8528e4972,
0xac62be0003612f3040149b95426a54c99952262544979502726009d95d0007f8fe1fa3f07d8369812f6658be1952f49c84326c1029903d4341c90b87042619cdb41c367066d7c130fe0083f4bf90306440410b651b0d74628360020d4bb10527a730039c72ea714ba1cb2e6724b92a40b6a782aa9d0a4a58252950860ecabb9e,
0x80318201456809298d000e32c01b020bb99b22d5ec8900032401932278196618010691ee19c743980a6e3c2006b2b8b44b1ac62be0003613530a008338f30d23b1cb84f7201183595c59c589649600001b0999840041a4788671d0e482638f07c1acae2cb2c2b18af8000d84c4c18020d23b0338e8720111c783d0d657164960,
0xb991eee447606800419c7438f08266c8b0d322b5ec890071524d80293530a4bcc11333084c4c1add2ccb44b1ac92c01acae2c62be4ecae93930000036194324988c4800006304048ba6800799a81800a30e0417733645abd9120000193627819e62000003182024a6b4003a01461c082ee66c8b57b224000ca0064f0334c3800,
0x8036562ac6594c19a534000d2328649318d001262c010671e61a4763970a0e4024a6b16e9905780825e6600319725ccc80b32d02066c8b57b2444d80293530a4bcc11333084c4c186b2b8b38b12c92c04ecae93930000036194324344c512f330018048aa32e4b99580c1a000c6798819a61c659864f2171368544ca125d28ff,
0x9800001b0ca19219e640008371be0ec68035188d981ab5f050d74110392d80014aa9653c40cc780106a35c1b8cc076325b28316bc09dae0210725b00029552ca748098e0020ec6a8371980d462361056d7812b5d03e0e4b600052aa594c0fd31a0041b8d30763401a8c46c00b1af8266ba0801c96c000a554b2981fe630058ce,
0xc5b1e116475c561d2198010691fee4024b9209ae602a3a40b899056a661649b05ca781840100000314cff0353f30be66003197256d000f32e024cb00780722866c8b009316344c526231234c8ad7b2444d80293530a4bcc11333084c4c1dad2d673cb71072da800b7ad12c6b38b12cb2c2b24b02c62be1acae2dd2cc4ecae939,
0x8084c832cc980319a61c659864f21713284974a3fdc88ec00e45069915af64896e96659258000137328648680ce0d2648039cd27a72c9e1c927671c9d1c52e873cb75ad2d60001d1053224f4e6007076324e593c3924ece393a38a4e5ae0242080108198f2026387e98d1fe6314f89a5382614c89552e2454a08c8c23da2f0f4,
0x98325e609671620d65709c980276574001943241b0ca80632e19ccc85f7f42d5f90a8008000018a56660519580a00e450cd91601262c69915af6489311894d4141cb0f30cc0083499219e6406898a26c0149a98525e6089998426260c9d95d272601671620d6570001943241b0669940000145680314acb006b2b01200131806,
0xb971ea66c8b57b2444d80293508e4bc25b921e44cc1fb8f1d44c422b901de1b0ca93b2bab24b02c62beb2cb0939300b38b10003286480299600c65c339990befe85abf21500100000314accc09b2b012328018cd3289a828009316e587999b22c34c8a8072281980157b2441a4c913600a33cc80d1314988c493530a4ccc2131,
0x8f27203bdc78ea2726009d95d5965856496058c57c000090da660031970d8664313fe176fd056002000014cb19b22c01c8a26e0ac990240092ad5ec9113600a4bc2593508e4c42293307ee687db921e4e4077b8f1d41b0caac62beb24b02cb2c2b4cb213b2ba4e4c0000328648cb8063321a0cb85e7f62d1f98a74c610935851,
0xa9c1311787a2a113718c7d0660041a478b9209a99859b2f022e682b93600a4d4c292f3044ccc21313061b4cc26e17acdc0c80824c328018cf252334938d125834c8ad7b22666c31bf40c0414c89072da0e4b62002de4ecae939300b4cb206b2b8b2cb0ace2c4b18af8003260e8e699900a4bc2593508e4c42293307e4dcab392,
0x99c00e7243e9cb0ea71c39c2c1b5090638360020d46236505ed740fa9411915874a9c1311787a1c52e873cb70392d8800b7ace2c4b18af8000ce0e8e60fd33601ce59383924dce393638a5d0e796eb5a5ac0003a39840ccd004202638818221fe0807e81f52e32dae0c40680041b8e284e1ea180844ca2c19600d5282322b0e9,
0x9072da800b793b2ba4e4c02cb2c21acae2c62be000c983a33a0041a8d706e34db28316c00b54e0988bc3d14c8958b63c0330020d23c5c904d26c0149a98525e6089998426260c369984cc2cd978110104986500319e4a4669271a24b069915af644ccd8637e81801c96c4005bc9d95d272601659610d65716716200064c1d101,
0x8637e81808396d4005bd6b9655965856315f0d65709c9802765740019333c0041b8d306a311b002c6ba0807f0042026707e99b206668e699920a6454a08c8ac3a54c8958b63c0330020d23c5c904d26c0149a98525e6089998426260c369984cc2cd978110104986500319e4a4669271a24b069915af644ccd8637e81801c96c,
0x9a20c2650cf8007ea6842e99433e001f99a032e64ccf00032867c0210305c404108ff0703f41bb601aad7464b6c1ca414aa83a33aa944fa9912aa50464671f916c784561d2198010691e2e782d39209a4d80293530a4ccc21313064bcc106d3309c8602661660209333b034cbc088ca006344960cf252334938d322b5ec8999b,
0x8fd35800c6680a196531950aa326678699a71a26a4679a8000988049ab00632cac0cd2b233cd40d135234cd399433f5ecd28002083f4e29cc3544b4ca19faf6694000d13524a8ca19faf6694000cf350456bd9a500034cd3914af66940000734c44ccd9a40015ecd28667ec6880019b3481acca19f000ff8d186432867c003f6,
0x8923ee238338e93f62263389e8c026a2f0998b62522c8908ae231528e653c3854e0db5323594b8d152a325b60396ce0d1b28316c00b5af0276b80849c980276575671620d65716896358c57d0016f0000ec809ad356020000031580145e2630ec9903d26f108730d54311050983bc250e4710a780734cfd4d0bfe3460001d904,
0x88b2665489a953262544979503fc605c78ea0d8008fd89c0ce3d0348ed3fa228fc8883ee21e3389e8be2622c0918ac235528e653a3714b0d0528321b603a6c80c9af8286ba0889c9802765756315f0d6571671625925810016f0000ec819ae0a24d802a6a12e4cca91352a64c4a892f2a07f8c0b971ea1b0011fd13a1a47c1f9,
0x8386c00b1af8266ba080679a81a26a4699a7326679649605ae5956315f2726009d95d0d65710016f0000ec7f9b100632cc98cd25033cd40d135234cd380734d5ecd299433e00131a640106c02113600a988459332a44d4a99312a24bca81fe302e3c751f710e7e4441fd1144e4c013b2bab18af8008ae7e8369af0844d802a62,
0x8ca0063349400734cfccd00d334e344d48cf350650cfd7b34a000042633660107e9ac2026b4819ae1fe6c48396d0000ec821b203633001b3a18032ca600836099424a730b498820b911d6e7c7e38e1d04d8028660044d4c29333084c4c192f3041b4d79fb1261a476c6613f16c4a45812315846aa41caa646b2961a0a506436d,
0xac92c001cd319333c34cd38d135233cd419433f5ecd2800076199321b530c9e42e265092e947fb911d81a00106d35e19c7438f0827eca20ca0063349445611aa506435d04698cd98092aa410d900734c64ccf2dd2ccb24b006b2b8b18afddf2b4800b78d334e344d48cf350650cfd7b34a0001d937368000028a800629995809,
0xaa41cb1644836d076a5c68a732f2d7815003158990dac5611aa506435d04698cd98092aa410d906b2b8b5cb2a002de650cfd7b34afd4d0800076198db1813f6288360028da290348ed55639e2c0916e40f14b0d04f0619af82919400c669283fe22cfb8873f2220fe88a8ac2354a0c86ba08d319b3012554821b20d65710016f,
0x92f07a4d42013107c1b4750392d80ecdb90537241cb6a002deb18af86b2b8b24b013b2ba4e4c00d334e344d48cf35064ccf2d12c6b38b100071ed7cdd1910766dc001053725d01d9b7000714dc00526613c9a8402620f89783d72c3cdc70e80cc6d89b9b42726009d95d59c5896315f0000ecdb8020d23f4369af8cc27cfd88f,
0x9b7b5a5ac829b920e5b50016f5a258d6496059c5896315f0d6570679a81a26a4699a73266789c9802765740038f376311ae81f0680047e00406e3307f8262026394e0988bc3d08198f53e26a308f6730151360ba66a05d4b8918b23ad4a08c8ac3a4330020d23b1c80494c82bd9680e19800c6594c0106cd3104126c01499984,
0x9bc00e7343d9c90fa72c3ac2719b0b06d42418e0d80083518871c99365060d74100fe0083f412b5f37440cc790131ca7c4d297122a704c2941191847b4591d71787a4561d2198010691d8e602a3900929b05d26415ecd40bb2d01c330018cb298020d9a620824d8029333081b4751350804c41f12f07a714dc1cf2dc0e4b603b,
0x9be000e78e08f2596584361be000e48e00ef592580361be000e40df80319a4a0659860126ad3c85c4ca1253184274a3fdc88ec26c0143400226a6149898325e608679a81a26a4699a7af6694ca19f00e698c999e71e6ed6e9665925809c9802666f09d95d0d6570339bd0001b0df0e858c57dc79bb00019cde83f71e6ec00133,
0x979af6694049c232867c019c94e4720001ca158fd4d0a6438e000019c90b2e78e093638c001391c8090e40df93638c001321c700a4ecae9313864ccde12f38a4e4c01353880009b1c6096e48e000025e71423b9037e0009a9c408ae40df80026270ccc06c37c000049c21fcb5cb286c]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem sub_lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => (273 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t →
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

def f0 (x : Fin 7 → Bool) : Bool := (1334440654591915838141531159569432849 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 6 → Bool) : Bool := (1229782955427434773 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 5 → Bool) : Bool := (1431787351 : ℕ).testBit (tableIndex x)

theorem eq1 : (fun x : Fin 6 → Bool => f0 (insertBit ⟨0, by omega⟩ false x)) = f1 := by
  funext x
  revert x
  decide +kernel

theorem eq2 : (fun x : Fin 5 → Bool => f1 (insertBit ⟨0, by omega⟩ false x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem eq3 : (fun x : Fin 4 → Bool => f2 (insertBit ⟨0, by omega⟩ true x)) = fn := by
  funext x
  revert x
  decide +kernel

theorem lower2 : ∀ t : ℕ, HasCircuitSize 5 f2 t → 5 ≤ t := by
  have h := size_ge_add_one_of_restrict f2 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    4 (by rw [eq3]; exact sub_lower)
  exact h

theorem lower1 : ∀ t : ℕ, HasCircuitSize 6 f1 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f1 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq2]; exact lower2)
  exact h

theorem lower : ∀ t : ℕ, HasCircuitSize 7 f0 t → 7 ≤ t := by
  have h := size_ge_add_one_of_restrict f0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (0 : ℕ).testBit k.val), (fun k : Fin 6 => (1 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq1]; exact lower1)
  exact h

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [5, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [0, 1], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 4], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [7, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [12]] 13

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 f0 7 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_93862__k7

theorem PEqualNP.Outside.V_meta_93862__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1334440654591915838141531159569432849 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1334440654591915838141531159569432849 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_93862__k7.upper, PEqualNP.Outside.V_meta_93862__k7.lower⟩
