"""Verify pinned local primary sources. This reads archival metadata,
recomputes the commit/tree/blob IDs, and checks the indicated TeX labels.
It does not validate a signing key or formalize the upstream proofs.
"""
from hashlib import sha1, sha256
import json

REVISION = "0364b3e06d1c3b91010358658966a9ae79491f15"
BOOKS = [
    ("v1", "Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026",
     "4451ae992822dce548aab3df5862002a4883bafec0f4478838a4e368aac8f36f",
     {1810:"int:zero-level",1853:"int:count",1898:"def:packet",1919:"def:decay",
      1928:"int:seams",2275:"def:room",2284:"int:padding",2335:r"q=R^{-1/2}P",
      2491:"int:cost",4802:"int:divisor",5630:"int:divisor-cut",5653:"int:allowance",5675:"int:padding",
      5698:"ix:slot",5744:"int:inertia",5774:"int:contact-guard",5783:"int:frame-axioms",
      5845:"int:lens",6424:"def:cut-forest",6433:"int:forest",6917:"int:scalar-frames",
      8090:"int:spectral",8245:"int:rrslot",8510:"int:explicit-contacts",
      8675:"int:rrpacket",8681:"int:rrallow",8686:"int:packet-small",8692:"int:padding",
      9207:"int:matching",9460:"sec:deletions-cycles"}),
    ("art", "Artin-holomorphy-and-positive-interpolation-December-25-2026",
     "f4d02dab3453c2117a96893d53a7611135639bfeb517d52cd08cc77df62c273f",
     {204:"def:matrix",1778:"def:decay",1813:"def:room",1816:"space",1827:"padding",
      1834:"jets",1845:"estimate",1874:"artinjets"}),
]

BOOKS[0][3].update({
    639:"def:initial-poles",648:"disjoint sets",670:"def:initial-seam",
    1069:"int:cell-masses",1075:"time cell",1079:"length divided",1080:"disjoint spaces",
    1088:"mod:poles",1091:"which can be negative",1094:"anchor",
    5626:"sum of the unary mass",5709:"iterated cone",
    8076:"mathcal E",8097:"Gamma_",8118:"every twist and finite slot",8242:"For a function",
    9188:"def:matching",9203:"Use the original adjusted widths",9259:"Partition the axes",
    9268:"Fix the unary parts",9274:"Always read active widths",9337:"Euler characteristic",
    9376:"by induction",9413:"all vertices are active",9461:"normalization",
    9465:"signed unary increments",9474:"Signed differences",
    9480:"The recurrence does not compute that constant",
    32614:"profile one at infinity",35906:"gives a frame",35915:"full abelian",
    35923:"gives section length one",35926:"sum_{q=0}"})
BOOKS[1][3].update({1876:"satisfy",1891:"maximum covers every order",1903:"end{proof}"})


BOOKS[0][3].update({
    764:"higher Galois level",765:"representations factoring",1083:"subdivides",1085:"local degrees",
    1912:"real polarization",1946:"Interchanging",1948:"Fourier",1950:"both masses",
    1951:"Averaging over the kernel",1952:"new irreducible",1953:"original",
    5745:"each subset",5751:"j<|U|",5753:"j>n-|U|",8006:"null diagrams",
    8008:"extends packets by zero",8894:"cor:cardinal",8897:"effective seam",
    8941:"complex conjugation",8943:"sqrt2",8948:"same packet",8962:"ex:rr-translate",
    8964:"multiplicity",8967:"factors"})
BOOKS[1][3].update({205:"uniform probability",209:r"\rho(g)^{-1}",1780:r"every $j\ge0$"})


def obj(kind, b):
    return sha1(kind.encode()+b" "+str(len(b)).encode()+b"\0"+b).hexdigest()


def require(ok,msg):
    if not ok:
        raise RuntimeError(msg)


def check_refs(cache, log):
    folder = cache/"gitpath"
    c = json.loads((folder/"commit.json").read_text())
    verification = c["verification"]
    head, msg = verification["payload"].split("\n\n", 1)
    signature = verification["signature"].replace("\n","\n ")
    data = (head+"\ngpgsig "+signature+"\n\n"+msg).encode()
    top = c["tree"]["sha"]
    require(c["sha"] == REVISION == obj("commit", data) and head.startswith("tree "+top+"\n"),
            "Unexpected source revision")
    rows = ["PASS openai/math Git commit "+REVISION,
            "Content identity verified. No independent signing-key verification."]
    for name, text, digest, locations in BOOKS:
        path = ["preprints",text,"build","main.tex"]
        link = "https://github.com/openai/math/blob/"+REVISION+"/"+"/".join(path)
        rows.append(link)
        key = top
        meta = cache/(REVISION+".json")
        for part in path:
            tree = json.loads(meta.read_text())["tree"]
            payload = b"".join(item["mode"].lstrip("0").encode()+b" "+item["path"].encode()+
                                 b"\0"+bytes.fromhex(item["sha"]) for item in tree)
            require(obj("tree",payload) == key, "Tree mismatch "+part)
            key = next(item for item in tree if item["path"] == part)["sha"]
            meta = folder/(key+".json")
        original = (cache/name).read_bytes()
        require(obj("blob",original)==key and sha256(original).hexdigest()==digest,
                "TeX mismatch "+name)
        rows.append("PASS blob "+key+" SHA-256 "+digest)
        lines = original.decode().splitlines()
        for number, label in sorted(locations.items()):
            require(label in lines[number-1],f"Stale reference {number} {label}")
            rows.append(f"PASS line {number} {label}")
    (log/"references.log").write_text("\n".join(rows)+"\n")
    print("PASS two pinned manuscripts and TeX anchors",flush=True)


def check_manuscript(path,log):
    data = path.read_bytes()
    expected = "ff8798dc5ba6a934883d3090c3d3051e640273e5af29a483edd6166584cfabd6"
    require(sha256(data).hexdigest()==expected, "The cycle manuscript revision differs")
    lines = data.decode().splitlines()
    require(lines[32].startswith("## 2") and "其质量仍计入调整宽度" in lines[40]
            and r"\tag{2}" in lines[78] and r"\tag{4}" in lines[106]
            and "包含通向被删顶点的质量" in lines[109], "Section 2-3 markers changed")
    require(lines[99].startswith("## 3") and r"\tag{5}" in lines[114]
            and lines[146].startswith("## 4"), "Section 3 markers changed")
    sections = [9,33,100,147,211,296,347,413]
    equations = [20,79,95,107,115,164,172,206,217,250,291,364,370]
    for j,l in enumerate(sections,1):
        require(lines[l-1].startswith("## "+str(j)+"　"),f"Wrong section {j}")
    for j,l in enumerate(equations,1):
        require(("\\tag{"+str(j)+"}") in lines[l-1],f"Wrong equation {j}")
    script = (path.parent/"check.py").read_bytes()
    stamp = "29efcae5e78055a0a47ade3fbc9d37d28723d77daac6633a83a41e526ae7444d"
    require(sha256(script).hexdigest()==stamp, "Companion check.py changed")
    (log/"manuscript.log").write_text(
        "PASS sac-cycles/README.md SHA-256 "+expected+"\n"
        "PASS sections 1-8 at "+str(sections)+"\n"
        "PASS equations 1-13 at "+str(equations)+"\n"
        "PASS sac-cycles/check.py SHA-256 "+stamp+"\n")
    print("PASS pinned local cycle manuscript and companion",flush=True)
