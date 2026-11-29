import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_61131
def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem projectBuilds {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots values : List Nat} (builds : WordBuilds mask roots values) :
    WordBuilds cut (roots.map (· &&& cut)) (values.map (· &&& cut)) := by
  induction values generalizing roots with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨projectGate submask builds.1, ih builds.2⟩

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem buildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

def proj (c : Nat) (b : List Nat) := b.map (· &&& c)

theorem projAv {m c : Nat} {b : List Nat} {a : Nat} (sub : m &&& c=c)
    (av : AvailableWord m b a) : AvailableWord c (proj c b) (a &&& c) := by
  rcases av with rfl|rfl|mem
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inl sub)
  · exact Or.inr (Or.inr (List.mem_map_of_mem mem))

theorem skip (m c i j : Nat) (b : List Nat) (w : Nat)
    (sub : m &&& c=c) (on : m.testBit i=m.testBit j)
    (src : ∀ a ∈ b, a.testBit i≠a.testBit j → a &&& c=0)
    (gate : GateWord m b w) (diff : w.testBit i≠w.testBit j) :
    AvailableWord c (proj c b) (w &&& c) := by
  have zero {a} (h : AvailableWord m b a) (d : a.testBit i≠a.testBit j) : a &&& c=0 := by
    rcases h with rfl|rfl|mem
    · simp at d
    · exact (d on).elim
    · exact src a mem d
  rcases gate with ⟨a,ha,rfl⟩ | ⟨a,b',ha,hb,e⟩
  · have d : a.testBit i ≠ a.testBit j := by
      intro h; apply diff; simp only [Nat.testBit_xor,on,h]
    right; left
    apply Nat.eq_of_testBit_eq; intro t
    have x := congrArg (fun k : Nat => k.testBit t) (zero ha d)
    have y := congrArg (fun k : Nat => k.testBit t) sub
    simp only [Nat.testBit_and,Nat.testBit_zero] at x y
    simp only [Nat.testBit_and,Nat.testBit_xor]
    cases h : c.testBit t <;> simp_all
  · have d : a.testBit i≠a.testBit j ∨ b'.testBit i≠b'.testBit j := by
      by_contra! h; apply diff
      rcases e with rfl|rfl <;> simp only [Nat.testBit_and,Nat.testBit_or,h.1,h.2]
    have aa := projAv sub ha
    have bb := projAv sub hb
    rcases e with rfl|rfl
    · left
      rcases d with da|db
      · calc
          (a &&& b') &&& c = (a &&& c) &&& b' := by ac_rfl
          _ = 0 := by simp [zero ha da]
      · calc
          (a &&& b') &&& c = (b' &&& c) &&& a := by ac_rfl
          _ = 0 := by simp [zero hb db]
    · rw [Nat.and_or_distrib_right]; rcases d with da|db
      · simpa [zero ha da] using bb
      · simpa [zero hb db] using aa

theorem saveGate {m c i j g : Nat} (sub : m &&& c=c) (on : m.testBit i=m.testBit j)
    (diff : g.testBit i≠g.testBit j) (nz : g &&& c≠0)
    (vs roots : List Nat) (src : ∀ a ∈ roots, a.testBit i≠a.testBit j → a &&& c=0)
    (build : WordBuilds m roots vs) (av : AvailableWord m (vs++roots) g) :
    ∃ ys, ys.length<vs.length ∧ WordBuilds c (proj c roots) ys ∧
      AvailableWord c (ys++proj c roots) (g &&& c) := by
  induction vs generalizing roots with
  | nil =>
    rcases av with rfl|rfl|mem
    · simp at diff
    · exact (diff on).elim
    · exact (nz (src g (by simpa using mem) diff)).elim
  | cons w vs ih =>
    have av' : AvailableWord m (vs++w::roots) g := availableWeaken (by
      intro x hx; right; right; simpa [List.mem_append,or_left_comm,or_assoc] using hx) av
    by_cases same : w.testBit i=w.testBit j
    · have sc : ∀ a ∈ w::roots, a.testBit i≠a.testBit j → a &&& c=0 := by
        intro a ha hd; rcases List.mem_cons.mp ha with rfl|mem
        · exact (hd same).elim
        · exact src a mem hd
      obtain ⟨ys,lt,run,hit⟩ := ih _ sc build.2 av'
      refine ⟨(w &&& c)::ys,by simpa using lt,⟨projectGate sub build.1,run⟩,?_⟩
      exact availableWeaken (by intro x hx; right; right; simpa [proj,List.mem_append,or_left_comm,or_assoc] using hx) hit
    · have flat := skip m c i j roots w sub on src build.1 same
      have supply : ∀ x∈proj c (w::roots), AvailableWord c (proj c roots) x := by
        intro x hx; rcases List.mem_cons.mp hx with rfl|mem
        · exact flat
        · exact Or.inr (Or.inr mem)
      refine ⟨proj c vs,by simp [proj],buildsWeaken supply (projectBuilds sub build.2),?_⟩
      have h := projAv sub av'
      apply availableWeaken (small := proj c (vs++w::roots)) _ h
      intro x hx
      simp only [proj,List.map_append,List.map_cons,List.mem_append,List.mem_cons] at hx
      rcases hx with hv | rfl | hr
      · exact Or.inr (Or.inr (List.mem_append_left _ hv))
      · exact availableWeaken (fun _ hv => Or.inr (Or.inr (List.mem_append_right _ hv))) flat
      · exact Or.inr (Or.inr (List.mem_append_right _ hr))

def choices (m : Nat) (b : List Nat) : List Nat :=
  let a := 0::m::b
  ((a.map (fun x => m ^^^ x)) ++ a.flatMap (fun x => a.flatMap (fun y => [x &&& y,x ||| y]))).eraseDups
theorem included {m w} {b : List Nat} (g : GateWord m b w) : w∈choices m b := by
  have mem {x} (h : AvailableWord m b x) : x∈0::m::b := by simpa [AvailableWord] using h
  simp only [choices,List.mem_eraseDups,List.mem_append,List.mem_map,List.mem_flatMap]
  rcases g with ⟨a,ha,rfl⟩ | ⟨a,d,ha,hd,e⟩
  · exact Or.inl ⟨a,mem ha,rfl⟩
  · right; exact ⟨a,mem ha,d,mem hd,by simpa using e⟩

def dead (m g : Nat) : Nat → List Nat → Bool
  | 0,b => !((0::m::b).contains g)
  | n+1,b => !((0::m::b).contains g) && (choices m b).all fun w => dead m g n (w::b)
theorem deadSound {m g n} {b vs : List Nat} (h : dead m g n b=true) (run : WordBuilds m b vs)
    (hit : AvailableWord m (vs++b) g) : n < vs.length := by
  induction n generalizing b vs with
  | zero => cases vs with
    | nil => simp [dead,AvailableWord] at h hit; tauto
    | cons w ws => simp
  | succ n ih =>
    obtain ⟨h0,step⟩ := Bool.and_eq_true_iff.mp h
    cases vs with
    | nil => simp [AvailableWord] at h0 hit; tauto
    | cons w ws =>
      have next := List.all_eq_true.mp step w (included run.1)
      have hh : AvailableWord m (ws++w::b) g := availableWeaken (by
        intro x hx; right; right; simpa [List.mem_append,or_left_comm,or_assoc] using hx) hit
      have := ih next run.2 hh
      simpa using this
def bank : List (BitVec 15) := [31, 482, 3652, 13448, 26896]
def goal : BitVec 15 := 7039
def xs : Fin 15 → Fin 5 := ![0,0,0,0,0,1,1,1,1,2,2,2,3,3,4]
def zs : Fin 15 → Fin 5 := ![0,1,2,3,4,1,2,3,4,2,3,4,3,4,4]
theorem inputOK : ∀ t : Fin 15, bank.map (fun v => v.getLsbD t.val) = List.ofFn (fun k : Fin 5 => decide (k=xs t ∨ k=zs t)) := by decide +kernel
theorem outOK : ∀ t : Fin 15, goal.getLsbD t.val = (283359 : Nat).testBit (5 * min (xs t).val (zs t).val + max (xs t).val (zs t).val) := by decide +kernel
def lastCheck (m g : Nat) (b : List Nat) : Bool :=
  let a := 0::m::b
  !(a.contains g) && a.all (fun x => (m ^^^ x != g) && a.all (fun y => (x &&& y != g) && (x ||| y != g)))
theorem lastSound {m g} {b : List Nat} (h : lastCheck m g b=true) : dead m g 1 b=true := by
  unfold lastCheck at h
  obtain ⟨hb,all⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hb,List.all_eq_true.mpr ?_⟩
  intro w hw
  have wg : w≠g := by
    simp only [choices,List.mem_eraseDups,List.mem_append,List.mem_map,List.mem_flatMap] at hw
    rcases hw with ⟨x,hx,rfl⟩|⟨x,hx,y,hy,hr⟩
    · exact bne_iff_ne.mp ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp all x hx)).1)
    · have hxy := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp all x hx)).2) y hy)
      rcases List.mem_cons.mp hr with rfl|hr
      · exact bne_iff_ne.mp hxy.1
      · have e := List.mem_singleton.mp hr
        exact e ▸ bne_iff_ne.mp hxy.2
  simpa [dead,List.mem_cons,Ne.symm wg] using hb
def fast (m g : Nat) : Nat → List Nat → Bool
  | 0,b => lastCheck m g b
  | n+1,b => !((0::m::b).contains g) && (choices m b).all (fun w => fast m g n (w::b))
theorem fastSound {m g n} {b : List Nat} (h : fast m g n b=true) : dead m g (n+1) b=true := by
  induction n generalizing b with
  | zero => exact lastSound h
  | succ n ih => exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp h).1,List.all_eq_true.mpr (fun w hw => ih (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 w hw))⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem T0 : fast 32256 6656 2 (0::[0, 0, 3584, 13312, 26624])=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem T1 : fast 32256 6656 2 (1024::[0, 0, 3584, 13312, 26624])=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem T2 : fast 32256 6656 2 (2048::[0, 0, 3584, 13312, 26624])=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem T3 : fast 32256 6656 2 (3584::[0, 0, 3584, 13312, 26624])=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem T4 : fast 32256 6656 2 (5632::[0, 0, 3584, 13312, 26624])=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem T5 : fast 32256 6656 2 (8192::[0, 0, 3584, 13312, 26624])=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem T6 : fast 32256 6656 2 (13312::[0, 0, 3584, 13312, 26624])=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem T7 : fast 32256 6656 2 (15872::[0, 0, 3584, 13312, 26624])=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem T8 : fast 32256 6656 2 (18944::[0, 0, 3584, 13312, 26624])=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem T9 : fast 32256 6656 2 (26624::[0, 0, 3584, 13312, 26624])=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem T10 : fast 32256 6656 2 (28160::[0, 0, 3584, 13312, 26624])=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem T11 : fast 32256 6656 2 (28672::[0, 0, 3584, 13312, 26624])=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem T12 : fast 32256 6656 2 (31744::[0, 0, 3584, 13312, 26624])=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem T13 : fast 32256 6656 2 (32256::[0, 0, 3584, 13312, 26624])=true := by decide +kernel
theorem tiny : dead 32256 6656 4 (proj 32256 (proj 32736 (bank.map BitVec.toNat)))=true := by
  apply fastSound (n := 3)
  change fast 32256 6656 3 [0, 0, 3584, 13312, 26624]=true
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide,List.all_eq_true.mpr ?_⟩
  intro w hw
  have setEq : ∀ v ∈ choices 32256 [0, 0, 3584, 13312, 26624], v ∈ [0, 1024, 2048, 3584, 5632, 8192, 13312, 15872, 18944, 26624, 28160, 28672, 31744, 32256] := by
    intro v hv
    have eq : (choices 32256 [0, 0, 3584, 13312, 26624]).all (fun x => ([0, 1024, 2048, 3584, 5632, 8192, 13312, 15872, 18944, 26624, 28160, 28672, 31744, 32256] : List Nat).contains x)=true := by decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp eq v hv)
  have h := setEq w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact T0
  · exact T1
  · exact T2
  · exact T3
  · exact T4
  · exact T5
  · exact T6
  · exact T7
  · exact T8
  · exact T9
  · exact T10
  · exact T11
  · exact T12
  · exact T13

end PEqualNP.Outside.L_meta_61131
open PEqualNP.Outside.L_meta_61131 in
theorem PEqualNP.Outside.L_meta_61131 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 6 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (283359 : ℕ).testBit (5 * min i.val j.val + max i.val j.val))) := by
  rintro ⟨C,fan,size,agree⟩
  have eqn : (C.gates.foldl hcsStep bank).getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro t ht
    have a := agree (xs ⟨t,ht⟩) (zs ⟨t,ht⟩)
    rw [← inputOK ⟨t,ht⟩,← outOK ⟨t,ht⟩] at a
    rw [hcsGetDBit,hcsFoldBits bank ⟨t,ht⟩ C.gates fan]
    exact a
  obtain ⟨vs,len,run,supply⟩ := hcsBuilds bank C.gates fan
  have mem : goal ∈ C.gates.foldl hcsStep bank := by
    by_contra h
    have hi : ¬C.output < (C.gates.foldl hcsStep bank).length := fun v =>
      h (eqn ▸ (by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem v]; exact List.getElem_mem v))
    have z : (C.gates.foldl hcsStep bank).getD C.output 0=0 := by simp [List.getD_eq_getElem?_getD,Nat.le_of_not_gt hi]
    exact (by decide : goal≠0) (eqn.symm.trans z)
  have hit : AvailableWord 32767 (vs++bank.map BitVec.toNat) 7039 := Or.inr (Or.inr (supply goal mem))
  obtain ⟨ws,lt,wr,wh⟩ := saveGate (m:=32767) (c:=32736) (i:=14) (j:=4) (g:=7039) (by decide) (by decide) (by decide) (by decide)
    vs (bank.map BitVec.toNat) (by decide +kernel) run hit
  obtain ⟨ys,lt',yr,yh⟩ := saveGate (m:=32736) (c:=32256) (i:=14) (j:=8) (g:=7008) (by decide) (by decide) (by decide) (by decide)
    ws _ (by decide +kernel) wr wh
  have endBound := deadSound tiny yr yh
  change C.gates.length≤6 at size
  omega
