import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124082__k11

abbrev Word := Nat

variable {mask target rows : Nat}

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Word) (w : Word) : Bool :=
  w == 0 || w == mask || bank.contains w

def AvailableWord (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

theorem restrictWord (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Word} {out : Word} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Word} (ha : AvailableWord mask roots word) :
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

theorem availableWeaken {mask : Nat} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Word} {out : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

def AgreesAt (i j : Nat) (word : Word) : Prop :=
  word.testBit i = word.testBit j

theorem buildsWeaken {mask : Nat} {small big values : List Word}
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

def properWord (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Word) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

def LiveWord (mask : Nat) (target : Word) : Nat → Nat → Finset (Word) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Word)) (a : Word), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Word)) (a b : Word) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Word} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Word} {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Word} {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Word} {motive : ∀ (k t : Nat) (S : Finset (Word)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Word)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Word)} {z : Word} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha



def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Word} {word : Word}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Word}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Word}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Word}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem eraseWordSet {ws : List Word} (nd : ws.Nodup) (w : Word) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem liveAgrees {i j k t : Nat} {S : Finset Word}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem toNatMasked (v : BitVec rows) : Masked (fullMask rows) v.toNat := by
  unfold Masked fullMask
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Word} {w : Word}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Word) : Nat → Finset (Word) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Word} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

theorem supplyMore {m g : Word} {n l s} (le : n ≤ l) (h : buildable m g n s) : buildable m g l s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

abbrev maskedFlat (m a : Word) : Prop := a &&& m = 0 ∨ a &&& m = m


def flatSet (m : Word) (s : Finset (Word)) := s.filter (maskedFlat m)
def visibleWords (m : Word) (s : Finset (Word)) := s.image fun w => w &&& m

theorem flIns {m a : Word} {s : Finset (Word)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Word) (s : Finset (Word)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Word) (s : Finset (Word)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Word) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

theorem flBoth {m a b : Word} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Word} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Word) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Word) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Word) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Word) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Word) (s : Finset (Word)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Word} {k t s} (run : LiveWord mask goal k t s) (m : Word) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,supplyPool ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

theorem availableB_spec {mask : Nat} {bank : List Word} {v : Word} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem flatCountCard (mask : Nat) {words : List Word} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]

theorem buildableWords {mask goal n : Nat} {pool : Finset Word} {bank : List Word}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Word} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem liveDirected {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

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

def offset : Nat := 126
def low : Nat := 0x3fffffffffffffffffffffffffffffff

def dir (up : Bool) (x : Nat) : Nat :=
  let hi := x >>> offset
  if up then x &&& (low ^^^ hi) else hi &&& (low ^^^ x)

def diff (x : Nat) : Nat := x ^^^ (x >>> offset)

def needs (m g : Nat) : Nat :=
  low &&& m &&& (m >>> offset) &&& dir true g

def incl (x y : Nat) : Bool := Nat.beq (Nat.land x y) x

theorem incl_of {x y : Nat} (h : ∀ i, x.testBit i = true → y.testBit i = true) :
    incl x y = true := by
  apply Nat.beq_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  change (x &&& y).testBit i = x.testBit i
  rw [Nat.testBit_and]
  cases he : x.testBit i <;> simp [h, he]

theorem low_bit (i : Nat) : low.testBit i = decide (i < offset) := by
  rw [show low = 2 ^ offset - 1 from by decide, Nat.testBit_two_pow_sub_one]

theorem dir_bit {i : Nat} (h : i < offset) (d : Bool) (w : Nat) :
    (dir d w).testBit i = true ↔ w.testBit i = d ∧ w.testBit (offset+i) = !d := by
  cases d <;> simp only [dir, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and,
    Nat.testBit_xor, Nat.testBit_shiftRight, low_bit, h, decide_true]
  all_goals cases w.testBit i <;> cases w.testBit (offset+i) <;> decide

theorem need_bits {m g i : Nat} (h : (needs m g).testBit i = true) :
    i < offset ∧ m.testBit i = true ∧ m.testBit (offset+i) = true ∧
      g.testBit i = true ∧ g.testBit (offset+i) = false := by
  simp only [needs, Nat.testBit_and, Nat.testBit_shiftRight, low_bit, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,(dir_bit h.1.1.1 ..).mp h.2⟩

def unionBits (f : Nat → Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun x _ r => Nat.lor (f x) r) ws

theorem unionBit {f : Nat → Nat} {ws : List Nat} {w i : Nat} (hm : w ∈ ws)
    (hb : (f w).testBit i = true) : (unionBits f ws).testBit i = true := by
  induction ws with
  | nil => simp at hm
  | cons a tl ih =>
    change (f a ||| unionBits f tl).testBit i = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hm with rfl | hh
    · exact Or.inl hb
    · exact Or.inr (ih hh)

theorem undirected {m g k t : Nat} {ws : List Nat} (h : LiveWord m g k t ws.toFinset) :
    incl (needs m g) (unionBits diff ws) = true := by
  apply incl_of
  intro i hi
  obtain ⟨_,hm,hm',hg,hg'⟩ := need_bits hi
  have ex : ∃ w ∈ ws.toFinset, ¬ AgreesAt i (offset+i) w := by
    by_contra! hno
    have := liveAgrees h (hm.trans hm'.symm) hno
    exact Bool.noConfusion (hg.symm.trans (this.trans hg'))
  obtain ⟨w, hw, hd⟩ := ex
  apply unionBit (List.mem_toFinset.mp hw)
  simp only [diff, Nat.testBit_xor, Nat.testBit_shiftRight]
  unfold AgreesAt at hd
  cases h1 : w.testBit i <;> cases h2 : w.testBit (offset+i) <;> simp_all

theorem directed {m g k : Nat} {ws : List Nat} (h : LiveWord m g k 0 ws.toFinset) :
    incl (needs m g) (unionBits (dir true) ws) = true := by
  apply incl_of
  intro i hi
  obtain ⟨hi,_,_,hp,hn⟩ := need_bits hi
  obtain ⟨w,hw,hp,hn⟩ := liveDirected h hp hn
  exact unionBit (List.mem_toFinset.mp hw) ((dir_bit hi true w).mpr ⟨hp,hn⟩)

def Signs (m g : Nat) (s : Finset Nat) (sign : Nat → Bool) : Prop :=
  ∀ i j, m.testBit i = true → m.testBit j = true → g.testBit i = true → g.testBit j = false →
    ∃ w ∈ s, w.testBit i = sign w ∧ w.testBit j = !(sign w)

theorem binSigns (a b i j : Nat) (op d : Bool)
    (h1 : (binWord op a b).testBit i = d) (h2 : (binWord op a b).testBit j = !d) :
    (a.testBit i = d ∧ a.testBit j = !d) ∨ (b.testBit i = d ∧ b.testBit j = !d) := by
  revert h1 h2
  cases op <;> simp only [binWord, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or]
  all_goals cases a.testBit i <;> cases a.testBit j <;> cases b.testBit i <;> cases b.testBit j <;> cases d <;> decide

theorem noReuseSigns {m g k t : Nat} {s : Finset Nat} (h : LiveWord m g k t s)
    (tight : s.card+t = k+1) : ∃ sign, Signs m g s sign := by
  induction h using LiveWord.ind with
  | stop => exact ⟨fun _ => true, fun _ _ _ _ hp hn => ⟨g,by simp,hp,hn⟩⟩
  | @unary k t U a _ fresh tail ih =>
    let z := m ^^^ a
    have nz : z ∉ U := fun ht => fresh (Finset.mem_insert_of_mem ht)
    have cap := (liveWordSize tail).2
    change (insert z U).card + t ≤ k+1 at cap
    rw [Finset.card_insert_of_notMem nz] at cap
    have na : a ∉ U := by intro ha; rw [Finset.insert_eq_of_mem ha] at tight; omega
    rw [Finset.card_insert_of_notMem na] at tight
    obtain ⟨s,hs⟩ := ih (by rw [Finset.card_insert_of_notMem nz]; omega)
    refine ⟨fun w => if w = a then !(s z) else s w, ?_⟩
    intro i j mi mj gi gj
    obtain ⟨w, hw, wi, wj⟩ := hs i j mi mj gi gj
    rcases Finset.mem_insert.mp hw with rfl | hu
    · refine ⟨a,Finset.mem_insert_self ..,?_,?_⟩
      · simpa [z,Nat.testBit_xor,mi] using congrArg Bool.not wi
      · simpa [z,Nat.testBit_xor,mj] using congrArg Bool.not wj
    · have ne : w ≠ a := fun e => na (e ▸ hu)
      exact ⟨w,Finset.mem_insert_of_mem hu,by simpa [ne] using wi,by simpa [ne] using wj⟩
  | @binary k t U a b op _ _ ab fresh tail ih =>
    let z := binWord op a b
    have nz : z ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have cap := (liveWordSize tail).2
    change (insert z U).card + t ≤ k+1 at cap
    rw [Finset.card_insert_of_notMem nz] at cap
    have hca := Finset.card_insert_le a (insert b U)
    have hcb := Finset.card_insert_le b U
    have na : a ∉ insert b U := by
      intro ha; rw [Finset.insert_eq_of_mem ha] at tight; omega
    rw [Finset.card_insert_of_notMem na] at tight
    have nb : b ∉ U := by intro hb; rw [Finset.insert_eq_of_mem hb] at tight; omega
    rw [Finset.card_insert_of_notMem nb] at tight
    obtain ⟨s,hs⟩ := ih (by rw [Finset.card_insert_of_notMem nz]; omega)
    refine ⟨fun w => if w = a ∨ w = b then s z else s w, ?_⟩
    intro i j mi mj gi gj
    obtain ⟨w,hw,wi,wj⟩ := hs i j mi mj gi gj
    rcases Finset.mem_insert.mp hw with rfl | hu
    · have step := binSigns a b i j op (s z) wi wj
      rcases step with hh | hh
      · exact ⟨a, by simp, by simpa using hh.1, by simpa using hh.2⟩
      · exact ⟨b, by simp, by simpa using hh.1, by simpa using hh.2⟩
    · have ne : ¬ (w = a ∨ w = b) := by
        rintro (rfl | rfl)
        · exact na (Finset.mem_insert_of_mem hu)
        · exact nb hu
      exact ⟨w,by simp [hu],by simpa [ne] using wi, by simpa [ne] using wj⟩

def orient (need : Nat) (ws : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun seen => incl need seen)
    (fun w rest next seen =>
      let suffix := unionBits diff rest
      let branch := fun d =>
        let acc := Nat.lor seen (dir d w)
        incl need (Nat.lor acc suffix) && next acc
      branch true || branch false) ws

theorem orient_yes {m g : Nat} {sign : Nat → Bool} (ws : List Nat) (seen : Nat)
    (h : ∀ i, (needs m g).testBit i = true → seen.testBit i = true ∨
        ∃ w ∈ ws, w.testBit i = sign w ∧ w.testBit (offset+i) = !(sign w)) :
    orient (needs m g) ws seen = true := by
  induction ws generalizing seen with
  | nil =>
    apply incl_of
    intro i hi
    simpa using h i hi
  | cons a rest ih =>
    let acc := seen ||| dir (sign a) a
    have cov : ∀ i, (needs m g).testBit i = true → acc.testBit i = true ∨
        ∃ w ∈ rest, w.testBit i = sign w ∧ w.testBit (offset+i) = !(sign w) := by
      intro i hi
      rcases h i hi with old | ⟨w,hw,h1,h2⟩
      · left; simp [acc, old]
      · rcases List.mem_cons.mp hw with rfl | hw
        · left; rw [show acc = seen ||| dir (sign w) w from rfl, Nat.testBit_or, Bool.or_eq_true]
          exact Or.inr ((dir_bit (need_bits hi).1 ..).mpr ⟨h1,h2⟩)
        · exact Or.inr ⟨w,hw,h1,h2⟩
    have hcut : incl (needs m g) (Nat.lor acc (unionBits diff rest)) = true := by
      apply incl_of
      intro i hi
      change (acc ||| unionBits diff rest).testBit i = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      rcases cov i hi with h1 | ⟨w,hw,h1,h2⟩
      · exact Or.inl h1
      · right
        apply unionBit hw
        simp only [diff, Nat.testBit_xor, Nat.testBit_shiftRight, h1, h2]
        cases sign w <;> decide
    have branch : (incl (needs m g) (Nat.lor acc (unionBits diff rest)) &&
        orient (needs m g) rest acc) = true := Bool.and_eq_true_iff.mpr ⟨hcut, ih acc cov⟩
    unfold acc at branch
    change (_ || _) = true
    rw [Bool.or_eq_true]
    cases hd : sign a
    · rw [hd] at branch; exact Or.inr branch
    · rw [hd] at branch; exact Or.inl branch

def feasible (_m _g q fuel t : Nat) (ws : List Nat) : Bool :=
  Nat.ble (ws.length + t) (fuel+1) &&
    (if t == 0 then incl q (unionBits (dir true) ws) else
      incl q (unionBits diff ws) &&
      (ws.length + t != fuel+1 || orient q ws 0))

theorem feasible_yes {m g fuel k t : Nat} {ws : List Nat} (nd : ws.Nodup)
    (hk : k ≤ fuel) (live : LiveWord m g k t ws.toFinset) :
    feasible m g (needs m g) fuel t ws = true := by
  have cap := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at cap
  unfold feasible
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Nat.ble_eq.mpr (by omega),?_⟩
  by_cases z : t = 0
  · subst t; simp [directed live]
  · simp only [beq_iff_eq, z, ite_false, undirected live, Bool.true_and, Bool.or_eq_true]
    by_cases tight : ws.length + t = fuel+1
    · right
      obtain ⟨s,hs⟩ := noReuseSigns live (by rw [List.toFinset_card_of_nodup nd]; omega)
      apply orient_yes (sign := s)
      intro i hi
      obtain ⟨_,mi,mj,gi,gj⟩ := need_bits hi
      obtain ⟨w,hw,h1,h2⟩ := hs i (offset+i) mi mj gi gj
      exact Or.inr ⟨w,List.mem_toFinset.mp hw,h1,h2⟩
    · left; simpa using tight

def force {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.rec (f 0) (fun n _ => f (n+1)) x

theorem force_eq {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := by cases x <;> rfl

def testChild (m : Nat) (ws : List Nat) (z : Nat) (f : Nat → Bool) : Bool :=
  force z fun v => v != 0 && v != m && !ws.contains v && f v

def scan (m k t : Nat) (ws : List Nat) (next : Nat → List Nat → Bool) : Bool :=
  let l := ws.length
  let extra := k+2-l-t
  (t != 0 && ws.any (fun a =>
    testChild m ws (Nat.xor m a) fun z =>
      next (t-1) (z :: ws.erase a) || (extra != 0 && next (t-1) (z :: ws)))) ||
  ws.any (fun a => ws.any (fun b => Nat.blt a b &&
    (let tryOp := fun z => testChild m ws z fun v =>
       let u := ws.erase a
       next t (v :: u.erase b) || (extra != 0 && (next t (v :: ws.erase b) ||
       next t (v :: u) || (Nat.ble 2 extra && next t (v :: ws))))
     tryOp (Nat.land a b) || tryOp (Nat.lor a b))))

def walk (m g need : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, ws => ws.contains g
  | k+1, t, ws => feasible m g need (k+1) t ws &&
      (ws.contains g || scan m k t ws (walk m g need k))

theorem freshChild {m z : Nat} {ws : List Nat} {f : Nat → Bool}
    (p : properWord m z) (fresh : z ∉ ws) (h : f z = true) : testChild m ws z f = true := by
  simp [testChild, force_eq, p.1, p.2, fresh, h]

theorem walk_yes {m g : Nat} (fuel : Nat) {k t : Nat} {ws : List Nat} (nd : ws.Nodup)
    (hk : k ≤ fuel) (live : LiveWord m g k t ws.toFinset) :
    walk m g (needs m g) fuel t ws = true := by
  induction fuel generalizing k t ws with
  | zero =>
    obtain rfl : k = 0 := by omega
    obtain ⟨_,eq,_⟩ := live
    apply List.contains_iff_mem.mpr; rw [← List.mem_toFinset, eq]; simp
  | succ fuel ih =>
    rw [walk, feasible_yes nd hk live, Bool.true_and, Bool.or_eq_true]
    cases k with
    | zero =>
      obtain ⟨_,eq,_⟩ := live
      left; apply List.contains_iff_mem.mpr; rw [← List.mem_toFinset, eq]; simp
    | succ k =>
      right
      rcases live with ⟨nt,U,a,rfl,eq,_,fresh,tail⟩ | ⟨U,a,b,d,eq,_,_,ab,fresh,tail⟩
      · let z := m ^^^ a
        have ha : a ∈ ws := List.mem_toFinset.mp (eq ▸ Finset.mem_insert_self ..)
        have hz : z ∉ ws := fun h => fresh (eq ▸ List.mem_toFinset.mpr h)
        have hzt : z ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
        have cap := (liveWordSize tail).2
        change (insert z U).card + nt ≤ k+1 at cap
        rw [Finset.card_insert_of_notMem hzt] at cap
        apply Bool.or_eq_true_iff.mpr; left
        apply Bool.and_eq_true_iff.mpr
        refine ⟨by simp, List.any_eq_true.mpr ⟨a,ha,?_⟩⟩
        apply freshChild (liveWordProper tail _ (Finset.mem_insert_self ..)) hz
        apply Bool.or_eq_true_iff.mpr
        by_cases kept : a ∈ U
        · rw [Finset.insert_eq_of_mem kept] at eq
          have l := List.toFinset_card_of_nodup nd
          rw [eq] at l
          right
          apply Bool.and_eq_true_iff.mpr
          refine ⟨by simp only [bne_iff_ne]; omega,?_⟩
          apply ih (k := k) (nd.cons hz) (by omega)
          simpa only [List.toFinset_cons, eq, z, Nat.add_sub_cancel] using tail
        · left
          have e : (ws.erase a).toFinset = U := by
            rw [eraseWordSet nd,eq,Finset.erase_insert kept]
          apply ih (k := k) ((nd.erase a).cons (fun h => hz (List.mem_of_mem_erase h))) (by omega)
          simpa only [List.toFinset_cons, e, z, Nat.add_sub_cancel] using tail
      · have go {a b : Nat} (ab : a < b) (eq : ws.toFinset = insert a (insert b U))
            (hf : binWord d a b ∉ insert a (insert b U))
            (ht : LiveWord m g k t (insert (binWord d a b) U)) :
            scan m fuel t ws (walk m g (needs m g) fuel) = true := by
          let z := binWord d a b
          have ha : a ∈ ws := List.mem_toFinset.mp (eq ▸ Finset.mem_insert_self ..)
          have hb : b ∈ ws := List.mem_toFinset.mp (eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
          have hz : z ∉ ws := fun h => hf (eq ▸ List.mem_toFinset.mpr h)
          have hzt : z ∉ U := fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
          have cap := (liveWordSize ht).2
          change (insert z U).card + t ≤ k+1 at cap
          rw [Finset.card_insert_of_notMem hzt] at cap
          apply Bool.or_eq_true_iff.mpr; right
          apply List.any_eq_true.mpr; refine ⟨a,ha,List.any_eq_true.mpr ⟨b,hb,?_⟩⟩
          apply Bool.and_eq_true_iff.mpr; refine ⟨Nat.blt_eq.mpr ab,?_⟩
          let next := walk m g (needs m g) fuel t
          have check : testChild m ws z (fun v =>
            next (v :: (ws.erase a).erase b) || (fuel+2-ws.length-t != 0 &&
            (next (v :: ws.erase b) || next (v :: ws.erase a) ||
            (Nat.ble 2 (fuel+2-ws.length-t) && next (v :: ws))))) = true := by
            apply freshChild (liveWordProper ht _ (Finset.mem_insert_self ..)) hz
            have finish (r : List Nat) (hr : r.Nodup) (hs : r.toFinset = U) : next (z :: r) = true := by
              have n : z ∉ r := fun h => hzt (hs ▸ List.mem_toFinset.mpr h)
              apply ih (k := k) (hr.cons n) (by omega)
              simpa only [List.toFinset_cons,hs] using ht
            have len := List.toFinset_card_of_nodup nd
            rw [eq] at len
            have aa : a ≠ b := Nat.ne_of_lt ab
            have bb : b ≠ a := Ne.symm aa
            simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, Nat.ble_eq]
            by_cases ka : a ∈ U <;> by_cases kb : b ∈ U
            · have same : ws.toFinset = U := by simpa [ka,kb] using eq
              simp [ka,kb] at len
              exact Or.inr ⟨by omega,Or.inr ⟨by omega,finish ws nd same⟩⟩
            · have same : (ws.erase b).toFinset = U := by
                rw [eraseWordSet nd,eq,Finset.insert_comm,Finset.insert_eq_of_mem ka,
                  Finset.erase_insert kb]
              rw [Finset.insert_comm,Finset.insert_eq_of_mem ka,Finset.card_insert_of_notMem kb] at len
              exact Or.inr ⟨by omega,Or.inl (Or.inl (finish _ (nd.erase b) same))⟩
            · have same : (ws.erase a).toFinset = U := by
                rw [eraseWordSet nd,eq,Finset.insert_eq_of_mem kb,Finset.erase_insert ka]
              rw [Finset.insert_eq_of_mem kb,Finset.card_insert_of_notMem ka] at len
              exact Or.inr ⟨by omega,Or.inl (Or.inr (finish _ (nd.erase a) same))⟩
            · left
              apply finish _ ((nd.erase a).erase b)
              rw [eraseWordSet (nd.erase a),eraseWordSet nd,eq,
                Finset.erase_insert (by simpa [aa] using ka),Finset.erase_insert kb]
          cases d
          · exact Bool.or_eq_true_iff.mpr (Or.inl check)
          · exact Bool.or_eq_true_iff.mpr (Or.inr check)
        rcases lt_or_gt_of_ne ab with h | h
        · exact go h eq fresh tail
        · apply go h (eq.trans (Finset.insert_comm ..))
          · rwa [binWord_comm,Finset.insert_comm b a]
          · rwa [binWord_comm]

abbrev Fact := Nat × List Nat × Nat × Nat

def ValidFact (b : Fact) : Prop := Lower b.1 b.2.1 b.2.2.2 (b.2.2.1+1)

def byCut (m g fuel : Nat) (ws : List Nat) (b : Fact) : Bool :=
  let cut := b.1
  (m &&& cut) == cut && (g &&& cut) == b.2.2.2 && b.2.2.2 != 0 && b.2.2.2 != cut &&
    Nat.blt fuel (b.2.2.1 + 1 + flatCount cut ws) &&
    ws.all (fun w => availableB cut b.2.1 (w &&& cut))

theorem cut_no {m g fuel k t : Nat} {ws : List Nat} {b : Fact} (known : ValidFact b)
    (nd : ws.Nodup) (hk : k ≤ fuel) (live : LiveWord m g k t ws.toFinset) :
    byCut m g fuel ws b ≠ true := by
  intro yes
  obtain ⟨cut,stock,n,goal⟩ := b
  simp only [byCut, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Nat.blt_eq] at yes
  obtain ⟨⟨⟨⟨⟨sub,eq⟩,nz⟩,nf⟩,cap⟩,supply⟩ := yes
  obtain ⟨c,cb,built⟩ := maskedBuild live cut sub (by simpa [maskedFlat,eq] using And.intro nz nf)
  rw [← flatCountCard cut nd] at cb
  have sup : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut stock w := by
    intro w hw
    simp only [projectedStock,visibleWords,Finset.mem_insert,Finset.mem_image,List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v,hv,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp supply v hv)
  obtain ⟨vs,vl,vb,vh⟩ := buildableWords built sup
  rw [eq] at vh
  have lb : n+1 ≤ vs.length := known vs vb vh
  omega

def checkRoot (m g fuel : Nat) (cuts : List Fact) (ws : List Nat) : Bool :=
  let q := needs m g
  !incl q (unionBits diff ws) || cuts.any (byCut m g fuel ws) ||
    (List.range (fuel+1)).all (fun t => !walk m g q fuel t ws)

theorem certify (b : Fact) (cuts : List Fact) (known : ∀ c ∈ cuts, ValidFact c)
    (all : ∀ w ∈ b.2.1, Masked b.1 w) (nd : b.2.1.Nodup)
    (nz : properWord b.1 b.2.2.2)
    (certificate : b.2.1.sublists.all (checkRoot b.1 b.2.2.2 b.2.2.1 cuts) = true) :
    ValidFact b := by
  obtain ⟨m,stock,fuel,goal⟩ := b
  intro vs built hit
  by_contra bad
  change ¬ fuel+1 ≤ vs.length at bad
  obtain ⟨k,t,S,lk,live,sub⟩ := extractWordLive all built hit nz
  let ws := stock.filter (fun w => decide (w ∈ S))
  have eq : ws.toFinset = S := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨sub w h,h⟩⟩
  have lh : LiveWord m goal k t ws.toFinset := eq ▸ live
  have hs : ws ∈ stock.sublists := List.mem_sublists.mpr List.filter_sublist
  have wn : ws.Nodup := nd.filter _
  have checked := List.all_eq_true.mp certificate ws hs
  have cap : k ≤ fuel := by omega
  simp only [checkRoot,undirected lh,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    List.any_eq_true] at checked
  rcases checked with ⟨c,hc,y⟩ | nope
  · exact cut_no (known c hc) wn cap lh y
  · have nt := (liveWordSize lh).1
    have h := List.all_eq_true.mp nope t (List.mem_range.mpr (by omega))
    rw [walk_yes fuel wn cap lh] at h; contradiction


def b0 : Fact := (0x76eddbb76eddbb76eddbb76eddbb76ec0000003f80fe03f80000000001fc000, [0x3060c183060c183060c183060c18306000000000000003f8000000000000000, 0x408102040810204081020408102040800000003f80fe0000000000000000000, 0x60c183060c183060c183060c183060c000000000000000000000000001fc000, 0x40810204081020408102040810204080000003f800003f8000000000000000], 6, 0x3f80fe03f80000000001fc000)
def cuts0 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed0 : b0.2.1.sublists.all (checkRoot b0.1 b0.2.2.2 b0.2.2.1 cuts0) = true := by decide +kernel

theorem lower0 : ValidFact b0 := by
  refine certify b0 cuts0 ?_ ?_ ?_ ?_ computed0
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b1 : Fact := (0x78f1e3c78f1e3c78f1e3c78f1e3c78f00000003f80fe03f8001fc07f0000000, [0x3060c183060c183060c183060c18306000000000000003f8000000000000000, 0x408102040810204081020408102040800000003f80fe0000000000000000000, 0x60c183060c183060c183060c183060c00000000000000000001fc0000000000, 0x81020408102040810204081020408100000003f800003f8000000000000000], 6, 0x3f80fe03f8001fc07f0000000)
def cuts1 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed1 : b1.2.1.sublists.all (checkRoot b1.1 b1.2.2.2 b1.2.2.1 cuts1) = true := by decide +kernel

theorem lower1 : ValidFact b1 := by
  refine certify b1 cuts1 ?_ ?_ ?_ ?_ computed1
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b2 : Fact := (0x3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7c00000000000003f8001fc07f01fc000, [0x60c183060c183060c183060c183060c00000000000000000000000001fc000, 0x81020408102040810204081020408100000000000000000001fc07f0000000, 0x204081020408102040810204081020400000000000000000001fc00001fc000, 0xc183060c183060c183060c183060c1800000000000003f8000000000000000], 6, 0x3f8001fc07f01fc000)
def cuts2 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed2 : b2.2.1.sublists.all (checkRoot b2.1 b2.2.2.2 b2.2.2.1 cuts2) = true := by decide +kernel

theorem lower2 : ValidFact b2 := by
  refine certify b2 cuts2 ?_ ?_ ?_ ?_ computed2
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b3 : Fact := (0x4e9d3a74e9d3a74e9d3a74e9d3a74e9c0000003f80fe0000001fc07f01fc000, [0x60c183060c183060c183060c183060c00000000000000000000000001fc000, 0x81020408102040810204081020408100000000000000000001fc07f0000000, 0x408102040810204081020408102040800000000000000000001fc00001fc000, 0xc183060c183060c183060c183060c180000003f80000000000000000000000], 6, 0x3f80fe0000001fc07f01fc000)
def cuts3 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed3 : b3.2.1.sublists.all (checkRoot b3.1 b3.2.2.2 b3.2.2.1 cuts3) = true := by decide +kernel

theorem lower3 : ValidFact b3 := by
  refine certify b3 cuts3 ?_ ?_ ?_ ?_ computed3
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b4 : Fact := (0x76eddbb76eddbb76eddbb76eddbb76ec0000003f80fe03f80000000001fc000, [0x3060c183060c183060c183060c18306000000000000003f8000000000000000, 0x408102040810204081020408102040800000003f80fe0000000000000000000, 0x122448912244891224489122448912240000000000fe0000000000000000000, 0x40810204081020408102040810204080000003f800003f8000000000000000], 6, 0x3f80fe03f80000000001fc000)
def cuts4 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed4 : b4.2.1.sublists.all (checkRoot b4.1 b4.2.2.2 b4.2.2.1 cuts4) = true := by decide +kernel

theorem lower4 : ValidFact b4 := by
  refine certify b4 cuts4 ?_ ?_ ?_ ?_ computed4
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b5 : Fact := (0x4e9d3a74e9d3a74e9d3a74e9d3a74e9c0000003f80fe0000001fc07f01fc000, [0x60c183060c183060c183060c183060c00000000000000000000000001fc000, 0x408102040810204081020408102040800000003f80fe0000000000000000000, 0x20408102040810204081020408102040000000000fe00000000007f0000000, 0xc183060c183060c183060c183060c180000003f80000000000000000000000], 6, 0x3f80fe0000001fc07f01fc000)
def cuts5 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed5 : b5.2.1.sublists.all (checkRoot b5.1 b5.2.2.2 b5.2.2.1 cuts5) = true := by decide +kernel

theorem lower5 : ValidFact b5 := by
  refine certify b5 cuts5 ?_ ?_ ?_ ?_ computed5
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b6 : Fact := (0x76eddbb76eddbb76eddbb76eddbb76ec0000003f80fe03f80000000001fc000, [0x60c183060c183060c183060c183060c00000000000000000000000001fc000, 0x408102040810204081020408102040800000003f80fe0000000000000000000, 0x122448912244891224489122448912240000000000fe0000000000000000000, 0x40810204081020408102040810204080000003f800003f8000000000000000], 6, 0x3f80fe03f80000000001fc000)
def cuts6 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed6 : b6.2.1.sublists.all (checkRoot b6.1 b6.2.2.2 b6.2.2.1 cuts6) = true := by decide +kernel

theorem lower6 : ValidFact b6 := by
  refine certify b6 cuts6 ?_ ?_ ?_ ?_ computed6
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b7 : Fact := (0x4e9d3a74e9d3a74e9d3a74e9d3a74e9c0000003f80fe0000001fc07f01fc000, [0x60c183060c183060c183060c183060c00000000000000000000000001fc000, 0x81020408102040810204081020408100000000000000000001fc07f0000000, 0x20408102040810204081020408102040000000000fe00000000007f0000000, 0xc183060c183060c183060c183060c180000003f80000000000000000000000], 6, 0x3f80fe0000001fc07f01fc000)
def cuts7 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed7 : b7.2.1.sublists.all (checkRoot b7.1 b7.2.2.2 b7.2.2.1 cuts7) = true := by decide +kernel

theorem lower7 : ValidFact b7 := by
  refine certify b7 cuts7 ?_ ?_ ?_ ?_ computed7
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b8 : Fact := (0x3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7c00000000000003f8001fc07f01fc000, [0x81020408102040810204081020408100000000000000000001fc07f0000000, 0x3060c183060c183060c183060c18306000000000000003f8000000000000000, 0x1224489122448912244891224489122400000000000000000000007f0000000, 0x204081020408102040810204081020400000000000000000001fc00001fc000], 6, 0x3f8001fc07f01fc000)
def cuts8 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed8 : b8.2.1.sublists.all (checkRoot b8.1 b8.2.2.2 b8.2.2.1 cuts8) = true := by decide +kernel

theorem lower8 : ValidFact b8 := by
  refine certify b8 cuts8 ?_ ?_ ?_ ?_ computed8
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b9 : Fact := (0x78f1e3c78f1e3c78f1e3c78f1e3c78f00000003f80fe03f8001fc07f0000000, [0x3060c183060c183060c183060c18306000000000000003f8000000000000000, 0x408102040810204081020408102040800000003f80fe0000000000000000000, 0x102040810204081020408102040810200000000000fe00000000007f0000000, 0x60c183060c183060c183060c183060c00000000000000000001fc0000000000], 6, 0x3f80fe03f8001fc07f0000000)
def cuts9 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed9 : b9.2.1.sublists.all (checkRoot b9.1 b9.2.2.2 b9.2.2.1 cuts9) = true := by decide +kernel

theorem lower9 : ValidFact b9 := by
  refine certify b9 cuts9 ?_ ?_ ?_ ?_ computed9
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b10 : Fact := (0x3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7c00000000000003f8001fc07f01fc000, [0x60c183060c183060c183060c183060c00000000000000000000000001fc000, 0x81020408102040810204081020408100000000000000000001fc07f0000000, 0x1224489122448912244891224489122400000000000000000000007f0000000, 0x204081020408102040810204081020400000000000000000001fc00001fc000], 6, 0x3f8001fc07f01fc000)
def cuts10 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed10 : b10.2.1.sublists.all (checkRoot b10.1 b10.2.2.2 b10.2.2.1 cuts10) = true := by decide +kernel

theorem lower10 : ValidFact b10 := by
  refine certify b10 cuts10 ?_ ?_ ?_ ?_ computed10
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b11 : Fact := (0x78f1e3c78f1e3c78f1e3c78f1e3c78f00000003f80fe03f8001fc07f0000000, [0x81020408102040810204081020408100000000000000000001fc07f0000000, 0x3060c183060c183060c183060c18306000000000000003f8000000000000000, 0x102040810204081020408102040810200000000000fe00000000007f0000000, 0x60c183060c183060c183060c183060c00000000000000000001fc0000000000], 6, 0x3f80fe03f8001fc07f0000000)
def cuts11 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed11 : b11.2.1.sublists.all (checkRoot b11.1 b11.2.2.2 b11.2.2.1 cuts11) = true := by decide +kernel

theorem lower11 : ValidFact b11 := by
  refine certify b11 cuts11 ?_ ?_ ?_ ?_ computed11
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b12 : Fact := (0x7efdfbf7efdfbf7efdfbf7efdfbf7efc0000003f80fe03f8001fc07f01fc000, [0x60c183060c183060c183060c183060c00000000000000000000000001fc000, 0x81020408102040810204081020408100000000000000000001fc07f0000000, 0x3060c183060c183060c183060c18306000000000000003f8000000000000000, 0x408102040810204081020408102040800000003f80fe0000000000000000000, 0x122448912244891224489122448912240000000000fe00000000007f0000000, 0x60c183060c183060c183060c183060c00000000000000000001fc00001fc000, 0xc183060c183060c183060c183060c180000003f800003f8000000000000000], 7, 0x3f80fe03f8001fc07f01fc000)
def cuts12 : List Fact := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed12 : b12.2.1.sublists.all (checkRoot b12.1 b12.2.2.2 b12.2.2.1 cuts12) = true := by decide +kernel

theorem lower12 : ValidFact b12 := by
  refine certify b12 cuts12 ?_ ?_ ?_ ?_ computed12
  · intro c hc
    simp only [cuts12, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lower0
    · exact lower1
    · exact lower2
    · exact lower3
    · exact lower4
    · exact lower5
    · exact lower6
    · exact lower7
    · exact lower8
    · exact lower9
    · exact lower10
    · exact lower11
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b13 : Fact := (0x76eddbb76eddbb76eddbb76eddbb76ec0000003f80fffff80fe0000001fc07f, [0x3060c183060c183060c183060c18306000000000000003f80fe000000000000, 0x408102040810204081020408102040800000003f80fffc00000000000000000, 0x122448912244891224489122448912240000000000fe0000000000000000000, 0x60c183060c183060c183060c183060c000000000000000000000000001fc000, 0x40810204081020408102040810204080000003f800003f8000000000000000], 7, 0x3f80fffff80fe0000001fc07f)
def cuts13 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed13 : b13.2.1.sublists.all (checkRoot b13.1 b13.2.2.2 b13.2.2.1 cuts13) = true := by decide +kernel

theorem lower13 : ValidFact b13 := by
  refine certify b13 cuts13 ?_ ?_ ?_ ?_ computed13
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b14 : Fact := (0x78f1e3c78f1e3c78f1e3c78f1e3c78f00000003f80fffff80fffc07ffe00000, [0x3060c183060c183060c183060c18306000000000000003f80fe000000000000, 0x408102040810204081020408102040800000003f80fffc00000000000000000, 0x102040810204081020408102040810200000000000fe00000000007f0000000, 0x60c183060c183060c183060c183060c00000000000000000001fc0000000000, 0x81020408102040810204081020408100000003f800003f8000000000000000], 7, 0x3f80fffff80fffc07ffe00000)
def cuts14 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed14 : b14.2.1.sublists.all (checkRoot b14.1 b14.2.2.2 b14.2.2.1 cuts14) = true := by decide +kernel

theorem lower14 : ValidFact b14 := by
  refine certify b14 cuts14 ?_ ?_ ?_ ?_ computed14
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b15 : Fact := (0x3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e7c00000000000003f80fffc07ffffc07f, [0x60c183060c183060c183060c183060c00000000000000000000000001fc07f, 0x81020408102040810204081020408100000000000000000001fc07ffe00000, 0x1224489122448912244891224489122400000000000000000000007f0000000, 0x204081020408102040810204081020400000000000000000001fc00001fc000, 0xc183060c183060c183060c183060c1800000000000003f8000000000000000], 7, 0x3f80fffc07ffffc07f)
def cuts15 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed15 : b15.2.1.sublists.all (checkRoot b15.1 b15.2.2.2 b15.2.2.1 cuts15) = true := by decide +kernel

theorem lower15 : ValidFact b15 := by
  refine certify b15 cuts15 ?_ ?_ ?_ ?_ computed15
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b16 : Fact := (0x4e9d3a74e9d3a74e9d3a74e9d3a74e9c0000003f80fffc00001fc07ffffc07f, [0x60c183060c183060c183060c183060c00000000000000000000000001fc07f, 0x81020408102040810204081020408100000000000000000001fc07ffe00000, 0x20408102040810204081020408102040000000000fe00000000007f0000000, 0x408102040810204081020408102040800000000000000000001fc00001fc000, 0xc183060c183060c183060c183060c180000003f80000000000000000000000], 7, 0x3f80fffc00001fc07ffffc07f)
def cuts16 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed16 : b16.2.1.sublists.all (checkRoot b16.1 b16.2.2.2 b16.2.2.1 cuts16) = true := by decide +kernel

theorem lower16 : ValidFact b16 := by
  refine certify b16 cuts16 ?_ ?_ ?_ ?_ computed16
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b17 : Fact := (0x7efdfbf7efdfbf7efdfbf7efdfbf7efc0000003f80fffff80fffc07ffffc07f, [0x60c183060c183060c183060c183060c00000000000000000000000001fc07f, 0x81020408102040810204081020408100000000000000000001fc07ffe00000, 0x3060c183060c183060c183060c18306000000000000003f80fe000000000000, 0x408102040810204081020408102040800000003f80fffc00000000000000000, 0x122448912244891224489122448912240000000000fe00000000007f0000000, 0x60c183060c183060c183060c183060c00000000000000000001fc00001fc000, 0xc183060c183060c183060c183060c180000003f800003f8000000000000000], 8, 0x3f80fffff80fffc07ffffc07f)
def cuts17 : List Fact := [b13, b14, b15, b16]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed17 : b17.2.1.sublists.all (checkRoot b17.1 b17.2.2.2 b17.2.2.1 cuts17) = true := by decide +kernel

theorem lower17 : ValidFact b17 := by
  refine certify b17 cuts17 ?_ ?_ ?_ ?_ computed17
  · intro c hc
    simp only [cuts17, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact lower13
    · exact lower14
    · exact lower15
    · exact lower16
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b18 : Fact := (0xf1e3c78f1e3c78f1e3c78f1e3c78f1e007ffffc07ffffc07ffe000000000000, [0x3060c183060c183060c183060c1830600000000000000007ffe000000000000, 0x40810204081020408102040810204080000000007ffffc00000000000000000, 0x10204081020408102040810204081020000fe00000fe0000000000000000000, 0x81020408102040810204081020408100000000007f000007f00000000000000, 0x60c183060c183060c183060c183060c007f0000000000000000000000000000], 7, 0x7ffffc07ffffc07ffe000000000000)
def cuts18 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed18 : b18.2.1.sublists.all (checkRoot b18.1 b18.2.2.2 b18.2.2.1 cuts18) = true := by decide +kernel

theorem lower18 : ValidFact b18 := by
  refine certify b18 cuts18 ?_ ?_ ?_ ?_ computed18
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b19 : Fact := (0x7efdfbf7efdfbf7efdfbf7efdfbf7efc0000003f80fe03f8001fc07f01fc000, [0x81020408102040810204081020408100000000000000000001fc07f0000000, 0x3060c183060c183060c183060c18306000000000000003f8000000000000000, 0x408102040810204081020408102040800000003f80fe0000000000000000000, 0x60c183060c183060c183060c183060c00000000000000000001fc00001fc000, 0xc183060c183060c183060c183060c180000003f800003f8000000000000000], 7, 0x3f80fe03f8001fc07f01fc000)
def cuts19 : List Fact := [b0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed19 : b19.2.1.sublists.all (checkRoot b19.1 b19.2.2.2 b19.2.2.1 cuts19) = true := by decide +kernel

theorem lower19 : ValidFact b19 := by
  refine certify b19 cuts19 ?_ ?_ ?_ ?_ computed19
  · intro c hc
    simp only [cuts19, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower0
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b20 : Fact := (0x993264c993264c993264c993264c9933f80fe000000003fff0003fff0000000, [0x1020408102040810204081020408102000000000000003fff00000000000000, 0x81020408102040810204081020408103f80fe00000000000000000000000000, 0x810204081020408102040810204081000000000000000007f0003f800000000, 0x8102040810204081020408102040813f8000000000003f8000000000000000], 6, 0x3f80fe000000003fff0003fff0000000)
def cuts20 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed20 : b20.2.1.sublists.all (checkRoot b20.1 b20.2.2.2 b20.2.2.1 cuts20) = true := by decide +kernel

theorem lower20 : ValidFact b20 := by
  refine certify b20 cuts20 ?_ ?_ ?_ ?_ computed20
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b21 : Fact := (0x9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3ff80fe000000003fff0003fff0003f80, [0x60c183060c183060c183060c183060c0000000000000000000000000003f80, 0x1020408102040810204081020408102000000000000003fff00000000000000, 0x81020408102040810204081020408103f80fe00000000000000000000000000, 0x810204081020408102040810204081000000000000000007f0003f800003f80, 0xc183060c183060c183060c183060c1bf8000000000003f8000000000000000], 7, 0x3f80fe000000003fff0003fff0003f80)
def cuts21 : List Fact := [b20]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed21 : b21.2.1.sublists.all (checkRoot b21.1 b21.2.2.2 b21.2.2.1 cuts21) = true := by decide +kernel

theorem lower21 : ValidFact b21 := by
  refine certify b21 cuts21 ?_ ?_ ?_ ?_ computed21
  · intro c hc
    simp only [cuts21, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower20
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b22 : Fact := (0x7efdfbf7efdfbf7efdfbf7efdfbf7efc0000003f80fe03f8001fc07f01fc000, [0x60c183060c183060c183060c183060c00000000000000000000000001fc000, 0x81020408102040810204081020408100000000000000000001fc07f0000000, 0x408102040810204081020408102040800000003f80fe0000000000000000000, 0x60c183060c183060c183060c183060c00000000000000000001fc00001fc000, 0xc183060c183060c183060c183060c180000003f800003f8000000000000000], 7, 0x3f80fe03f8001fc07f01fc000)
def cuts22 : List Fact := [b2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed22 : b22.2.1.sublists.all (checkRoot b22.1 b22.2.2.2 b22.2.2.1 cuts22) = true := by decide +kernel

theorem lower22 : ValidFact b22 := by
  refine certify b22 cuts22 ?_ ?_ ?_ ?_ computed22
  · intro c hc
    simp only [cuts22, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower2
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b23 : Fact := (0xc3870e1c3870e1c3870e1c3870e1c38407ffe0007ffe00000000000001fff80, [0x204081020408102040810204081020400000000000000000000000001fff80, 0x8102040810204081020408102040810007ffe00000000000000000000000000, 0x81020408102040810204081020408100000000007f000000000000000003f80, 0x4081020408102040810204081020408007f00000000000000000000001fc000], 6, 0x7ffe0007ffe00000000000001fff80)
def cuts23 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed23 : b23.2.1.sublists.all (checkRoot b23.1 b23.2.2.2 b23.2.2.1 cuts23) = true := by decide +kernel

theorem lower23 : ValidFact b23 := by
  refine certify b23 cuts23 ?_ ?_ ?_ ?_ computed23
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b24 : Fact := (0xf3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e407ffe0007ffe0007f000000001fff80, [0x204081020408102040810204081020400000000000000000000000001fff80, 0x3060c183060c183060c183060c1830600000000000000007f00000000000000, 0x8102040810204081020408102040810007ffe00000000000000000000000000, 0x81020408102040810204081020408100000000007f000007f00000000003f80, 0x60c183060c183060c183060c183060c007f00000000000000000000001fc000], 7, 0x7ffe0007ffe0007f000000001fff80)
def cuts24 : List Fact := [b23]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed24 : b24.2.1.sublists.all (checkRoot b24.1 b24.2.2.2 b24.2.2.1 cuts24) = true := by decide +kernel

theorem lower24 : ValidFact b24 := by
  refine certify b24 cuts24 ?_ ?_ ?_ ?_ computed24
  · intro c hc
    simp only [cuts24, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower23
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b25 : Fact := (0xc3870e1c3870e1c3870e1c3870e1c38407ffe0007ffe00000000000001fff80, [0x204081020408102040810204081020400000000000000000000000001fff80, 0x40810204081020408102040810204080000000007ffe0000000000000000000, 0x81020408102040810204081020408100000000007f000000000000000003f80, 0x4081020408102040810204081020408007f00000000000000000000001fc000], 6, 0x7ffe0007ffe00000000000001fff80)
def cuts25 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed25 : b25.2.1.sublists.all (checkRoot b25.1 b25.2.2.2 b25.2.2.1 cuts25) = true := by decide +kernel

theorem lower25 : ValidFact b25 := by
  refine certify b25 cuts25 ?_ ?_ ?_ ?_ computed25
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b26 : Fact := (0xc3870e1c3870e1c3870e1c3870e1c38407ffe0007ffe0000001fffff01fff80, [0x204081020408102040810204081020400000000000000000000000001fff80, 0x1fffff0000000, 0x40810204081020408102040810204080000000007ffe0000000000000000000, 0x81020408102040810204081020408100000000007f00000000003f800003f80, 0x4081020408102040810204081020408007f0000000000000001fc00001fc000], 7, 0x7ffe0007ffe0000001fffff01fff80)
def cuts26 : List Fact := [b25]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed26 : b26.2.1.sublists.all (checkRoot b26.1 b26.2.2.2 b26.2.2.1 cuts26) = true := by decide +kernel

theorem lower26 : ValidFact b26 := by
  refine certify b26 cuts26 ?_ ?_ ?_ ?_ computed26
  · intro c hc
    simp only [cuts26, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower25
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b27 : Fact := (0xb366cd9b366cd9b366cd9b366cd9b36407ffe00000000007f000000001fff80, [0x204081020408102040810204081020400000000000000000000000001fff80, 0x3060c183060c183060c183060c1830600000000000000007f00000000000000, 0x12244891224489122448912244891224000fe00000000000000000000000000, 0x2040810204081020408102040810204007f00000000000000000000001fc000], 6, 0x7ffe00000000007f000000001fff80)
def cuts27 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed27 : b27.2.1.sublists.all (checkRoot b27.1 b27.2.2.2 b27.2.2.1 cuts27) = true := by decide +kernel

theorem lower27 : ValidFact b27 := by
  refine certify b27 cuts27 ?_ ?_ ?_ ?_ computed27
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b28 : Fact := (0xb76eddbb76eddbb76eddbb76eddbb76fffffe000000003fff000000001fff80, [0x60c183060c183060c183060c183060c00000000000000000000000001fff80, 0x3060c183060c183060c183060c18306000000000000003fff00000000000000, 0x81020408102040810204081020408103ffffe00000000000000000000000000, 0x12244891224489122448912244891224000fe00000000000000000000000000, 0x2040810204081020408102040810204007f00000000000000000000001fc000, 0x408102040810204081020408102040bf8000000000003f8000000000000000], 7, 0x3ffffe000000003fff000000001fff80)
def cuts28 : List Fact := [b27]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed28 : b28.2.1.sublists.all (checkRoot b28.1 b28.2.2.2 b28.2.2.1 cuts28) = true := by decide +kernel

theorem lower28 : ValidFact b28 := by
  refine certify b28 cuts28 ?_ ?_ ?_ ?_ computed28
  · intro c hc
    simp only [cuts28, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower27
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b29 : Fact := (0xc3870e1c3870e1c3870e1c3870e1c38407ffe0007ffe00000000000001fff80, [0x40810204081020408102040810204080000000007ffe0000000000000000000, 0x8102040810204081020408102040810007ffe00000000000000000000000000, 0x2040810204081020408102040810204000fe00000fe0000000000000000000, 0x4081020408102040810204081020408007f00000000000000000000001fc000], 6, 0x7ffe0007ffe00000000000001fff80)
def cuts29 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed29 : b29.2.1.sublists.all (checkRoot b29.1 b29.2.2.2 b29.2.2.1 cuts29) = true := by decide +kernel

theorem lower29 : ValidFact b29 := by
  refine certify b29 cuts29 ?_ ?_ ?_ ?_ computed29
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b30 : Fact := (0xf7efdfbf7efdfbf7efdfbf7efdfbf7efffffe03ffffe03fff000000001fff80, [0x3060c183060c183060c183060c18306000000000000003fff00000000000000, 0x408102040810204081020408102040800000003ffffe0000000000000000000, 0x81020408102040810204081020408103ffffe00000000000000000000000000, 0x12244891224489122448912244891224000fe00000fe0000000000000000000, 0x60c183060c183060c183060c183060c007f00000000000000000000001fc000, 0x408102040810204081020408102040bf800003f800003f8000000000000000], 8, 0x3ffffe03ffffe03fff000000001fff80)
def cuts30 : List Fact := [b29]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed30 : b30.2.1.sublists.all (checkRoot b30.1 b30.2.2.2 b30.2.2.1 cuts30) = true := by decide +kernel

theorem lower30 : ValidFact b30 := by
  refine certify b30 cuts30 ?_ ?_ ?_ ?_ computed30
  · intro c hc
    simp only [cuts30, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower29
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b31 : Fact := (0xa952a54a952a54a952a54a952a54a953fff00000000003fff01fff800000000, [0x2040810204081020408102040810204000000000000003fff00000000000000, 0x81020408102040810204081020408103fff0000000000000000000000000000, 0x2040810204081020408102040810204007f0000000000000001fc0000000000, 0x8102040810204081020408102040813f8000000000003f8000000000000000], 6, 0x3fff00000000003fff01fff800000000)
def cuts31 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed31 : b31.2.1.sublists.all (checkRoot b31.1 b31.2.2.2 b31.2.2.1 cuts31) = true := by decide +kernel

theorem lower31 : ValidFact b31 := by
  refine certify b31 cuts31 ?_ ?_ ?_ ?_ computed31
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b32 : Fact := (0xe9d3a74e9d3a74e9d3a74e9d3a74e9d3fff0003fff0003fff01fff800000000, [0x2040810204081020408102040810204000000000000003fff00000000000000, 0x408102040810204081020408102040800000003fff000000000000000000000, 0x81020408102040810204081020408103fff0000000000000000000000000000, 0x60c183060c183060c183060c183060c007f0000000000000001fc0000000000, 0x8102040810204081020408102040813f800003f800003f8000000000000000], 7, 0x3fff0003fff0003fff01fff800000000)
def cuts32 : List Fact := [b31]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed32 : b32.2.1.sublists.all (checkRoot b32.1 b32.2.2.2 b32.2.2.1 cuts32) = true := by decide +kernel

theorem lower32 : ValidFact b32 := by
  refine certify b32 cuts32 ?_ ?_ ?_ ?_ computed32
  · intro c hc
    simp only [cuts32, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower31
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b33 : Fact := (0xb76eddbb76eddbb76eddbb76eddbb76fffffe000000003fff000000001fff80, [0x60c183060c183060c183060c183060c00000000000000000000000001fff80, 0x81020408102040810204081020408103ffffe00000000000000000000000000, 0x12244891224489122448912244891224000fe00000000000000000000000000, 0x2040810204081020408102040810204007f00000000000000000000001fc000, 0x408102040810204081020408102040bf8000000000003f8000000000000000], 7, 0x3ffffe000000003fff000000001fff80)
def cuts33 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed33 : b33.2.1.sublists.all (checkRoot b33.1 b33.2.2.2 b33.2.2.1 cuts33) = true := by decide +kernel

theorem lower33 : ValidFact b33 := by
  refine certify b33 cuts33 ?_ ?_ ?_ ?_ computed33
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b34 : Fact := (0xc58b162c58b162c58b162c58b162c58bfff0003fff0000000000000001fff80, [0x408102040810204081020408102040800000000000000000000000001fff80, 0x81020408102040810204081020408103fff0000000000000000000000000000, 0x4081020408102040810204081020408007f00000000000000000000001fc000, 0x408102040810204081020408102040bf800003f80000000000000000000000], 6, 0x3fff0003fff0000000000000001fff80)
def cuts34 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed34 : b34.2.1.sublists.all (checkRoot b34.1 b34.2.2.2 b34.2.2.1 cuts34) = true := by decide +kernel

theorem lower34 : ValidFact b34 := by
  refine certify b34 cuts34 ?_ ?_ ?_ ?_ computed34
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b35 : Fact := (0xcd9b366cd9b366cd9b366cd9b366cd9bfff0003fff000000001fff8001fff80, [0x408102040810204081020408102040800000000000000000000000001fff80, 0x81020408102040810204081020408100000000000000000001fff800000000, 0x81020408102040810204081020408103fff0000000000000000000000000000, 0x4081020408102040810204081020408007f0000000000000001fc00001fc000, 0xc183060c183060c183060c183060c1bf800003f80000000000000000000000], 7, 0x3fff0003fff000000001fff8001fff80)
def cuts35 : List Fact := [b34]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed35 : b35.2.1.sublists.all (checkRoot b35.1 b35.2.2.2 b35.2.2.1 cuts35) = true := by decide +kernel

theorem lower35 : ValidFact b35 := by
  refine certify b35 cuts35 ?_ ?_ ?_ ?_ computed35
  · intro c hc
    simp only [cuts35, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower34
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b36 : Fact := (0xf3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e407ffe0007ffe0007f000000001fff80, [0x204081020408102040810204081020400000000000000000000000001fff80, 0x3060c183060c183060c183060c1830600000000000000007f00000000000000, 0x40810204081020408102040810204080000000007ffe0000000000000000000, 0x12244891224489122448912244891224000fe00000fe0000000000000000000, 0x60c183060c183060c183060c183060c007f00000000000000000000001fc000], 7, 0x7ffe0007ffe0007f000000001fff80)
def cuts36 : List Fact := [b27]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed36 : b36.2.1.sublists.all (checkRoot b36.1 b36.2.2.2 b36.2.2.1 cuts36) = true := by decide +kernel

theorem lower36 : ValidFact b36 := by
  refine certify b36 cuts36 ?_ ?_ ?_ ?_ computed36
  · intro c hc
    simp only [cuts36, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower27
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b37 : Fact := (0xc3870e1c3870e1c3870e1c3870e1c38407ffe0007ffe00000000000001fff80, [0x40810204081020408102040810204080000000007ffe0000000000000000000, 0x8102040810204081020408102040810007ffe00000000000000000000000000, 0x2040810204081020408102040810204000fe00000fe0000000000000000000, 0x81020408102040810204081020408100000000007f000000000000000003f80], 6, 0x7ffe0007ffe00000000000001fff80)
def cuts37 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed37 : b37.2.1.sublists.all (checkRoot b37.1 b37.2.2.2 b37.2.2.1 cuts37) = true := by decide +kernel

theorem lower37 : ValidFact b37 := by
  refine certify b37 cuts37 ?_ ?_ ?_ ?_ computed37
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b38 : Fact := (0xf3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e407ffe0007ffe0007f000000001fff80, [0x3060c183060c183060c183060c1830600000000000000007f00000000000000, 0x40810204081020408102040810204080000000007ffe0000000000000000000, 0x8102040810204081020408102040810007ffe00000000000000000000000000, 0x12244891224489122448912244891224000fe00000fe0000000000000000000, 0x81020408102040810204081020408100000000007f000007f00000000003f80], 7, 0x7ffe0007ffe0007f000000001fff80)
def cuts38 : List Fact := [b37]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed38 : b38.2.1.sublists.all (checkRoot b38.1 b38.2.2.2 b38.2.2.1 cuts38) = true := by decide +kernel

theorem lower38 : ValidFact b38 := by
  refine certify b38 cuts38 ?_ ?_ ?_ ?_ computed38
  · intro c hc
    simp only [cuts38, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower37
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b39 : Fact := (0xa952a54a952a54a952a54a952a54a953fff00000000003fff01fff800000000, [0x2040810204081020408102040810204000000000000003fff00000000000000, 0x81020408102040810204081020408103fff0000000000000000000000000000, 0x810204081020408102040810204081000000000000000007f0003f800000000, 0x8102040810204081020408102040813f8000000000003f8000000000000000], 6, 0x3fff00000000003fff01fff800000000)
def cuts39 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed39 : b39.2.1.sublists.all (checkRoot b39.1 b39.2.2.2 b39.2.2.1 cuts39) = true := by decide +kernel

theorem lower39 : ValidFact b39 := by
  refine certify b39 cuts39 ?_ ?_ ?_ ?_ computed39
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b40 : Fact := (0xe9d3a74e9d3a74e9d3a74e9d3a74e9d3fff0003fff0003fff01fff800000000, [0x2040810204081020408102040810204000000000000003fff00000000000000, 0x408102040810204081020408102040800000003fff000000000000000000000, 0x81020408102040810204081020408103fff0000000000000000000000000000, 0x81020408102040810204081020408100000000007f000007f0003f800000000, 0x8102040810204081020408102040813f800003f800003f8000000000000000], 7, 0x3fff0003fff0003fff01fff800000000)
def cuts40 : List Fact := [b39]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed40 : b40.2.1.sublists.all (checkRoot b40.1 b40.2.2.2 b40.2.2.1 cuts40) = true := by decide +kernel

theorem lower40 : ValidFact b40 := by
  refine certify b40 cuts40 ?_ ?_ ?_ ?_ computed40
  · intro c hc
    simp only [cuts40, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower39
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b41 : Fact := (0x7efdfbf7efdfbf7efdfbf7efdfbf7efc0000003f80fe03f8001fc07f01fc000, [0x60c183060c183060c183060c183060c00000000000000000000000001fc000, 0x81020408102040810204081020408100000000000000000001fc07f0000000, 0x408102040810204081020408102040800000003f80fe0000000000000000000, 0x122448912244891224489122448912240000000000fe00000000007f0000000, 0xc183060c183060c183060c183060c180000003f800003f8000000000000000], 7, 0x3f80fe03f8001fc07f01fc000)
def cuts41 : List Fact := [b6]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed41 : b41.2.1.sublists.all (checkRoot b41.1 b41.2.2.2 b41.2.2.1 cuts41) = true := by decide +kernel

theorem lower41 : ValidFact b41 := by
  refine certify b41 cuts41 ?_ ?_ ?_ ?_ computed41
  · intro c hc
    simp only [cuts41, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower6
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b42 : Fact := (0x7efdfbf7efdfbf7efdfbf7efdfbf7efc0000003f80fe03f8001fc07f01fc000, [0x60c183060c183060c183060c183060c00000000000000000000000001fc000, 0x81020408102040810204081020408100000000000000000001fc07f0000000, 0x3060c183060c183060c183060c18306000000000000003f8000000000000000, 0x122448912244891224489122448912240000000000fe00000000007f0000000, 0xc183060c183060c183060c183060c180000003f800003f8000000000000000], 7, 0x3f80fe03f8001fc07f01fc000)
def cuts42 : List Fact := [b7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed42 : b42.2.1.sublists.all (checkRoot b42.1 b42.2.2.2 b42.2.2.1 cuts42) = true := by decide +kernel

theorem lower42 : ValidFact b42 := by
  refine certify b42 cuts42 ?_ ?_ ?_ ?_ computed42
  · intro c hc
    simp only [cuts42, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower7
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b43 : Fact := (0xc3870e1c3870e1c3870e1c3870e1c38407ffe0007ffe00000000000001fff80, [0x204081020408102040810204081020400000000000000000000000001fff80, 0x40810204081020408102040810204080000000007ffe0000000000000000000, 0x2040810204081020408102040810204000fe00000fe0000000000000000000, 0x81020408102040810204081020408100000000007f000000000000000003f80], 6, 0x7ffe0007ffe00000000000001fff80)
def cuts43 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed43 : b43.2.1.sublists.all (checkRoot b43.1 b43.2.2.2 b43.2.2.1 cuts43) = true := by decide +kernel

theorem lower43 : ValidFact b43 := by
  refine certify b43 cuts43 ?_ ?_ ?_ ?_ computed43
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b44 : Fact := (0xf7efdfbf7efdfbf7efdfbf7efdfbf7efffffe03ffffe03fff000000001fff80, [0x60c183060c183060c183060c183060c00000000000000000000000001fff80, 0x3060c183060c183060c183060c18306000000000000003fff00000000000000, 0x408102040810204081020408102040800000003ffffe0000000000000000000, 0x12244891224489122448912244891224000fe00000fe0000000000000000000, 0x81020408102040810204081020408100000000007f000007f00000000003f80, 0x408102040810204081020408102040bf800003f800003f8000000000000000], 8, 0x3ffffe03ffffe03fff000000001fff80)
def cuts44 : List Fact := [b43]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed44 : b44.2.1.sublists.all (checkRoot b44.1 b44.2.2.2 b44.2.2.1 cuts44) = true := by decide +kernel

theorem lower44 : ValidFact b44 := by
  refine certify b44 cuts44 ?_ ?_ ?_ ?_ computed44
  · intro c hc
    simp only [cuts44, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower43
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b45 : Fact := (0x7efdfbf7efdfbf7efdfbf7efdfbf7efc0000003f80fe03f8001fc07f01fc000, [0x81020408102040810204081020408100000000000000000001fc07f0000000, 0x3060c183060c183060c183060c18306000000000000003f8000000000000000, 0x408102040810204081020408102040800000003f80fe0000000000000000000, 0x122448912244891224489122448912240000000000fe00000000007f0000000, 0x60c183060c183060c183060c183060c00000000000000000001fc00001fc000], 7, 0x3f80fe03f8001fc07f01fc000)
def cuts45 : List Fact := [b8]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed45 : b45.2.1.sublists.all (checkRoot b45.1 b45.2.2.2 b45.2.2.1 cuts45) = true := by decide +kernel

theorem lower45 : ValidFact b45 := by
  refine certify b45 cuts45 ?_ ?_ ?_ ?_ computed45
  · intro c hc
    simp only [cuts45, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower8
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b46 : Fact := (0x7efdfbf7efdfbf7efdfbf7efdfbf7efc0000003f80fe03f8001fc07f01fc000, [0x60c183060c183060c183060c183060c00000000000000000000000001fc000, 0x3060c183060c183060c183060c18306000000000000003f8000000000000000, 0x408102040810204081020408102040800000003f80fe0000000000000000000, 0x122448912244891224489122448912240000000000fe00000000007f0000000, 0x60c183060c183060c183060c183060c00000000000000000001fc00001fc000], 7, 0x3f80fe03f8001fc07f01fc000)
def cuts46 : List Fact := [b9]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed46 : b46.2.1.sublists.all (checkRoot b46.1 b46.2.2.2 b46.2.2.1 cuts46) = true := by decide +kernel

theorem lower46 : ValidFact b46 := by
  refine certify b46 cuts46 ?_ ?_ ?_ ?_ computed46
  · intro c hc
    simp only [cuts46, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower9
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b47 : Fact := (0x993264c993264c993264c993264c9933f80fe000000003fff0003fff0000000, [0x8102040810204081020408102040810000000000000000000003fff0000000, 0x81020408102040810204081020408103f80fe00000000000000000000000000, 0x10204081020408102040810204081020000fe000000000000000007f0000000, 0x810204081020408102040810204081000000000000000007f0003f800000000], 6, 0x3f80fe000000003fff0003fff0000000)
def cuts47 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed47 : b47.2.1.sublists.all (checkRoot b47.1 b47.2.2.2 b47.2.2.1 cuts47) = true := by decide +kernel

theorem lower47 : ValidFact b47 := by
  refine certify b47 cuts47 ?_ ?_ ?_ ?_ computed47
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b48 : Fact := (0x9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3ff80fe000000003fff0003fff0003f80, [0x60c183060c183060c183060c183060c0000000000000000000000000003f80, 0x8102040810204081020408102040810000000000000000000003fff0000000, 0x81020408102040810204081020408103f80fe00000000000000000000000000, 0x12244891224489122448912244891224000fe000000000000000007f0000000, 0x810204081020408102040810204081000000000000000007f0003f800003f80], 7, 0x3f80fe000000003fff0003fff0003f80)
def cuts48 : List Fact := [b47]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed48 : b48.2.1.sublists.all (checkRoot b48.1 b48.2.2.2 b48.2.2.1 cuts48) = true := by decide +kernel

theorem lower48 : ValidFact b48 := by
  refine certify b48 cuts48 ?_ ?_ ?_ ?_ computed48
  · intro c hc
    simp only [cuts48, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower47
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b49 : Fact := (0xc58b162c58b162c58b162c58b162c58bfff0003fff0000000000000001fff80, [0x408102040810204081020408102040800000000000000000000000001fff80, 0x81020408102040810204081020408103fff0000000000000000000000000000, 0x81020408102040810204081020408100000000007f000000000000000003f80, 0x4081020408102040810204081020408007f00000000000000000000001fc000], 6, 0x3fff0003fff0000000000000001fff80)
def cuts49 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed49 : b49.2.1.sublists.all (checkRoot b49.1 b49.2.2.2 b49.2.2.1 cuts49) = true := by decide +kernel

theorem lower49 : ValidFact b49 := by
  refine certify b49 cuts49 ?_ ?_ ?_ ?_ computed49
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b50 : Fact := (0xcd9b366cd9b366cd9b366cd9b366cd9bfff0003fff000000001fff8001fff80, [0x408102040810204081020408102040800000000000000000000000001fff80, 0x81020408102040810204081020408100000000000000000001fff800000000, 0x81020408102040810204081020408103fff0000000000000000000000000000, 0x81020408102040810204081020408100000000007f00000000003f800003f80, 0x4081020408102040810204081020408007f0000000000000001fc00001fc000], 7, 0x3fff0003fff000000001fff8001fff80)
def cuts50 : List Fact := [b49]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed50 : b50.2.1.sublists.all (checkRoot b50.1 b50.2.2.2 b50.2.2.1 cuts50) = true := by decide +kernel

theorem lower50 : ValidFact b50 := by
  refine certify b50 cuts50 ?_ ?_ ?_ ?_ computed50
  · intro c hc
    simp only [cuts50, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower49
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b51 : Fact := (0x993264c993264c993264c993264c9933f80fe000000003fff0003fff0000000, [0x8102040810204081020408102040810000000000000000000003fff0000000, 0x1020408102040810204081020408102000000000000003fff00000000000000, 0x10204081020408102040810204081020000fe000000000000000007f0000000, 0x810204081020408102040810204081000000000000000007f0003f800000000], 6, 0x3f80fe000000003fff0003fff0000000)
def cuts51 : List Fact := []

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed51 : b51.2.1.sublists.all (checkRoot b51.1 b51.2.2.2 b51.2.2.1 cuts51) = true := by decide +kernel

theorem lower51 : ValidFact b51 := by
  refine certify b51 cuts51 ?_ ?_ ?_ ?_ computed51
  · intro c hc; contradiction
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b52 : Fact := (0xbf7efdfbf7efdfbf7efdfbf7efdfbf7fffffe000000003fff01fffff01fff80, [0x60c183060c183060c183060c183060c00000000000000000000000001fff80, 0x81020408102040810204081020408100000000000000000001fffff0000000, 0x3060c183060c183060c183060c18306000000000000003fff00000000000000, 0x12244891224489122448912244891224000fe000000000000000007f0000000, 0x810204081020408102040810204081000000000000000007f0003f800003f80, 0x2040810204081020408102040810204007f0000000000000001fc00001fc000], 8, 0x3ffffe000000003fff01fffff01fff80)
def cuts52 : List Fact := [b51]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed52 : b52.2.1.sublists.all (checkRoot b52.1 b52.2.2.2 b52.2.2.1 cuts52) = true := by decide +kernel

theorem lower52 : ValidFact b52 := by
  refine certify b52 cuts52 ?_ ?_ ?_ ?_ computed52
  · intro c hc
    simp only [cuts52, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact lower51
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def b53 : Fact := (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, [0x60c183060c183060c183060c183060c00000000000000000000000001fffff, 0x81020408102040810204081020408100000000000000000001ffffffe00000, 0x3060c183060c183060c183060c18306000000000000003ffffe000000000000, 0x408102040810204081020408102040800000003ffffffc00000000000000000, 0x81020408102040810204081020408103ffffffc000000000000000000000000, 0x1fc00001fc000fe00000fe0007f, 0x12244891224489122448912244891224000fe00000fe00000000007f0000000, 0x81020408102040810204081020408100000000007f000007f0003f800003f80, 0x60c183060c183060c183060c183060c007f0000000000000001fc00001fc000, 0xc183060c183060c183060c183060c1bf800003f800003f8000000000000000], 10, 0x3fffffffffffffffffffffffffffffff)
def cuts53 : List Fact := [b12, b13, b14, b15, b16, b17, b18, b19, b21, b22, b24, b26, b28, b30, b32, b33, b35, b36, b38, b40, b41, b42, b44, b45, b46, b48, b50, b52]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem computed53 : b53.2.1.sublists.all (checkRoot b53.1 b53.2.2.2 b53.2.2.1 cuts53) = true := by decide +kernel

theorem lower53 : ValidFact b53 := by
  refine certify b53 cuts53 ?_ ?_ ?_ ?_ computed53
  · intro c hc
    simp only [cuts53, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lower12
    · exact lower13
    · exact lower14
    · exact lower15
    · exact lower16
    · exact lower17
    · exact lower18
    · exact lower19
    · exact lower21
    · exact lower22
    · exact lower24
    · exact lower26
    · exact lower28
    · exact lower30
    · exact lower32
    · exact lower33
    · exact lower35
    · exact lower36
    · exact lower38
    · exact lower40
    · exact lower41
    · exact lower42
    · exact lower44
    · exact lower45
    · exact lower46
    · exact lower48
    · exact lower50
    · exact lower52
  · unfold Masked; decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel

def raw : List (BitVec 252) := [0x60c183060c183060c183060c183060c00000000000000000000000001fffff, 0x81020408102040810204081020408100000000000000000001ffffffe00000, 0x3060c183060c183060c183060c18306000000000000003ffffe000000000000, 0x408102040810204081020408102040800000003ffffffc00000000000000000, 0x81020408102040810204081020408103ffffffc000000000000000000000000, 0x1fc00001fc000fe00000fe0007f, 0x12244891224489122448912244891224000fe00000fe00000000007f0000000, 0x81020408102040810204081020408100000000007f000007f0003f800003f80, 0x60c183060c183060c183060c183060c007f0000000000000001fc00001fc000, 0xc183060c183060c183060c183060c1bf800003f800003f8000000000000000]
def answer : BitVec 252 := 0x3fffffffffffffffffffffffffffffff
def sample (i : Nat) : Nat := if i < 126 then [0, 2, 3, 5, 6, 7, 8, 10, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24].getD (i/7) 0 else [1, 4, 9, 11, 13, 18, 22].getD ((i-126)%7) 0
def row (i : Nat) : Fin 5 := Fin.ofNat 5 (sample i / 5)
def col (i : Nat) : Fin 5 := Fin.ofNat 5 (sample i % 5)
def table (u v : Fin 5) : Bool := Nat.testBit 29087213 (5*u.val+v.val)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ i : Fin 252,
    raw.map (fun w => w.getLsbD i.val) = PEqualNP.Represents.oneEach (row i) (col i) ∧
      answer.getLsbD i.val = table (row i) (col i) := by decide +kernel

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem lowerBound (C : Circuit) (hf : FanInTwo C) (hr : PEqualNP.Represents.Represents table C) :
    11 ≤ C.size := by
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hf
  let final := C.gates.foldl hcsStep raw
  have same : final.getD C.output 0 = answer := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have ⟨s1,s2⟩ := sampleOK ⟨i,hi⟩
    have h := hr (row i) (col i)
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)])
      (PEqualNP.Represents.oneEach (row i) (col i))).getD C.output false = _ at h
    rw [← s1, ← hcsFoldBits raw ⟨i,hi⟩ C.gates hf] at h
    exact (hcsGetDBit final i C.output).trans (h.trans s2.symm)
  have hit : AvailableWord (fullMask 252) (vs ++ raw.map BitVec.toNat) answer.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : final[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb : Lower (fullMask 252) (raw.map BitVec.toNat) answer.toNat 11 := lower53
  simpa only [Circuit.size, len] using lb vs built hit

def witness : Circuit := ⟨[
  ⟨.or, [0,2]⟩, ⟨.and, [6,10]⟩,
  ⟨.or, [0,1]⟩, ⟨.and, [9,12]⟩,
  ⟨.or, [2,3]⟩, ⟨.and, [8,14]⟩,
  ⟨.and, [4,7]⟩, ⟨.or, [11,13]⟩,
  ⟨.or, [15,16]⟩, ⟨.or, [17,18]⟩, ⟨.not, [19]⟩], 20⟩

theorem witnessFan : FanInTwo witness := by simp [FanInTwo, witness]

end PEqualNP.Outside.V_meta_124082__k11

open PEqualNP.Outside.V_meta_124082__k11 in
theorem PEqualNP.Outside.V_meta_124082__k11 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29087213 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29087213 (5 * i.val + j.val)) C →
  11 ≤ C.size)) := by
  refine ⟨⟨witness, witnessFan, ?_, ?_, ?_⟩, fun C hf _ hr => lowerBound C hf hr⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
