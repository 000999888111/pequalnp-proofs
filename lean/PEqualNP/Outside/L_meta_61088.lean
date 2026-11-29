import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.Checker
import PEqualNP.Library.LRAT.PromiseN

namespace PEqualNP.Outside.L_meta_61088

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w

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

def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

theorem buildsMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Nat} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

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

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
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

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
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

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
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

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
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

theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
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

theorem extractWordLive {roots values : List Nat}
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

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem liveAgrees {i j k t : Nat} {S : Finset Nat}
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

variable {rows : Nat}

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

theorem availableB_spec {mask : Nat} {bank : List Nat} {v : Nat} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem lowerRelabelMasked (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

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

theorem liveDirected {mask goal : Nat} {k : Nat} {S : Finset Nat}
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

namespace PackedRect

end PackedRect

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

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

theorem promiseLower {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : Lower (fullMask (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hp
      · simp at hj
      · exact hp
    let u : Fin n := ⟨j / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let v : Fin m := ⟨j % m, Nat.mod_lt j hm⟩
    have hjEq : m * u.val + v.val = j := Nat.div_add_mod j m
    have hbank := hRaw u v
    have hfg := hGoal u v
    have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
    have hevj := hrep u v
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
    rw [hjEq] at hbank hfg
    rw [← hbank, ← hbits] at hevj
    rw [hfg, ← hevj, ← hcsGetDBit]
  have av : AvailableWord (fullMask (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega

def lcGoal (n : Nat) : Nat := (1 <<< n) - 1

def lcMask (n : Nat) : Nat := (1 <<< (2*n)) - 1

def lcSep (n t a : Nat) : Nat :=
  if t = 0 then a &&& ((a >>> n) ^^^ lcGoal n) &&& lcGoal n
  else (a ^^^ (a >>> n)) &&& lcGoal n

def lcCov (n t : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => lcSep n t a ||| lcCov n t as

def lcFresh (n : Nat) (ws : List Nat) (z : Nat) : Bool :=
  z != 0 && z != lcMask n && !ws.contains z

def lcUnary (n : Nat) (ws : List Nat) (a : Nat) (check : List Nat → Bool) : Bool :=
  let z := a ^^^ lcMask n
  lcFresh n ws z && (check (z :: ws.erase a) || check (z :: ws))

def lcBin (n : Nat) (ws : List Nat) (a b z : Nat) (check : List Nat → Bool) : Bool :=
  lcFresh n ws z &&
    (let rs := (ws.erase a).erase b
     check (z :: rs) || check (z :: a :: rs) || check (z :: b :: rs) || check (z :: ws))

def lcPin0 : Nat := ((((((((0x40010004001000 <<< 60) ||| 0x400100040010004) <<< 60) ||| 0x1000400000000) <<< 60) ||| 0x0) <<< 60) ||| 0xffffffffffffff)
def lcPin1 : Nat := ((((((((0x7801e007801e007 <<< 60) ||| 0x801e007801e0078) <<< 60) ||| 0x1e007800000000) <<< 60) ||| 0x3ff) <<< 60) ||| 0xf00000000000000)
def lcPin2 : Nat := ((((((((((0x1 <<< 60) ||| 0x800600180060018) <<< 60) ||| 0x6001800600180) <<< 60) ||| 0x60018000000000) <<< 60) ||| 0xffffffffffc00) <<< 60) ||| 0x0)
def lcPin3 : Nat := ((((((((((0x1e <<< 60) ||| 0x7801e007801e0) <<< 60) ||| 0x7801e007801e00) <<< 60) ||| 0x7801e000000003f) <<< 60) ||| 0xff0000000000000) <<< 60) ||| 0x0)
def lcPin4 : Nat := ((((((((((0xe0 <<< 60) ||| 0x3800e003800e00) <<< 60) ||| 0x3800e003800e003) <<< 60) ||| 0x800e003ffffffc0) <<< 60) ||| 0x0) <<< 60) ||| 0x0)
def lcPin5 : Nat := ((((((((((0x2 <<< 60) ||| 0x80820208082020) <<< 60) ||| 0x808202080820208) <<< 60) ||| 0x820208000fffc0) <<< 60) ||| 0xfffc00) <<< 60) ||| 0x3fff)
def lcPin6 : Nat := ((((((((((0x4 <<< 60) ||| 0x841210484121048) <<< 60) ||| 0x412104841210484) <<< 60) ||| 0x1210487fff00000) <<< 60) ||| 0x3ff) <<< 60) ||| 0xf00000000000000)
def lcPin7 : Nat := ((((((((((0x28 <<< 60) ||| 0x10a042810a04281) <<< 60) ||| 0xa042810a042810) <<< 60) ||| 0xa04281000000000) <<< 60) ||| 0x3fff000000) <<< 60) ||| 0xfffc000)
def lcPin8 : Nat := ((((((((((0x50 <<< 60) ||| 0x214085021408502) <<< 60) ||| 0x140850214085021) <<< 60) ||| 0x408502000000000) <<< 60) ||| 0xfffc000000000) <<< 60) ||| 0x3fff0000000)
def lcPin9 : Nat := ((((((((((0x81 <<< 60) ||| 0x420508142050814) <<< 60) ||| 0x205081420508142) <<< 60) ||| 0x5081400000003f) <<< 60) ||| 0xff0000000000000) <<< 60) ||| 0xfffc0000000000)

def lcPins : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcGoal_bit (n i : Nat) : (lcGoal n).testBit i = decide (i < n) := by
  simp [lcGoal, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcMask_bit (n i : Nat) : (lcMask n).testBit i = decide (i < 2 * n) := by
  simp [lcMask, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcCov_bit (n t i : Nat) (ws : List Nat) :
    (lcCov n t ws).testBit i = true ↔ ∃ a ∈ ws, (lcSep n t a).testBit i = true := by
  induction ws with
  | nil => simp [lcCov]
  | cons a as ih =>
    simp [lcCov, Nat.testBit_or, ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcCov_live {n k t : Nat} {ws : List Nat}
    (live : LiveWord (lcMask n) (lcGoal n) k t ws.toFinset) :
    lcCov n t ws = lcGoal n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lcGoal_bit]
  by_cases hi : i < n
  · simp only [hi, decide_true]
    apply (lcCov_bit n t i ws).mpr
    have pos : (lcGoal n).testBit i = true := by simp [lcGoal_bit, hi]
    have neg : (lcGoal n).testBit (n + i) = false := by
      simp only [lcGoal_bit, decide_eq_false_iff_not]
      omega
    by_cases ht : t = 0
    · subst t
      obtain ⟨w, hw, pa, na⟩ := liveDirected live pos neg
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      simp [lcSep, lcGoal_bit, hi, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, pa, na]
    · have ma : AgreesAt i (n + i) (lcMask n) := by
        simp only [AgreesAt, lcMask_bit]
        have i1 : i < 2*n := by omega
        have i2 : n+i < 2*n := by omega
        simp [i1, i2]
      have sep : ∃ w ∈ ws.toFinset, ¬ AgreesAt i (n+i) w := by
        by_contra! none
        have ba := liveAgrees live ma none
        exact Bool.noConfusion (pos.symm.trans (ba.trans neg))
      obtain ⟨w, hw, diff⟩ := sep
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      unfold AgreesAt at diff
      simp only [lcSep, ht, ite_false, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
        lcGoal_bit, hi, decide_true, Bool.and_true]
      cases h : w.testBit i <;> cases g : w.testBit (n+i) <;> simp_all
  · simp only [hi, decide_false]
    cases hb : (lcCov n t ws).testBit i with
    | false => rfl
    | true =>
      obtain ⟨a, _, ha⟩ := (lcCov_bit n t i ws).mp hb
      by_cases ht : t = 0 <;> simp [lcSep, ht, Nat.testBit_and, lcGoal_bit, hi] at ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcFresh_of {n z : Nat} {ws : List Nat} (p : properWord (lcMask n) z) (h : z ∉ ws) :
    lcFresh n ws z = true := by
  simp [lcFresh, p.1, p.2, h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUnary_pos {n : Nat} {ws : List Nat} {a : Nat} {U : Finset Nat}
    {check : List Nat → Bool} (nd : ws.Nodup) (eq : ws.toFinset = insert a U)
    (fresh : lcFresh n ws (a ^^^ lcMask n) = true)
    (hz : a ^^^ lcMask n ∉ ws)
    (cont : ∀ v : List Nat, v.Nodup → v.toFinset = insert (a ^^^ lcMask n) U → check v = true) :
    lcUnary n ws a check = true := by
  let r := keepWord (decide (a ∈ U)) a ws
  have rs : r.toFinset = U := keepSet nd eq
  have nz : a ^^^ lcMask n ∉ r := fun h => hz (keepSubset _ _ _ _ h)
  have ok := cont ((a ^^^ lcMask n) :: r) (List.nodup_cons.mpr ⟨nz, keepNodup nd _ _⟩)
    (by simp [rs])
  by_cases h : a ∈ U <;> simp [lcUnary, fresh, r, keepWord, h] at ok ⊢ <;> simp [ok]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBin_pos {n : Nat} {ws : List Nat} {a b z : Nat} {U : Finset Nat}
    {check : List Nat → Bool} (nd : ws.Nodup) (_ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U))
    (fresh : lcFresh n ws z = true) (hz : z ∉ ws)
    (cont : ∀ v : List Nat, v.Nodup → v.toFinset = insert z U → check v = true) :
    lcBin n ws a b z check = true := by
  let r := (ws.erase a).erase b
  have rn : r.Nodup := (nd.erase a).erase b
  have ar : a ∉ r := fun h => (List.Nodup.not_mem_erase nd) (List.mem_of_mem_erase h)
  have br : b ∉ r := List.Nodup.not_mem_erase (nd.erase a)
  have zr : z ∉ r := fun h => hz (List.mem_of_mem_erase (List.mem_of_mem_erase h))
  have za : z ≠ a := by
    intro h
    subst z
    exact hz (List.mem_toFinset.mp (by rw [eq]; simp))
  have zb : z ≠ b := by
    intro h
    subst z
    exact hz (List.mem_toFinset.mp (by rw [eq]; simp))
  have rs : r.toFinset = (U.erase a).erase b := by
    dsimp [r]
    rw [eraseWordSet (nd.erase a), eraseWordSet nd, eq]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert]
    tauto
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
  · have ok := cont (z :: ws) (List.nodup_cons.mpr ⟨hz, nd⟩) (by simp [eq, ha, hb])
    simp [lcBin, fresh, ok]
  · have ok := cont (z :: a :: r) (by simp [List.nodup_cons, za, zr, ar, rn]) (by
      simp only [List.toFinset_cons, rs]
      rw [Finset.erase_eq_of_notMem (fun h => hb (Finset.mem_of_mem_erase h)), Finset.insert_erase ha])
    simp [lcBin, fresh, r] at ok ⊢
    simp [ok]
  · have ok := cont (z :: b :: r) (by simp [List.nodup_cons, zb, zr, br, rn]) (by
      simp [rs, Finset.erase_eq_of_notMem ha, Finset.insert_erase hb])
    simp [lcBin, fresh, r] at ok ⊢
    simp [ok]
  · have ok := cont (z :: r) (List.nodup_cons.mpr ⟨zr,rn⟩) (by
      simp [rs, Finset.erase_eq_of_notMem ha, Finset.erase_eq_of_notMem hb])
    simp [lcBin, fresh, r] at ok ⊢
    simp [ok]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBinary_moves {n : Nat} {ws : List Nat} {a b : Nat} {U : Finset Nat} {d : Bool}
    {check : List Nat → Bool} (nd : ws.Nodup) (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U))
    (p : properWord (lcMask n) (binWord d a b)) (newWord : binWord d a b ∉ ws.toFinset)
    (cont : ∀ v : List Nat, v.Nodup → v.toFinset = insert (binWord d a b) U → check v = true) :
    (ws.any fun x => ws.any fun y => decide (x < y) &&
      (lcBin n ws x y (x &&& y) check || lcBin n ws x y (x ||| y) check)) = true := by
  have one : ∀ (x y : Nat), x < y → ws.toFinset = insert x (insert y U) →
      binWord d x y = binWord d a b →
      (ws.any fun a => ws.any fun b => decide (a < b) &&
        (lcBin n ws a b (a &&& b) check || lcBin n ws a b (a ||| b) check)) = true := by
    intro x y hxy he hz
    have xm : x ∈ ws := List.mem_toFinset.mp (by rw [he]; simp)
    have ym : y ∈ ws := List.mem_toFinset.mp (by rw [he]; simp)
    apply List.any_eq_true.mpr
    refine ⟨x, xm, List.any_eq_true.mpr ⟨y, ym, ?_⟩⟩
    have fresh : binWord d x y ∉ ws := fun h => newWord (hz ▸ List.mem_toFinset.mpr h)
    have pf : properWord (lcMask n) (binWord d x y) := hz ▸ p
    have ok := lcBin_pos (check := check) nd (Nat.ne_of_lt hxy) he (lcFresh_of pf fresh)
      fresh (by simpa [hz] using cont)
    cases d <;> simp_all [binWord]
  rcases lt_or_gt_of_ne ab with lt | gt
  · exact one a b lt eq rfl
  · exact one b a gt (eq.trans (by rw [Finset.insert_comm])) (binWord_comm d b a)

def lcForce {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun q _ => cont (q+1)) word

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcForceEq {α : Type} (word : Nat) (cont : Nat → α) :
    lcForce word cont = cont word := by cases word <;> rfl

def lcFastUn (n t spare : Nat) (ws : List Nat) (a : Nat) (check : List Nat → Bool) : Bool :=
  lcForce (a ^^^ lcMask n) fun z =>
    lcFresh n ws z &&
      (z == lcGoal n ||
       (let rs := ws.erase a
        let full := lcGoal n
        let t' := t-1
        lcForce (lcCov n t' rs ||| lcSep n t' z) fun cover =>
          ((cover == full) && check (z :: rs)) ||
          ((decide (1 ≤ spare)) && ((cover ||| lcSep n t' a) == full) && check (z :: ws))))

def lcFastBin (n t spare : Nat) (ws rs : List Nat) (base a b z : Nat)
    (check : List Nat → Bool) : Bool :=
  lcForce z fun z =>
    lcFresh n ws z &&
     (z == lcGoal n ||
      lcForce (base ||| lcSep n t z) fun cover =>
       let full := lcGoal n
       ((cover == full) && check (z :: rs)) ||
       ((decide (1 ≤ spare)) &&
        ((((cover ||| lcSep n t a) == full) && check (z :: a :: rs)) ||
         (((cover ||| lcSep n t b) == full) && check (z :: b :: rs)))) ||
       ((decide (2 ≤ spare)) && check (z :: ws)))

def lcNegSep (n a : Nat) : Nat :=
  (a >>> n) &&& (lcGoal n ^^^ a) &&& lcGoal n

def lcUnate (n : Nat) (ws : List Nat) : Bool :=
  ws.all fun a =>
    let needed := lcCov n 1 (ws.erase a) ^^^ lcGoal n
    ((needed &&& lcSep n 0 a) == 0) || ((needed &&& lcNegSep n a) == 0)

def lcPolCover (mask goal : Nat) (S : Finset Nat) : Prop :=
  ∃ pol : Nat → Bool, ∀ i j : Nat, mask.testBit i = true → mask.testBit j = true →
    goal.testBit i = true → goal.testBit j = false →
    ∃ w ∈ S, w.testBit i = pol w ∧ w.testBit j = !(pol w)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBinOrient (d sign : Bool) (a b i j : Nat)
    (hi : (binWord d a b).testBit i = sign) (hj : (binWord d a b).testBit j = !sign) :
    (a.testBit i = sign ∧ a.testBit j = !sign) ∨
    (b.testBit i = sign ∧ b.testBit j = !sign) := by
  cases d <;> cases sign <;> cases ai : a.testBit i <;> cases aj : a.testBit j <;>
    cases bi : b.testBit i <;> cases bj : b.testBit j <;>
    simp_all [binWord, Nat.testBit_and, Nat.testBit_or]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcFlipOrient {mask a i : Nat} {s : Bool} (hm : mask.testBit i = true)
    (h : (mask ^^^ a).testBit i = s) : a.testBit i = !s := by
  cases s <;> cases ha : a.testBit i <;> simp_all [Nat.testBit_xor]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUnateTight {mask goal k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) : S.card + t = k + 1 → lcPolCover mask goal S := by
  induction live using LiveWord.ind with
  | stop hp =>
    intro _
    exact ⟨fun _ => true, fun i j _ _ h1 h2 => ⟨goal, by simp, h1, h2⟩⟩
  | @unary k t U a ha fresh tail ih =>
    intro tight
    have vu : mask ^^^ a ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
    have sz := (liveWordSize tail).2
    rw [Finset.card_insert_of_notMem vu] at sz
    have au : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      omega
    rw [Finset.card_insert_of_notMem au] at tight
    obtain ⟨pol, covers⟩ := ih (by rw [Finset.card_insert_of_notMem vu]; omega)
    refine ⟨fun w => if w = a then !(pol (mask ^^^ a)) else pol w, ?_⟩
    intro i j mi mj gi gj
    obtain ⟨w, hw, hi, hj⟩ := covers i j mi mj gi gj
    rcases Finset.mem_insert.mp hw with rfl | hu
    · exact ⟨a, Finset.mem_insert_self a U, by simpa using lcFlipOrient mi hi,
        by simpa using lcFlipOrient mj hj⟩
    · have wa : w ≠ a := fun h => au (h ▸ hu)
      exact ⟨w, Finset.mem_insert_of_mem hu, by simpa [wa] using hi, by simpa [wa] using hj⟩
  | @binary k t U a b d ha hb hab fresh tail ih =>
    intro tight
    have vu : binWord d a b ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have sz := (liveWordSize tail).2
    rw [Finset.card_insert_of_notMem vu] at sz
    have au : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      have := Finset.card_insert_le b U
      omega
    have bu : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    have abu : a ∉ insert b U := by simp [hab, au]
    rw [Finset.card_insert_of_notMem abu, Finset.card_insert_of_notMem bu] at tight
    obtain ⟨pol, covers⟩ := ih (by rw [Finset.card_insert_of_notMem vu]; omega)
    refine ⟨fun w => if w = a ∨ w = b then pol (binWord d a b) else pol w, ?_⟩
    intro i j mi mj gi gj
    obtain ⟨w, hw, hi, hj⟩ := covers i j mi mj gi gj
    rcases Finset.mem_insert.mp hw with rfl | hu
    · rcases lcBinOrient d _ a b i j hi hj with ⟨ai, aj⟩ | ⟨bi, bj⟩
      · exact ⟨a, by simp, by simpa using ai, by simpa using aj⟩
      · exact ⟨b, by simp, by simpa using bi, by simpa using bj⟩
    · have wa : w ≠ a := fun h => au (h ▸ hu)
      have wb : w ≠ b := fun h => bu (h ▸ hu)
      exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),
        by simpa [wa, wb] using hi, by simpa [wa, wb] using hj⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcTightOne {n : Nat} {ws : List Nat} {pol : Nat → Bool}
    (covers : ∀ i j : Nat, (lcMask n).testBit i = true → (lcMask n).testBit j = true →
      (lcGoal n).testBit i = true → (lcGoal n).testBit j = false →
      ∃ w ∈ ws.toFinset, w.testBit i = pol w ∧ w.testBit j = !(pol w))
    {a i : Nat} (hi : i < n) (other : (lcCov n 1 (ws.erase a)).testBit i = false) :
    a.testBit i = pol a ∧ a.testBit (n+i) = !(pol a) := by
  have pi : i < 2*n := by omega
  have pj : n+i < 2*n := by omega
  have gj : ¬ n+i < n := by omega
  obtain ⟨w, hw, wp, wn⟩ := covers i (n+i) (by simp [lcMask_bit, pi])
    (by simp [lcMask_bit, pj]) (by simp [lcGoal_bit, hi]) (by simp [lcGoal_bit, gj])
  by_cases wa : w = a
  · exact wa ▸ And.intro wp wn
  · have mem : w ∈ ws.erase a := (List.mem_erase_of_ne wa).mpr (List.mem_toFinset.mp hw)
    have sep : (lcSep n 1 w).testBit i = true := by
      cases hp : pol w <;>
        simp [lcSep, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor, lcGoal_bit, hi, wp, wn, hp]
    have cv := (lcCov_bit n 1 i (ws.erase a)).mpr ⟨w, mem, sep⟩
    simp [other] at cv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUnateSound {n k t : Nat} {ws : List Nat} (nd : ws.Nodup)
    (live : LiveWord (lcMask n) (lcGoal n) k t ws.toFinset)
    (tight : ws.length + t = k + 1) : lcUnate n ws = true := by
  obtain ⟨pol, covers⟩ := lcUnateTight live (by simpa [List.toFinset_card_of_nodup nd] using tight)
  unfold lcUnate
  apply List.all_eq_true.mpr
  intro a ha
  let cv := lcCov n 1 (ws.erase a)
  change ((cv ^^^ lcGoal n) &&& lcSep n 0 a == 0 || (cv ^^^ lcGoal n) &&& lcNegSep n a == 0) = true
  cases pa : pol a with
  | false =>
    have eq : (cv ^^^ lcGoal n) &&& lcSep n 0 a = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < n
      · cases hcv : cv.testBit i with
        | true => simp [Nat.testBit_and, Nat.testBit_xor, lcGoal_bit, hi, hcv]
        | false =>
          have ⟨ai, aj⟩ := lcTightOne covers hi (show (lcCov n 1 (ws.erase a)).testBit i = false from hcv)
          simp [lcSep, Nat.testBit_and, ai, pa]
      · simp [lcSep, Nat.testBit_and, lcGoal_bit, hi]
    simp [eq]
  | true =>
    have eq : (cv ^^^ lcGoal n) &&& lcNegSep n a = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < n
      · cases hcv : cv.testBit i with
        | true => simp [Nat.testBit_and, Nat.testBit_xor, lcGoal_bit, hi, hcv]
        | false =>
          have ⟨ai, aj⟩ := lcTightOne covers hi (show (lcCov n 1 (ws.erase a)).testBit i = false from hcv)
          simp [lcNegSep, Nat.testBit_and, Nat.testBit_shiftRight, aj, pa]
      · simp [lcNegSep, Nat.testBit_and, lcGoal_bit, hi]
    simp [eq]

def lcUSearch (n : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, ws => ws.contains (lcGoal n)
  | k + 1, t, ws =>
    ws.contains (lcGoal n) ||
      (decide (ws.length + t ≤ k + 2) && decide (t ≤ k + 1) &&
       (lcCov n t ws == lcGoal n) &&
       (decide (t = 0 ∨ ws.length+t ≠ k+2) || lcUnate n ws) &&
       ((decide (0 < t) && ws.any (fun a => lcUnary n ws a (lcUSearch n k (t-1)))) ||
        ws.any (fun a => ws.any (fun b =>
          decide (a < b) &&
           (lcBin n ws a b (a &&& b) (lcUSearch n k t) ||
            lcBin n ws a b (a ||| b) (lcUSearch n k t))))))

def lcUFast (n : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, ws => ws.contains (lcGoal n)
  | k+1, t, ws =>
    ws.contains (lcGoal n) ||
    (decide (ws.length+t ≤ k+2) && decide (t ≤ k+1) && (lcCov n t ws == lcGoal n) &&
     (decide (t = 0 ∨ ws.length+t ≠ k+2) || lcUnate n ws) &&
     (let spare := k+2-(ws.length+t)
      ((decide (0 < t) && ws.any (fun a => lcFastUn n t spare ws a (lcUFast n k (t-1)))) ||
       ws.any (fun a => ws.any (fun b =>
        decide (a<b) &&
          (let rs := (ws.erase a).erase b
           lcForce (lcCov n t rs) fun base =>
            lcFastBin n t spare ws rs base a b (a &&& b) (lcUFast n k t) ||
            lcFastBin n t spare ws rs base a b (a ||| b) (lcUFast n k t)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUSearchSound {n fuel k t : Nat} {ws : List Nat} (nd : ws.Nodup)
    (live : LiveWord (lcMask n) (lcGoal n) k t ws.toFinset) (cap : k ≤ fuel) :
    lcUSearch n fuel t ws = true := by
  induction fuel generalizing k t ws with
  | zero =>
    have eqk : k = 0 := by omega
    subst k
    obtain ⟨_, h, _⟩ := live
    have member : lcGoal n ∈ ws := List.mem_toFinset.mp (by rw [h]; simp)
    simp [lcUSearch, member]
  | succ fuel ih =>
    rw [lcUSearch]
    by_cases fin : lcGoal n ∈ ws
    · simp [fin]
    have size := liveWordSize live
    have card : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    have len : ws.length + t ≤ fuel + 2 := by omega
    have nt : t ≤ fuel + 1 := by omega
    have cv := lcCov_live live
    have un : (decide (t = 0 ∨ ws.length+t ≠ fuel+2) || lcUnate n ws) = true := by
      by_cases tight : ws.length+t = fuel+2
      · have eqk : k = fuel+1 := by omega
        simp [lcUnateSound nd live (by omega)]
      · simp [tight]
    have absent : ws.contains (lcGoal n) = false := by simpa using fin
    simp only [absent, Bool.false_or, len, nt, decide_true,
      cv, beq_self_eq_true, un, Bool.true_and]
    cases k with
    | zero =>
      obtain ⟨_, h, _⟩ := live
      exact (fin (List.mem_toFinset.mp (by rw [h]; simp))).elim
    | succ k =>
      rcases live with ⟨u,U,a,rt,eq,_,fresh,tail⟩ | ⟨U,a,b,d,eq,_,_,ab,fresh,tail⟩
      · subst t
        have member : a ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
        have newWord : a ^^^ lcMask n ∉ ws := by
          intro h
          apply fresh
          rw [← eq, Nat.xor_comm]
          exact List.mem_toFinset.mpr h
        have proper : properWord (lcMask n) (a ^^^ lcMask n) := by
          rw [Nat.xor_comm]
          exact liveWordProper tail _ (Finset.mem_insert_self ..)
        have ok := lcUnary_pos (n := n) (ws := ws) (check := lcUSearch n fuel (u+1-1))
          nd eq (lcFresh_of proper newWord) newWord (by
            intro v vn ve
            apply ih vn (k := k) _ (by omega)
            simpa [ve, Nat.xor_comm a (lcMask n)] using tail)
        have ex : (ws.any fun a => lcUnary n ws a (lcUSearch n fuel (u+1-1))) = true :=
          List.any_eq_true.mpr ⟨a, member, ok⟩
        rw [ex]
        simp
      · have p := liveWordProper tail _ (Finset.mem_insert_self ..)
        have fm : binWord d a b ∉ ws.toFinset := eq ▸ fresh
        have ok := lcBinary_moves (check := lcUSearch n fuel t) nd ab eq p fm (by
          intro v vn ve
          apply ih vn (k := k) _ (by omega)
          simpa [ve] using tail)
        simp [ok]

private theorem lcUDemand {n k t : Nat} {ws : List Nat} (hs : lcUSearch n k t ws = true)
    (no : lcGoal n ∉ ws) : ws.length+t ≤ k+1 ∧ lcCov n t ws = lcGoal n := by
  cases k with
  | zero => simp [lcUSearch, no] at hs
  | succ k =>
    simp only [lcUSearch, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hs
    rcases hs with goal | ⟨⟨⟨⟨size, ht⟩, cov⟩, _⟩, _⟩
    · contradiction
    · exact ⟨size, cov⟩

private theorem lcUCovErase {n t a : Nat} {ws : List Nat} (mem : a ∈ ws) :
    lcCov n t ws = lcSep n t a ||| lcCov n t (ws.erase a) := by
  induction ws with
  | nil => simp at mem
  | cons x xs ih =>
    by_cases e : x = a
    · subst x; simp [lcCov]
    · have am : a ∈ xs := (List.mem_cons.mp mem).resolve_left (Ne.symm e)
      simp [lcCov, List.erase_cons_tail, e, ih am, Nat.or_left_comm, Nat.or_assoc, Nat.or_comm]

private theorem lcUAbsentCons {x z : Nat} {ws : List Nat} (h : x ≠ z ∧ x ∉ ws) : x ∉ z :: ws := by
  simpa only [List.mem_cons, not_or] using h

private theorem lcUFastUnSound {n k t a : Nat} {ws : List Nat} (am : a ∈ ws)
    (no : lcGoal n ∉ ws) (ht : 0 < t)
    (ih : ∀ {t : Nat} {s : List Nat}, lcUSearch n k t s = true → lcUFast n k t s = true)
    (hs : lcUnary n ws a (lcUSearch n k (t-1)) = true) :
    lcFastUn n t (k+2-(ws.length+t)) ws a (lcUFast n k (t-1)) = true := by
  let z := a ^^^ lcMask n
  change (lcFresh n ws z && (lcUSearch n k (t-1) (z :: ws.erase a) || lcUSearch n k (t-1) (z :: ws))) = true at hs
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
  obtain ⟨fresh, move⟩ := hs
  simp only [lcFastUn, lcForceEq, ← show z = a ^^^ lcMask n from rfl, fresh, Bool.true_and,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  by_cases eq : z = lcGoal n
  · exact Or.inl eq
  right
  have noZ := Ne.symm eq
  have noR : lcGoal n ∉ ws.erase a := fun h => no (List.mem_of_mem_erase h)
  rcases move with drop | keep
  · left
    obtain ⟨_, cov⟩ := lcUDemand drop (by apply lcUAbsentCons; exact ⟨noZ,noR⟩)
    exact ⟨(Nat.or_comm ..).trans cov, ih drop⟩
  · right
    obtain ⟨size,cov⟩ := lcUDemand keep (by apply lcUAbsentCons; exact ⟨noZ,no⟩)
    simp only [List.length_cons] at size
    refine ⟨⟨by omega, ?_⟩, ih keep⟩
    rw [lcCov, lcUCovErase am] at cov
    simpa only [Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using cov

private theorem lcUFastBinSound {n k t a b z : Nat} {ws : List Nat} (am : a ∈ ws) (bm : b ∈ ws)
    (ab : a < b) (no : lcGoal n ∉ ws)
    (ih : ∀ {t : Nat} {s : List Nat}, lcUSearch n k t s = true → lcUFast n k t s = true)
    (hs : lcBin n ws a b z (lcUSearch n k t) = true) :
    lcFastBin n t (k+2-(ws.length+t)) ws ((ws.erase a).erase b)
      (lcCov n t ((ws.erase a).erase b)) a b z (lcUFast n k t) = true := by
  let rs := (ws.erase a).erase b
  change (lcFresh n ws z && (lcUSearch n k t (z::rs) || lcUSearch n k t (z::a::rs) ||
    lcUSearch n k t (z::b::rs) || lcUSearch n k t (z::ws))) = true at hs
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
  obtain ⟨fresh, move⟩ := hs
  simp only [lcFastBin, lcForceEq, fresh, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  by_cases eq : z = lcGoal n
  · exact Or.inl eq
  right
  have noZ := Ne.symm eq
  have noR : lcGoal n ∉ rs := fun h => no (List.mem_of_mem_erase (List.mem_of_mem_erase h))
  have br := (List.mem_erase_of_ne (Nat.ne_of_gt ab)).mpr bm
  have al := List.length_erase_of_mem am
  have bl : rs.length = (ws.erase a).length-1 := List.length_erase_of_mem br
  rcases move with ((drop | keepA) | keepB) | both
  · left; left
    obtain ⟨_, cov⟩ := lcUDemand drop (lcUAbsentCons ⟨noZ,noR⟩)
    exact ⟨(Nat.or_comm ..).trans cov, ih drop⟩
  · left; right
    have noA : lcGoal n ≠ a := fun e => no (e ▸ am)
    obtain ⟨size,cov⟩ := lcUDemand keepA (lcUAbsentCons ⟨noZ,lcUAbsentCons ⟨noA,noR⟩⟩)
    simp only [List.length_cons] at size
    refine ⟨by omega, Or.inl ⟨?_, ih keepA⟩⟩
    simpa only [lcCov, rs, Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using cov
  · left; right
    have noB : lcGoal n ≠ b := fun e => no (e ▸ bm)
    obtain ⟨size,cov⟩ := lcUDemand keepB (lcUAbsentCons ⟨noZ,lcUAbsentCons ⟨noB,noR⟩⟩)
    simp only [List.length_cons] at size
    refine ⟨by omega, Or.inr ⟨?_, ih keepB⟩⟩
    simpa only [lcCov, rs, Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using cov
  · right
    obtain ⟨size,_⟩ := lcUDemand both (lcUAbsentCons ⟨noZ,no⟩)
    simp only [List.length_cons] at size
    exact ⟨by omega, ih both⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUSearchToUFast {n k t : Nat} {ws : List Nat} (h : lcUSearch n k t ws = true) :
    lcUFast n k t ws = true := by
  induction k generalizing t ws with
  | zero => exact h
  | succ k ih =>
    simp only [lcUSearch, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, List.any_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h
    simp only [lcUFast, lcForceEq, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true,
      List.any_eq_true, decide_eq_true_eq, beq_iff_eq]
    by_cases hit : lcGoal n ∈ ws
    · exact Or.inl hit
    obtain ⟨pre, (⟨ht,a,am,un⟩ | ⟨a,am,b,bm,ab,bin⟩)⟩ := h.resolve_left hit
    · exact Or.inr ⟨pre, Or.inl ⟨ht,a,am,lcUFastUnSound am hit ht ih un⟩⟩
    · refine Or.inr ⟨pre, Or.inr ⟨a,am,b,bm,ab,?_⟩⟩
      exact bin.imp (lcUFastBinSound am bm ab hit ih) (lcUFastBinSound am bm ab hit ih)

def lcUAtom (n k t : Nat) (ws : List Nat) (a : Nat) : Bool :=
  let spare := k+2-(ws.length+t)
  (decide (0 < t) && lcFastUn n t spare ws a (lcUFast n k (t-1))) ||
  ws.any (fun b => decide (a<b) &&
    (let rs := (ws.erase a).erase b
     lcForce (lcCov n t rs) fun base =>
       lcFastBin n t spare ws rs base a b (a &&& b) (lcUFast n k t) ||
       lcFastBin n t spare ws rs base a b (a ||| b) (lcUFast n k t)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUFront {n k t : Nat} {ws : List Nat}
    (absent : ws.contains (lcGoal n) = false)
    (atoms : ∀ a ∈ ws, lcUAtom n k t ws a = false) :
    lcUFast n (k+1) t ws = false := by
  apply Bool.eq_false_iff.mpr
  intro hx
  rw [lcUFast] at hx
  simp only [absent, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hx
  rcases hx.2 with branch | branch
  · obtain ⟨ht, ha⟩ := branch
    obtain ⟨a, mem, pos⟩ := List.any_eq_true.mp ha
    have bad := atoms a mem
    simp [lcUAtom, ht, pos] at bad
  · obtain ⟨a, mem, pos⟩ := List.any_eq_true.mp branch
    have bad := atoms a mem
    simp [lcUAtom, pos] at bad

def lcStock495 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin5, lcPin6, lcPin7, lcPin8]
def lcStock503 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8]
def lcStock507 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8]
def lcStock509 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8]
def lcStock510 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8]
def lcStock511 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8]
def lcStock623 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin5, lcPin6, lcPin9]
def lcStock631 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin5, lcPin6, lcPin9]
def lcStock635 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin6, lcPin9]
def lcStock637 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin9]
def lcStock638 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin9]
def lcStock639 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin9]
def lcStock751 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin5, lcPin6, lcPin7, lcPin9]
def lcStock759 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin5, lcPin6, lcPin7, lcPin9]
def lcStock763 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin9]
def lcStock765 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin9]
def lcStock766 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin9]
def lcStock767 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin9]
def lcStock879 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin5, lcPin6, lcPin8, lcPin9]
def lcStock887 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin5, lcPin6, lcPin8, lcPin9]
def lcStock891 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin6, lcPin8, lcPin9]
def lcStock893 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin8, lcPin9]
def lcStock894 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin8, lcPin9]
def lcStock895 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin8, lcPin9]
def lcStock943 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin5, lcPin7, lcPin8, lcPin9]
def lcStock951 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin5, lcPin7, lcPin8, lcPin9]
def lcStock955 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin7, lcPin8, lcPin9]
def lcStock957 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin7, lcPin8, lcPin9]
def lcStock958 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin7, lcPin8, lcPin9]
def lcStock959 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin7, lcPin8, lcPin9]
def lcStock975 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock983 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock987 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock989 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock990 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock991 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock1007 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock1015 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock1019 : List Nat := [lcPin0, lcPin1, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock1021 : List Nat := [lcPin0, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock1022 : List Nat := [lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]
def lcStock1023 : List Nat := [lcPin0, lcPin1, lcPin2, lcPin3, lcPin4, lcPin5, lcPin6, lcPin7, lcPin8, lcPin9]

def lcHardCases : List (List Nat × Nat) := [
  (lcStock495, 1), (lcStock495, 2),
  (lcStock503, 1), (lcStock503, 2),
  (lcStock507, 1), (lcStock507, 2),
  (lcStock509, 1), (lcStock509, 2),
  (lcStock510, 1), (lcStock510, 2),
  (lcStock511, 1),
  (lcStock623, 1), (lcStock623, 2), (lcStock623, 3),
  (lcStock631, 1), (lcStock631, 2), (lcStock631, 3),
  (lcStock635, 1), (lcStock635, 2), (lcStock635, 3),
  (lcStock637, 1), (lcStock637, 2), (lcStock637, 3),
  (lcStock638, 1), (lcStock638, 2), (lcStock638, 3),
  (lcStock639, 1), (lcStock639, 2),
  (lcStock751, 1), (lcStock751, 2),
  (lcStock759, 1), (lcStock759, 2),
  (lcStock763, 1), (lcStock763, 2),
  (lcStock765, 1), (lcStock765, 2),
  (lcStock766, 1), (lcStock766, 2),
  (lcStock767, 1),
  (lcStock879, 1), (lcStock879, 2),
  (lcStock887, 1), (lcStock887, 2),
  (lcStock891, 1), (lcStock891, 2),
  (lcStock893, 1), (lcStock893, 2),
  (lcStock894, 1), (lcStock894, 2),
  (lcStock895, 1),
  (lcStock943, 1), (lcStock943, 2),
  (lcStock951, 1), (lcStock951, 2),
  (lcStock955, 1), (lcStock955, 2),
  (lcStock957, 1), (lcStock957, 2),
  (lcStock958, 1), (lcStock958, 2),
  (lcStock959, 1),
  (lcStock975, 1), (lcStock975, 2),
  (lcStock983, 1), (lcStock983, 2),
  (lcStock987, 1), (lcStock987, 2),
  (lcStock989, 1), (lcStock989, 2),
  (lcStock990, 1), (lcStock990, 2),
  (lcStock991, 1),
  (lcStock1007, 1),
  (lcStock1015, 1),
  (lcStock1019, 1),
  (lcStock1021, 1),
  (lcStock1022, 1),
  (lcStock1023, 0)]

def lcCandidate (ws : List Nat) (t : Nat) : Bool :=
  decide (ws.length + t ≤ 10) && (lcCov 154 t ws == lcGoal 154)

def lcClassified (ws : List Nat) : Bool :=
  !ws.contains (lcGoal 154) && (List.range 10).all (fun t =>
    !lcCandidate ws t || lcHardCases.contains (ws,t))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcRootsClassified : lcPins.sublists.all lcClassified = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcRootsComb
    (h : ∀ i ∈ lcHardCases, lcUFast 154 9 i.2 i.1 = false) :
    ∀ ws ∈ lcPins.sublists, ∀ t ∈ List.range 10, lcUFast 154 9 t ws = false := by
  intro ws hw t ht
  have x := List.all_eq_true.mp lcRootsClassified ws hw
  change (!ws.contains (lcGoal 154) && (List.range 10).all _) = true at x
  obtain ⟨noGoal, xc⟩ := Bool.and_eq_true_iff.mp x
  have y := List.all_eq_true.mp xc t ht
  by_cases can : lcCandidate ws t = true
  · have yes : (ws,t) ∈ lcHardCases := by
      simpa only [can, Bool.not_true, Bool.false_or, List.contains_iff_mem] using y
    exact h (ws,t) yes
  · have g : ws.contains (lcGoal 154) = false := by simpa using noGoal
    have cc : lcCandidate ws t = false := Bool.eq_false_iff.mpr can
    unfold lcCandidate at cc
    rw [lcUFast]
    simp only [g, Bool.false_or]
    cases hsize : decide (ws.length+t ≤ 10) <;> simp_all

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed495n1 : lcUFast 154 9 1 lcStock495 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed495n2 : lcUFast 154 9 2 lcStock495 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed503n1 : lcUFast 154 9 1 lcStock503 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed503n2 : lcUFast 154 9 2 lcStock503 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed507n1 : lcUFast 154 9 1 lcStock507 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed507n2 : lcUFast 154 9 2 lcStock507 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed509n1 : lcUFast 154 9 1 lcStock509 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed509n2 : lcUFast 154 9 2 lcStock509 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed510n1 : lcUFast 154 9 1 lcStock510 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed510n2 : lcUFast 154 9 2 lcStock510 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed511n1 : lcUFast 154 9 1 lcStock511 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom623n1a0 : lcUAtom 154 8 1 lcStock623 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom623n1a1 : lcUAtom 154 8 1 lcStock623 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom623n1a2 : lcUAtom 154 8 1 lcStock623 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom623n1a3 : lcUAtom 154 8 1 lcStock623 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom623n1a5 : lcUAtom 154 8 1 lcStock623 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom623n1a6 : lcUAtom 154 8 1 lcStock623 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom623n1a9 : lcUAtom 154 8 1 lcStock623 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed623n1 : lcUFast 154 9 1 lcStock623 = false := by
  apply lcUFront (by decide +kernel)
  intro a ha
  simp only [lcStock623, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAtom623n1a0
  · exact lcAtom623n1a1
  · exact lcAtom623n1a2
  · exact lcAtom623n1a3
  · exact lcAtom623n1a5
  · exact lcAtom623n1a6
  · exact lcAtom623n1a9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed623n2 : lcUFast 154 9 2 lcStock623 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed623n3 : lcUFast 154 9 3 lcStock623 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom631n1a0 : lcUAtom 154 8 1 lcStock631 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom631n1a1 : lcUAtom 154 8 1 lcStock631 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom631n1a2 : lcUAtom 154 8 1 lcStock631 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom631n1a4 : lcUAtom 154 8 1 lcStock631 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom631n1a5 : lcUAtom 154 8 1 lcStock631 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom631n1a6 : lcUAtom 154 8 1 lcStock631 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom631n1a9 : lcUAtom 154 8 1 lcStock631 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed631n1 : lcUFast 154 9 1 lcStock631 = false := by
  apply lcUFront (by decide +kernel)
  intro a ha
  simp only [lcStock631, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAtom631n1a0
  · exact lcAtom631n1a1
  · exact lcAtom631n1a2
  · exact lcAtom631n1a4
  · exact lcAtom631n1a5
  · exact lcAtom631n1a6
  · exact lcAtom631n1a9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed631n2 : lcUFast 154 9 2 lcStock631 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed631n3 : lcUFast 154 9 3 lcStock631 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom635n1a0 : lcUAtom 154 8 1 lcStock635 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom635n1a1 : lcUAtom 154 8 1 lcStock635 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom635n1a3 : lcUAtom 154 8 1 lcStock635 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom635n1a4 : lcUAtom 154 8 1 lcStock635 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom635n1a5 : lcUAtom 154 8 1 lcStock635 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom635n1a6 : lcUAtom 154 8 1 lcStock635 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom635n1a9 : lcUAtom 154 8 1 lcStock635 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed635n1 : lcUFast 154 9 1 lcStock635 = false := by
  apply lcUFront (by decide +kernel)
  intro a ha
  simp only [lcStock635, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAtom635n1a0
  · exact lcAtom635n1a1
  · exact lcAtom635n1a3
  · exact lcAtom635n1a4
  · exact lcAtom635n1a5
  · exact lcAtom635n1a6
  · exact lcAtom635n1a9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom635n2a0 : lcUAtom 154 8 2 lcStock635 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom635n2a1 : lcUAtom 154 8 2 lcStock635 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom635n2a3 : lcUAtom 154 8 2 lcStock635 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom635n2a4 : lcUAtom 154 8 2 lcStock635 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom635n2a5 : lcUAtom 154 8 2 lcStock635 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom635n2a6 : lcUAtom 154 8 2 lcStock635 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom635n2a9 : lcUAtom 154 8 2 lcStock635 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed635n2 : lcUFast 154 9 2 lcStock635 = false := by
  apply lcUFront (by decide +kernel)
  intro a ha
  simp only [lcStock635, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAtom635n2a0
  · exact lcAtom635n2a1
  · exact lcAtom635n2a3
  · exact lcAtom635n2a4
  · exact lcAtom635n2a5
  · exact lcAtom635n2a6
  · exact lcAtom635n2a9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed635n3 : lcUFast 154 9 3 lcStock635 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom637n1a0 : lcUAtom 154 8 1 lcStock637 lcPin0 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom637n1a2 : lcUAtom 154 8 1 lcStock637 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom637n1a3 : lcUAtom 154 8 1 lcStock637 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom637n1a4 : lcUAtom 154 8 1 lcStock637 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom637n1a5 : lcUAtom 154 8 1 lcStock637 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom637n1a6 : lcUAtom 154 8 1 lcStock637 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom637n1a9 : lcUAtom 154 8 1 lcStock637 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed637n1 : lcUFast 154 9 1 lcStock637 = false := by
  apply lcUFront (by decide +kernel)
  intro a ha
  simp only [lcStock637, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAtom637n1a0
  · exact lcAtom637n1a2
  · exact lcAtom637n1a3
  · exact lcAtom637n1a4
  · exact lcAtom637n1a5
  · exact lcAtom637n1a6
  · exact lcAtom637n1a9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed637n2 : lcUFast 154 9 2 lcStock637 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed637n3 : lcUFast 154 9 3 lcStock637 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom638n1a1 : lcUAtom 154 8 1 lcStock638 lcPin1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom638n1a2 : lcUAtom 154 8 1 lcStock638 lcPin2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom638n1a3 : lcUAtom 154 8 1 lcStock638 lcPin3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom638n1a4 : lcUAtom 154 8 1 lcStock638 lcPin4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom638n1a5 : lcUAtom 154 8 1 lcStock638 lcPin5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom638n1a6 : lcUAtom 154 8 1 lcStock638 lcPin6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAtom638n1a9 : lcUAtom 154 8 1 lcStock638 lcPin9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed638n1 : lcUFast 154 9 1 lcStock638 = false := by
  apply lcUFront (by decide +kernel)
  intro a ha
  simp only [lcStock638, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcAtom638n1a1
  · exact lcAtom638n1a2
  · exact lcAtom638n1a3
  · exact lcAtom638n1a4
  · exact lcAtom638n1a5
  · exact lcAtom638n1a6
  · exact lcAtom638n1a9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed638n2 : lcUFast 154 9 2 lcStock638 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed638n3 : lcUFast 154 9 3 lcStock638 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed639n1 : lcUFast 154 9 1 lcStock639 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed639n2 : lcUFast 154 9 2 lcStock639 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed751n1 : lcUFast 154 9 1 lcStock751 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed751n2 : lcUFast 154 9 2 lcStock751 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed759n1 : lcUFast 154 9 1 lcStock759 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed759n2 : lcUFast 154 9 2 lcStock759 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed763n1 : lcUFast 154 9 1 lcStock763 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed763n2 : lcUFast 154 9 2 lcStock763 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed765n1 : lcUFast 154 9 1 lcStock765 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed765n2 : lcUFast 154 9 2 lcStock765 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed766n1 : lcUFast 154 9 1 lcStock766 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed766n2 : lcUFast 154 9 2 lcStock766 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed767n1 : lcUFast 154 9 1 lcStock767 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed879n1 : lcUFast 154 9 1 lcStock879 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed879n2 : lcUFast 154 9 2 lcStock879 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed887n1 : lcUFast 154 9 1 lcStock887 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed887n2 : lcUFast 154 9 2 lcStock887 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed891n1 : lcUFast 154 9 1 lcStock891 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed891n2 : lcUFast 154 9 2 lcStock891 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed893n1 : lcUFast 154 9 1 lcStock893 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed893n2 : lcUFast 154 9 2 lcStock893 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed894n1 : lcUFast 154 9 1 lcStock894 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed894n2 : lcUFast 154 9 2 lcStock894 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed895n1 : lcUFast 154 9 1 lcStock895 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed943n1 : lcUFast 154 9 1 lcStock943 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed943n2 : lcUFast 154 9 2 lcStock943 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed951n1 : lcUFast 154 9 1 lcStock951 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed951n2 : lcUFast 154 9 2 lcStock951 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed955n1 : lcUFast 154 9 1 lcStock955 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed955n2 : lcUFast 154 9 2 lcStock955 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed957n1 : lcUFast 154 9 1 lcStock957 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed957n2 : lcUFast 154 9 2 lcStock957 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed958n1 : lcUFast 154 9 1 lcStock958 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed958n2 : lcUFast 154 9 2 lcStock958 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed959n1 : lcUFast 154 9 1 lcStock959 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed975n1 : lcUFast 154 9 1 lcStock975 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed975n2 : lcUFast 154 9 2 lcStock975 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed983n1 : lcUFast 154 9 1 lcStock983 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed983n2 : lcUFast 154 9 2 lcStock983 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed987n1 : lcUFast 154 9 1 lcStock987 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed987n2 : lcUFast 154 9 2 lcStock987 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed989n1 : lcUFast 154 9 1 lcStock989 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed989n2 : lcUFast 154 9 2 lcStock989 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed990n1 : lcUFast 154 9 1 lcStock990 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed990n2 : lcUFast 154 9 2 lcStock990 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed991n1 : lcUFast 154 9 1 lcStock991 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed1007n1 : lcUFast 154 9 1 lcStock1007 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed1015n1 : lcUFast 154 9 1 lcStock1015 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed1019n1 : lcUFast 154 9 1 lcStock1019 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed1021n1 : lcUFast 154 9 1 lcStock1021 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed1022n1 : lcUFast 154 9 1 lcStock1022 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcClosed1023n0 : lcUFast 154 9 0 lcStock1023 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcAllClosed : ∀ i ∈ lcHardCases, lcUFast 154 9 i.2 i.1 = false := by
  intro i hi
  simp only [lcHardCases, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lcClosed495n1
  · exact lcClosed495n2
  · exact lcClosed503n1
  · exact lcClosed503n2
  · exact lcClosed507n1
  · exact lcClosed507n2
  · exact lcClosed509n1
  · exact lcClosed509n2
  · exact lcClosed510n1
  · exact lcClosed510n2
  · exact lcClosed511n1
  · exact lcClosed623n1
  · exact lcClosed623n2
  · exact lcClosed623n3
  · exact lcClosed631n1
  · exact lcClosed631n2
  · exact lcClosed631n3
  · exact lcClosed635n1
  · exact lcClosed635n2
  · exact lcClosed635n3
  · exact lcClosed637n1
  · exact lcClosed637n2
  · exact lcClosed637n3
  · exact lcClosed638n1
  · exact lcClosed638n2
  · exact lcClosed638n3
  · exact lcClosed639n1
  · exact lcClosed639n2
  · exact lcClosed751n1
  · exact lcClosed751n2
  · exact lcClosed759n1
  · exact lcClosed759n2
  · exact lcClosed763n1
  · exact lcClosed763n2
  · exact lcClosed765n1
  · exact lcClosed765n2
  · exact lcClosed766n1
  · exact lcClosed766n2
  · exact lcClosed767n1
  · exact lcClosed879n1
  · exact lcClosed879n2
  · exact lcClosed887n1
  · exact lcClosed887n2
  · exact lcClosed891n1
  · exact lcClosed891n2
  · exact lcClosed893n1
  · exact lcClosed893n2
  · exact lcClosed894n1
  · exact lcClosed894n2
  · exact lcClosed895n1
  · exact lcClosed943n1
  · exact lcClosed943n2
  · exact lcClosed951n1
  · exact lcClosed951n2
  · exact lcClosed955n1
  · exact lcClosed955n2
  · exact lcClosed957n1
  · exact lcClosed957n2
  · exact lcClosed958n1
  · exact lcClosed958n2
  · exact lcClosed959n1
  · exact lcClosed975n1
  · exact lcClosed975n2
  · exact lcClosed983n1
  · exact lcClosed983n2
  · exact lcClosed987n1
  · exact lcClosed987n2
  · exact lcClosed989n1
  · exact lcClosed989n2
  · exact lcClosed990n1
  · exact lcClosed990n2
  · exact lcClosed991n1
  · exact lcClosed1007n1
  · exact lcClosed1015n1
  · exact lcClosed1019n1
  · exact lcClosed1021n1
  · exact lcClosed1022n1
  · exact lcClosed1023n0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem packedLowerOf
    (sound : ∀ {k t : Nat} {ws : List Nat}, ws.Nodup →
      LiveWord (lcMask 154) (lcGoal 154) k t ws.toFinset → k ≤ 9 →
      lcUFast 154 9 t ws = true)
    (excluded : ∀ ws ∈ lcPins.sublists, ∀ t ∈ List.range 10, lcUFast 154 9 t ws = false) :
    Lower (lcMask 154) lcPins (lcGoal 154) 10 := by
  intro values built hit
  by_contra! short
  have masked : ∀ w ∈ lcPins, Masked (lcMask 154) w :=
    stockMaskedOfCheck (by decide +kernel)
  have proper : properWord (lcMask 154) (lcGoal 154) := by unfold properWord; decide +kernel
  obtain ⟨k,t,S,depth,live,pins⟩ := extractWordLive masked built hit proper
  let ws := lcPins.filter (fun w => decide (w ∈ S))
  have sub : ws.Sublist lcPins := List.filter_sublist
  have nd : ws.Nodup := sub.nodup (by decide +kernel : lcPins.Nodup)
  have eq : ws.toFinset = S := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hw => ⟨pins w hw, hw⟩⟩
  have size := (liveWordSize live).1
  have possible := sound nd (eq.symm ▸ live) (by omega)
  have impossible := excluded ws (List.mem_sublists.mpr sub) t (List.mem_range.mpr (by omega))
  simp_all

def pairIndex (j : Fin 308) : Fin 308 :=
  Fin.ofNat 308 (if j.val < 154 then ([0, 2, 3, 4, 6, 10, 12, 13, 19, 20, 21] : List Nat).getD (j.val / 14) 0
      else ([1, 5, 7, 8, 9, 11, 14, 15, 16, 17, 18, 22, 23, 24] : List Nat).getD ((j.val-154) % 14) 0)

def rawPromise : List (BitVec 25) := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lowerOnPairs (h : Lower (lcMask 154) lcPins (lcGoal 154) 10) :
    Lower (fullMask 25) (rawPromise.map BitVec.toNat) (3683421 : BitVec 25).toNat 10 := by
  apply lowerRelabelMasked pairIndex h
  · decide +kernel
  · decide +kernel
  · apply suppliesOfCheck
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem promiseFromPairs (h : Lower (lcMask 154) lcPins (lcGoal 154) 10) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ 9 ∧ PEqualNP.Represents.Represents
        (fun u v : Fin 5 => (3683421 : ℕ).testBit (5 * u.val + v.val)) C := by
  apply promiseLower (n := 5) (m := 5) rawPromise (3683421 : BitVec 25) _ _ _ (lowerOnPairs h) (by decide)
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.L_meta_61088

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_61088 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (3683421 : ℕ).testBit (5 * u.val + v.val)) C)) := by
  apply PEqualNP.Outside.L_meta_61088.promiseFromPairs
  apply PEqualNP.Outside.L_meta_61088.packedLowerOf
  · intro k t ws nd live cap
    exact PEqualNP.Outside.L_meta_61088.lcUSearchToUFast (PEqualNP.Outside.L_meta_61088.lcUSearchSound nd live cap)
  · exact PEqualNP.Outside.L_meta_61088.lcRootsComb PEqualNP.Outside.L_meta_61088.lcAllClosed
