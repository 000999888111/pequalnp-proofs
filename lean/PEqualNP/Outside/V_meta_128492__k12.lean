import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128492__k12
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig := if d = 0 then a &&& b else a ||| b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
theorem bin_comm (d : Nat) (a b : Sig) : bin d a b = bin d b a := by
  unfold bin; split <;> [exact BitVec.and_comm a b; exact BitVec.or_comm a b]
def LiveA (target : Sig) : Nat → Nat → Finset Sig → Prop
  | 0, t, S => t = 0 ∧ S = {target} ∧ proper target
  | k + 1, t, S =>
    (∃ (u : Nat) (U : Finset Sig) (a : Sig), t = u + 1 ∧ S = insert a U ∧ proper a ∧
      neg a ∉ insert a U ∧ LiveA target k u (insert (neg a) U)) ∨
    (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧
      LiveA target k t (insert (bin d a b) U))
theorem LiveA.stop {target : Sig} (hp : proper target) : LiveA target 0 0 {target} := ⟨rfl, rfl, hp⟩
theorem LiveA.unary {target : Sig} {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
    (hfresh : neg a ∉ insert a U) (tail : LiveA target k t (insert (neg a) U)) :
    LiveA target (k + 1) (t + 1) (insert a U) :=
  Or.inl ⟨t, U, a, rfl, rfl, ha, hfresh, tail⟩
theorem LiveA.binary {target : Sig} {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : LiveA target k t (insert (bin d a b) U)) :
    LiveA target (k + 1) t (insert a (insert b U)) :=
  Or.inr ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem LiveA.ind {target : Sig} {motive : ∀ (k t : Nat) (S : Finset Sig), LiveA target k t S → Prop}
    (stop : ∀ (hp : proper target), motive 0 0 {target} (LiveA.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : LiveA target k t (insert (neg a) U)),
      motive k t (insert (neg a) U) tail → motive (k + 1) (t + 1) (insert a U) (LiveA.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : LiveA target k t (insert (bin d a b) U)),
      motive k t (insert (bin d a b) U) tail →
      motive (k + 1) t (insert a (insert b U)) (LiveA.binary hd ha hb hab hfresh tail))
    {k t : Nat} {S : Finset Sig} (h : LiveA target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u, U, a, rfl, rfl, ha, hf, tail⟩ | ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary hd ha hb hab hf tail (ih tail)
private lemma liveA_proper {target k t S} (h : LiveA target k t S) : ∀ a ∈ S, proper a := by
  induction h using LiveA.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | unary ha hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma liveA_size {target k t S} (h : LiveA target k t S) : t ≤ k ∧ S.card + t ≤ k + 1 := by
  induction h using LiveA.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.add_zero, Nat.zero_add, Nat.le_refl, and_self]
  | @unary k t U a ha hf _ ih =>
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    exact ⟨by omega, by omega⟩
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega, by omega⟩
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) = (if d = 0 then bit i a && bit i b else bit i a || bit i b) := by
  unfold bin; split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (bin 0) one
  | .or => xs.foldr (bin 1) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def witnessA (w : List Sig) (z : Sig) : Prop :=
  (∃ a, a ∈ w ∧ proper a ∧ z = neg a) ∨
  (∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧ bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
private lemma bin_repA {w a b} (d : Nat) (hd : d < 2) (ha : represented w a) (hb : represented w b) :
    represented w (bin d a b) ∨ witnessA w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, _, _, _, _⟩ := bin_laws a
  obtain ⟨_, _, _, _, _, _, b7, b8, b9, b10⟩ := bin_laws b
  have hd01 : d = 0 ∨ d = 1 := by omega
  by_cases he : a = b
  · subst b; left; rcases hd01 with rfl | rfl
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left; rcases hd01 with rfl | rfl
    · exact b7.symm ▸ rz
    · exact b8.symm ▸ hb
  · left; rcases hd01 with rfl | rfl
    · exact b9.symm ▸ hb
    · exact b10.symm ▸ ro
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left; rcases hd01 with rfl | rfl
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
  · left; rcases hd01 with rfl | rfl
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
  exact Or.inr (Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩)
private lemma neg_repA {w a} (ha : represented w a) : represented w (neg a) ∨ witnessA w (neg a) := by
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · exact Or.inl (by rw [neg_laws.1]; exact Or.inr (fun h => h.2 rfl))
  · exact Or.inl (by rw [neg_laws.2]; exact Or.inr (fun h => h.1 rfl))
  · exact Or.inr (Or.inl ⟨a, ham, hap, rfl⟩)
private lemma get_repA (w : List Sig) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun hp => hp.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)
private lemma gate_repA (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    represented w (gv w g) ∨ witnessA w (gv w g) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Nat) (hd : d < 2) :
      represented w ((l.map (fun i => w.getD i zero)).foldr (bin d) (if d = 0 then one else zero)) ∨
      witnessA w ((l.map (fun i => w.getD i zero)).foldr (bin d) (if d = 0 then one else zero)) := by
    have unit (v : Sig) : bin d v (if d = 0 then one else zero) = v := by
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact (bin_laws v).1
      · exact (bin_laws v).2.1
    cases l with
    | nil =>
      left; have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · exact Or.inr (fun hp => hp.2 rfl)
      · exact Or.inr (fun hp => hp.1 rfl)
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_repA w i)
      | cons j l =>
        cases l with
        | cons _ _ => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact bin_repA d hd (get_repA w i) (get_repA w j)
  rcases ho with rfl | rfl | rfl
  · exact prim 0 (by decide)
  · exact prim 1 (by decide)
  · cases l with
    | nil => exact Or.inl (by simp only [gv, List.map_nil, List.headD_nil, neg_laws.1]; exact Or.inr (fun hp => hp.2 rfl))
    | cons i _ => exact neg_repA (get_repA w i)
private lemma pull_gateA {target} {w : List Sig} {z : Sig} {k t S} (h : LiveA target k t S)
    (hz : represented w z ∨ witnessA w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ LiveA target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, h, fun a ha => ?_⟩
      rcases (List.mem_append.mp (sub a ha)).imp id List.mem_singleton.mp with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveA_proper h z hm
      rcases hz with hr | (⟨a, ha, pa, rfl⟩ | ⟨d, a, b, hd, ha, hb, pa, pb, hab, rfl⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · let U := S.erase (neg a)
        have ht : LiveA target k t (insert (neg a) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : neg a ∉ insert a U := fun hh => by
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, LiveA.unary pa hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; exact hu v hv⟩
      · let U := S.erase (bin d a b)
        have ht : LiveA target k t (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := fun v hv => by
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := fun hh => by
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, LiveA.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, t, S, by omega, h, fun a ha => ?_⟩
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extractA {target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper target) (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.length ∧ LiveA target k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0, 0, {target}, Nat.zero_le _, LiveA.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, t, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_repA w g (legal g (List.mem_cons_self ..))
    obtain ⟨l, u, T, hl, hu, hT⟩ := pull_gateA ht rep hs
    exact ⟨l, u, T, by simp only [List.length_cons]; omega, hu, hT⟩
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some _ => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (bin 0 _ _) = (_ && _)
      rw [bit_bin]; simp only [ite_true]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (bin 1 _ _) = (_ || _)
      rw [bit_bin]; simp only [Nat.reduceEqDiff, ite_false]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil => change bit i (neg zero) = !false; rw [bit_neg, bit_zero]
    | cons _ _ => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then fun r => a r && b r else fun r => a r || b r
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def AvailableA {R} (pool : List (Wire R)) (v : Wire R) : Prop := v ∈ pool ∨ Constant v
def supplyA {R} (pool xs : List (Wire R)) := ∀ a ∈ xs, AvailableA pool a
def ReachA {R} (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c =>
    (∃ (bank : List (Wire R)) (a : Wire R), ReachA roots p bank ∧ AvailableA bank a ∧ c = inv a :: bank) ∨
    (∃ (d : Nat) (bank : List (Wire R)) (a b : Wire R), d < 2 ∧ ReachA roots p bank ∧
      AvailableA bank a ∧ AvailableA bank b ∧ c = combine d a b :: bank)
theorem ReachA.start {R} {roots : List (Wire R)} : ReachA roots 0 roots := rfl
theorem ReachA.one {R} {roots : List (Wire R)} {p bank a} (h : ReachA roots p bank)
    (ha : AvailableA bank a) : ReachA roots (p + 1) (inv a :: bank) :=
  Or.inl ⟨bank, a, h, ha, rfl⟩
theorem ReachA.two {R} {roots : List (Wire R)} {p bank a b} (d : Nat) (hd : d < 2) (h : ReachA roots p bank)
    (ha : AvailableA bank a) (hb : AvailableA bank b) : ReachA roots (p + 1) (combine d a b :: bank) :=
  Or.inr ⟨d, bank, a, b, hd, h, ha, hb, rfl⟩
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def RunA {R} (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs =>
    (∃ (ka : Bool) (a : Wire R) (rest : List (Wire R)), (a :: rest).Perm zs ∧
      RunA goal s (inv a :: kept ka a rest)) ∨
    (∃ (d : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), d < 2 ∧ (a :: b :: rest).Perm zs ∧
      RunA goal s (combine d a b :: kept ka a (kept kb b rest)))
theorem RunA.stop {R} {goal : Wire R} : RunA goal 0 [goal] := List.Perm.refl _
theorem RunA.perm {R} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : RunA goal s xs) : RunA goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    rcases h with ⟨ka, a, rest, q, h⟩ | ⟨d, ka, kb, a, b, rest, hd, q, h⟩
    · exact Or.inl ⟨ka, a, rest, q.trans p, h⟩
    · exact Or.inr ⟨d, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem RunA.one {R} {goal : Wire R} {s : Nat} {a : Wire R} {rest : List (Wire R)} (ka : Bool)
    (h : RunA goal s (inv a :: kept ka a rest)) : RunA goal (s + 1) (a :: rest) :=
  Or.inl ⟨ka, a, rest, List.Perm.refl _, h⟩
theorem RunA.two {R} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (d : Nat) (hd : d < 2) (ka kb : Bool)
    (h : RunA goal s (combine d a b :: kept ka a (kept kb b rest))) : RunA goal (s + 1) (a :: b :: rest) :=
  Or.inr ⟨d, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem RunA.ind {R} {goal : Wire R} {motive : ∀ s ws, RunA goal s ws → Prop}
    (stop : motive 0 [goal] RunA.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : RunA goal s xs), motive s xs h → motive s zs (RunA.perm p h))
    (one : ∀ {s a rest} (ka : Bool) (h : RunA goal s (inv a :: kept ka a rest)),
      motive s _ h → motive (s + 1) (a :: rest) (RunA.one ka h))
    (two : ∀ {s a b rest} (d : Nat) (hd : d < 2) (ka kb : Bool) (h : RunA goal s (combine d a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (RunA.two d hd ka kb h))
    {s ws} (h : RunA goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h RunA.stop stop
  | succ s ih =>
    rcases h with ⟨ka, a, rest, p, h⟩ | ⟨d, ka, kb, a, b, rest, hd, p, h⟩
    · exact perm p (RunA.one ka h) (one ka h (ih h))
    · exact perm p (RunA.two d hd ka kb h) (two d hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem both_constant {R} {a b : Wire R} (d) (h : Constant a) (g : Constant b) : Constant (combine d a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; unfold combine; split <;> exact ⟨_, rfl⟩
theorem from_constant {R} (d) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : AvailableA bank a) (hb : AvailableA bank b) : AvailableA bank (combine d a b) := by
  unfold combine
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · split <;> cases v
    · exact Or.inr ⟨false, by funext x; simp only [Bool.false_and]⟩
    · simpa only [Bool.true_and] using hb
    · simpa only [Bool.false_or] using hb
    · exact Or.inr ⟨true, by funext x; simp only [Bool.true_or]⟩
  · split <;> cases v
    · exact Or.inr ⟨false, by funext x; simp only [Bool.and_false]⟩
    · simpa only [Bool.and_true] using ha
    · simpa only [Bool.or_false] using ha
    · exact Or.inr ⟨true, by funext x; simp only [Bool.or_true]⟩
theorem availableA_cons {R} {bank v} (w : Wire R) (h : AvailableA bank v) : AvailableA (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) id
theorem extend_oneA {R} (roots : List (Wire R)) {p bank a} (hp : ReachA roots p bank)
    (ha : AvailableA bank a) :
    ∃ q next, ReachA roots q next ∧ AvailableA next (inv a) ∧
      (∀ v, AvailableA bank v → AvailableA next v) ∧ q + cost a ≤ p + 1 + cost (inv a) := by
  classical
  by_cases c : Constant a
  · refine ⟨p, bank, hp, Or.inr (inv_constant c), fun _ h => h, ?_⟩
    simp only [cost, c, inv_constant c, ite_true]; omega
  · refine ⟨p + 1, _, ReachA.one hp ha, Or.inl (List.mem_cons_self ..), fun _ h => availableA_cons _ h, ?_⟩
    simp only [cost, c, ite_false]; omega
theorem extend_twoA {R} (roots : List (Wire R)) {p bank a b} (d : Nat) (hd : d < 2) (hp : ReachA roots p bank)
    (ha : AvailableA bank a) (hb : AvailableA bank b) :
    ∃ q next, ReachA roots q next ∧ AvailableA next (combine d a b) ∧
      (∀ v, AvailableA bank v → AvailableA next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine d a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant d c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant d ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ReachA.two d hd hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => availableA_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contractionA {R} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : RunA goal s ws) (roots : List (Wire R)) {p bank}
    (hp : ReachA roots p bank) (hs : supplyA bank ws) :
    ∃ q next, ReachA roots q next ∧ AvailableA next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using RunA.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supplyA bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @one s a rest ka _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_oneA roots hp (hs a (List.mem_cons_self ..))
    have ht : supplyA T (inv a :: kept ka a rest) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ hh
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a rest ka
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons]
    omega
  | @two s a b rest d hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_twoA roots d hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supplyA T (combine d a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = combine d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, combine]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase1 (a : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (U.erase a) else U.erase a) = U := by
  ext j; by_cases aa : a ∈ U
  · simp only [decide_eq_true aa, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2), fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨ha, hj⟩⟩
  · simp only [decide_eq_false aa, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun h => h.2, fun hj => ⟨fun ha => aa (ha ▸ hj), hj⟩⟩
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_runA {T : Sig} {k t S} (h : LiveA T k t S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : RunA (observe T) k (v.map observe) := by
  classical
  induction h using LiveA.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact RunA.perm (eq.map _) RunA.stop
  | @unary k t U a ha fresh _ ih =>
    let rest := (U.erase a).toList
    let ka := decide (a ∈ U)
    let tail := kept ka a rest
    have er : rest.toFinset = U.erase a := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have nd := kept_nd ka a rest hr ar
    have ht : tail.toFinset = U := by
      change (kept ka a rest).toFinset = U
      rw [kept_fin, er]; exact kept_insert_erase1 a U
    have hf : neg a ∉ tail := fun hz => fresh (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz))
    have progress := ih (neg a :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change RunA _ _ ((neg a :: kept ka a rest).map observe) at progress
    rw [List.map_cons, map_kept, obs_neg] at progress
    have perm : (a :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨ar, hr⟩) hv
      rw [List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => Or.inr h.2), fun h => h.elim Or.inl (fun hj => if ha' : j = a then Or.inl ha' else Or.inr ⟨ha', hj⟩)⟩
    exact RunA.perm (perm.map _) (RunA.one ka progress)
  | @binary k t U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]; exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change RunA _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim Or.inl (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact RunA.perm (perm.map _) (RunA.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  apply bit_ext; intro r; rw [bit_table, bit_neg, bit_table]; rfl
theorem table_comb (d : Nat) (f g : Wire Row) : table (combine d f g) = bin d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_bin, bit_table, bit_table]; unfold combine; split_ifs <;> rfl
theorem availableA_rep {bank : List (Wire Row)} {a} (h : AvailableA bank a) : represented (bank.map table) (table a) := by
  rcases h with hm | ⟨b, rfl⟩
  · exact Or.inl (List.mem_map_of_mem hm)
  · right; intro hp
    cases b
    · exact hp.1 (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact hp.2 (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
theorem reachA_live_sub {roots : List (Wire Row)} {p bank}
    (h : ReachA roots p bank) {T k t S} (run : LiveA T k t S) (sub : ∀ a ∈ S, a ∈ bank.map table) :
    ∃ l u V, l ≤ p + k ∧ LiveA T l u V ∧ ∀ a ∈ V, a ∈ roots.map table := by
  induction p generalizing bank k t S with
  | zero => obtain rfl := h; exact ⟨k, t, S, by omega, run, sub⟩
  | succ p ih =>
    rcases h with ⟨bank', a, hr, ha, rfl⟩ | ⟨d, bank', a, b, hd, hr, ha, hb, rfl⟩
    · rw [List.map_cons, table_inv] at sub
      have rep := neg_repA (availableA_rep ha)
      obtain ⟨k', t', S', hk, run', sub'⟩ := pull_gateA run rep
        (fun x hm => (List.mem_cons.mp (sub x hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
      obtain ⟨l, u, V, hl, hr', hs⟩ := ih hr run' sub'
      exact ⟨l, u, V, by omega, hr', hs⟩
    · rw [List.map_cons, table_comb] at sub
      have rep := bin_repA d hd (availableA_rep ha) (availableA_rep hb)
      obtain ⟨k', t', S', hk, run', sub'⟩ := pull_gateA run rep
        (fun x hm => (List.mem_cons.mp (sub x hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
      obtain ⟨l, u, V, hl, hr', hs⟩ := ih hr run' sub'
      exact ⟨l, u, V, by omega, hr', hs⟩
theorem reachA_live {roots : List Sig} {p bank T} (hp : proper T)
    (h : ReachA (roots.map observe) p bank) (hit : AvailableA bank (observe T)) :
    ∃ k t S, k ≤ p ∧ LiveA T k t S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := availableA_rep hit
  rw [table_observe] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, u, V, hl, hr, hs⟩ := reachA_live_sub h (LiveA.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, u, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e] at hs; exact hs
theorem liveA_row_diff {T k t S} (h : LiveA T k t S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using LiveA.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @unary k t U a ha hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · refine ⟨a, Finset.mem_insert_self .., fun aeq => hd (by rw [bit_neg, bit_neg, aeq])⟩
    · exact ⟨v, Finset.mem_insert_of_mem hu, hd⟩
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd'⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), fun beq => hd' (by rw [bit_bin, bit_bin, aeq, beq])⟩
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd'⟩
theorem raw_requiredA {T k t S} (h : LiveA T k t S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := liveA_row_diff h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_diffA {T k t S} (h : LiveA T k t S) (ht0 : t = 0) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using LiveA.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | unary _ _ _ _ => omega
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih ht0
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      have hd01 : d = 0 ∨ d = 1 := by omega
      rcases hd01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def LowerA (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (observe T) → L ≤ p
def ImpossibleA (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k t, k ≤ cap → ¬LiveA T k t S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossibleA {roots T L} (hp : proper T) (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : ImpossibleA T L roots.toFinset) : LowerA roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, t, S, hk, run, hs⟩ := reachA_live hp h ha
  have he : roots.toFinset = S := by
    ext a; rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_requiredA run roots a hs r s hd iso
  by_contra! small
  exact noRun k t (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  cases b
  · exact hv.1 (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
  · exact hv.2 (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0; rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nbA (o a b : Nat) : Nat := bif Nat.beq o 0 then Nat.land a b else Nat.lor a b
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := fun hz => by
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nbA (o a b : Nat) : W (nbA o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  · unfold nbA; rw [nbeq h0]; simp only [Bool.cond_false, h0, ite_false]; exact tb_lor a b _
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_not (a : Nat) : W (Nat.xor full a) = neg (W a) := by
  apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W, tb_xor]
  have hf : full.testBit r.val = true := by revert r; decide +kernel
  rw [hf]; cases a.testBit r.val <;> rfl
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowNA (R : List Nat) (T L : Nat) : Prop := LowerA (rootsW R) (W T) L
def baseOKA (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BasePA (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ (rootsW R).Nodup ∧ (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOKA_ok {T R E} (h : baseOKA T R E = true) : BasePA T R := by
  simp only [baseOKA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hT, hE⟩, hne⟩, nd⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv; rw [bit_W, bit_W]
      have := h4 j hj; simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, nd, ess, ?_⟩
  cases R with
  | nil => exact False.elim (Bool.noConfusion hne)
  | cons i R =>
    obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
    exact ⟨fun hh => by rw [hh, bit_zero, bit_zero] at hd; exact hd rfl,
           fun hh => by rw [hh, bit_one, bit_one] at hd; exact hd rfl⟩
theorem lowOfA {T R E K} (hB : baseOKA T R E = true) (h : ImpossibleA (W T) K (rootsW R).toFinset) :
    LowNA R T (K + 1) := by
  have b := baseOKA_ok hB; exact lower_impossibleA b.2.2.2 b.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childOne (ws : List Sig) (a : Sig) (ka : Bool) : List Sig :=
  neg a :: kept ka a (ws.erase a)
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_stepA {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (oneStep : ws.length ≤ cap → ∀ a ∈ ws, ∀ ka, neg a ∉ ws → proper (neg a) →
      (childOne ws a ka).length ≤ cap → ImpossibleA T (cap - 1) (childOne ws a ka).toFinset)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, d < 2 → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      ImpossibleA T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    ImpossibleA T cap ws.toFinset := by
  classical
  intro k t hk h
  generalize he : ws.toFinset = S at h
  induction h using LiveA.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @unary k t U a ha hf tail _ =>
    have hsz := liveA_size (LiveA.unary ha hf tail)
    have hlen_ws : ws.length ≤ cap := by rw [← List.toFinset_card_of_nodup hn, he]; omega
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have fresh : neg a ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveA_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let rest := ws.erase a
    have er : rest.toFinset = ws.toFinset.erase a := erase_fin hn a
    have her : (insert a U).erase a = U.erase a := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨haj, hj⟩ => ⟨haj, hj.elim (fun h => absurd h haj) id⟩, fun ⟨haj, hj⟩ => ⟨haj, Or.inr hj⟩⟩
    have ke : (kept ka a rest).toFinset = U := by rw [kept_fin, er, he, her]; exact kept_insert_erase1 a U
    have rn : rest.Nodup := hn.erase _
    have ar : a ∉ rest := hn.not_mem_erase
    have nd : (childOne ws a ka).Nodup := List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)), kept_nd ka a _ rn ar⟩
    have eq : (childOne ws a ka).toFinset = insert (neg a) U := by change (neg a :: kept ka a rest).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := (liveA_size tail).2
    have len : (childOne ws a ka).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact oneStep hlen_ws a am ka fresh hz len k t (by omega) (eq.symm ▸ tail)
  | @binary k t U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := liveA_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by rw [kept_fin, kept_fin, er, he, her]; exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => hn.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := List.nodup_cons.mpr ⟨fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h))), kept_nd ka a _ nk ax⟩
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := (liveA_size tail).2
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k t (by omega) (eq.symm ▸ tail)
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidOneW (rest : List Nat) (a z : Nat) (ka : Bool) : List Sig := W z :: kept ka (W a) (rest.map W)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidOneRaw (rest : List Nat) (a z : Nat) (ka : Bool) : List Nat := z :: (bif ka then a :: rest else rest)
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidOneRaw_fin (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kidOneRaw rest a z ka).map W).toFinset = (kidOneW rest a z ka).toFinset := by
  ext v; cases ka <;> simp only [kidOneRaw, kidOneW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidOneRaw_len (rest : List Nat) (a z : Nat) (ka : Bool) :
    (kidOneRaw rest a z ka).length = (kidOneW rest a z ka).length := by
  cases ka <;> simp only [kidOneRaw, kidOneW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem kidOneRaw_nd {rest : List Nat} {a z : Nat} {ka : Bool} (nk : (kidOneW rest a z ka).Nodup) :
    ((kidOneRaw rest a z ka).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidOneRaw rest a z ka).map W).toFinset.card = (kidOneW rest a z ka).length := by rw [kidOneRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidOneRaw_len]
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv; exact h.1; exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv; exact h.1.trans (i2 y (List.mem_cons_self ..)); exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelNA (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ImpossibleA (W T) k (s.map W).toFinset
theorem LevelNA_nil (T k) : LevelNA T k [] := fun _ h => by cases h
theorem LevelNA_append {T k D1 D2} (h1 : LevelNA T k D1) (h2 : LevelNA T k D2) : LevelNA T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h; exact h1 st h; exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearchA {R T E K W'} (hB : baseOKA T R E = true) (hI : LevelNA T K W')
    (h : W'.contains (R.map xN) = true) : LowNA R T (K + 1) := by
  apply lowOfA hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_inv {R S : Type} (rows : S → R) (a : Wire R) : restrictRows rows (inv a) = inv (restrictRows rows a) := rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (combine d a b) = combine d (restrictRows rows a) (restrictRows rows b) := by unfold combine; split_ifs <;> rfl
theorem restrict_runA {R S : Type} (rows : S → R) {goal s ws} (h : RunA goal s ws) :
    RunA (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using RunA.ind with
  | stop => exact RunA.stop
  | perm p _ ih => exact RunA.perm (p.map _) ih
  | one ka _ ih => simp only [List.map_cons, restrict_kept, restrict_inv] at ih ⊢; exact RunA.one ka ih
  | two d hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact RunA.two d hd ka kb ih
theorem projected_boundA {R S : Type} (rows : S → R) {goal s ws} (h : RunA goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : ReachA roots p bank) (hs : supplyA bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, ReachA roots q bs → AvailableA bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contractionA nc (restrict_runA rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceDA := Nat × Nat × List Nat
def SlicePropA (R : List Nat) (T : Nat) (s : SliceDA) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, AvailableA (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) : rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs; exact Nat.pow_lt_pow_right (by omega) hv6; decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) : (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) : (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx; have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChkA (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && (tbF T q == tbF G r))
theorem mkSliceA {R T E R' E' G d L vs w} (_hB : baseOKA T R E = true) (hB' : baseOKA G R' E' = true)
    (hL : LowNA R' G L) (h : sliceChkA R T R' G d vs w = true) : SlicePropA R T (d, L, vs) := by
  have b' := baseOKA_ok hB'
  simp only [sliceChkA, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hw64, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, AvailableA ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r; change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r; change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]; exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr ⟨w.testBit i, e⟩
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]; exact (hr r.val r.isLt).2
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · rw [obs]; exact observe_proper b'.2.2.2
  · rw [obs]; exact hL
def cn (d v : Nat) : Nat := let m := Nat.land v d; bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def nbPoolA (d o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else Nat.xor d a
def mkPoolA (d : Nat) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPoolA d (P ++ [nbPoolA d c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PSA (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, AvailableA bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply, tb_land, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply, tb_xor, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
def avDA (P : List Nat) (m : Nat) : Bool := P.any (fun x => Nat.beq x m)
theorem avDA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PSA f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avDA P (Nat.land v d)) = true) :
    AvailableA bank (RF f v) := by
  simp only [avDA, Bool.or_eq_true, List.any_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr ⟨false, rfl⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr ⟨true, rfl⟩
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
theorem pay_nbPoolA {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {roots bank p P} (o a b : Nat)
    (hr : ReachA roots p bank) (hP : PSA f bank P) (ha : AvailableA bank (RF f a)) (hb : AvailableA bank (RF f b)) :
    ∃ next, ReachA roots (p + 1) next ∧ PSA f next P ∧ AvailableA next (RF f (nbPoolA d o a b)) ∧ ∀ v, AvailableA bank v → AvailableA next v := by
  by_cases h0 : o = 0
  · subst h0; unfold nbPoolA; simp only [Nat.beq_refl, Bool.cond_true]
    have hn : RF f (Nat.land a b) = combine 0 (RF f a) (RF f b) := by funext r; simp only [RF, restrictRows, observe, bit_W, tb_land, combine, ite_true]
    refine ⟨_, ReachA.two 0 (by decide) hr ha hb, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
    rw [hn]; exact Or.inl (List.mem_cons_self ..)
  · by_cases h1 : o = 1
    · subst h1; unfold nbPoolA; rw [show Nat.beq 1 0 = false from rfl, Nat.beq_refl]; simp only [Bool.cond_false, Bool.cond_true]
      have hn : RF f (Nat.lor a b) = combine 1 (RF f a) (RF f b) := by funext r; simp only [RF, restrictRows, observe, bit_W, tb_lor, combine, show (1 : Nat) ≠ 0 by decide, ite_false]
      refine ⟨_, ReachA.two 1 (by decide) hr ha hb, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
      rw [hn]; exact Or.inl (List.mem_cons_self ..)
    · unfold nbPoolA; rw [nbeq h0, nbeq h1]; simp only [Bool.cond_false]
      refine ⟨_, ReachA.one hr ha, fun v hv => availableA_cons _ (hP v hv), ?_, fun _ hv => availableA_cons _ hv⟩
      rw [rf_xor dom]; exact Or.inl (List.mem_cons_self ..)
theorem getD_psA {f : Row → Row} {bank P} (hP : PSA f bank P) (i : Nat) : AvailableA bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr ⟨false, rf_zero⟩
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPoolA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {roots} (cs : List (Nat × Nat × Nat))
    {bank p P} (hr : ReachA roots p bank) (hP : PSA f bank P) :
    ∃ next, ReachA roots (p + cs.length) next ∧ PSA f next (mkPoolA d P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    obtain ⟨next, h1, h2, h3, _⟩ := pay_nbPoolA dom c.1 _ _ hr hP (getD_psA hP c.2.1) (getD_psA hP c.2.2)
    have hP' : PSA f next (P ++ [nbPoolA d c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) := fun v hv => by
      rcases List.mem_append.mp hv with hv | hv; exact h2 v hv; rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨out, o1, o2⟩ := ih h1 hP'
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def cutRestA (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRestA d P vs (Nat.add acc 1)
    else if avDA P m then cutRestA d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEvalBinA (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRestA c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avDA c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avDA c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avDA c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avDA c.2.2.2 ma) && (cb || avDA c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
def cutEvalNotA (k : Nat) (rest : List Nat) (a z : Nat) (ka : Bool) (c : CutV) : Bool :=
  match cutRestA c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avDA c.2.2.2 ma) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (bif ka && ca then 1 else 0))
    if cz || avDA c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avDA c.2.2.2 ma) && Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem cutRestA_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PSA f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRestA d P l acc = some s0 →
      (∀ v ∈ l, AvailableA bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by simp only [cutRestA, Option.some.injEq] at h; exact ⟨(fun _ hv => by cases hv), by simp only [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRestA at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avDA P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRestA_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx; exact avDA_ok dom hP (by rw [ha, Bool.or_true]); exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRestA_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx; exact avDA_ok dom hP (by rw [hc, Bool.true_or]); exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]; simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢; omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with | nil => exact Nat.le_refl 0 | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka; simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]; exact Nat.add_le_add_right (cn_ok dom a) _
theorem kidOne_map (f : Row → Row) (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((kidOneW rest a z ka).map observe).map (restrictRows f) = RF f z :: kept ka (RF f a) (rest.map (RF f)) := by
  cases ka <;> simp only [kidOneW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutPA (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ ReachA (roots.map observe) c.2.2.1 bank ∧ PSA f bank c.2.2.2 ∧
    ∀ p bank, ReachA (roots.map observe) p bank → AvailableA bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cutBin_sound {R T c k rest a b o ka kb} (hc : CutPA R T c) (ho : o < 2)
    (nd : (kidW rest a b (nbA o a b) ka kb).Nodup)
    (h : cutEvalBinA k rest a b (nbA o a b) ka kb c = true) :
    ImpossibleA (W T) k (kidW rest a b (nbA o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEvalBinA at h
  cases hr0 : cutRestA c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRestA_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1; set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1; set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nbA o a b) c.1; set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avDA c.2.2.2 ma) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avDA c.2.2.2 ma); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (ka && !(ca || avDA c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avDA c.2.2.2 mb) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avDA c.2.2.2 mb); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (kb && !(cb || avDA c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nbA o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nbA o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ReachA (roots.map observe) q bank' ∧ PSA f bank' c.2.2.2 ∧ AvailableA bank' (RF f (nbA o a b)) ∧
        (∀ v, AvailableA bank v → AvailableA bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nbA o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avDA c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        have hnb : RF f (nbA o a b) = combine o (RF f a) (RF f b) := by unfold RF; rw [W_nbA, obs_bin, restrict_comb]
        refine ⟨_, combine o (RF f a) (RF f b) :: bank, ReachA.two o ho hr (avDA_ok dom hP ha') (avDA_ok dom hP hb'),
          fun v hv => availableA_cons _ (hP v hv), hnb ▸ Or.inl (List.mem_cons_self ..), fun _ hv => availableA_cons _ hv, ?_⟩
        simp only [Nat.add_eq] at hlt; rw [hsum] at hlt; exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avDA_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h; rw [hsum] at h; exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' t' hk run
    have supp : supplyA bank' (((kidW rest a b (nbA o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]; intro v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), AvailableA bank' v := fun v hv => by
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hkb rfl); obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka; exact kb' v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hka rfl); exact kb' v hv
    have bound := projected_boundA f (list_runA run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nbA o a b)
    omega
theorem cutNot_sound {R T c k rest a ka} (hc : CutPA R T c)
    (nd : (kidOneW rest a (Nat.xor full a) ka).Nodup)
    (h : cutEvalNotA k rest a (Nat.xor full a) ka c = true) :
    ImpossibleA (W T) k (kidOneW rest a (Nat.xor full a) ka).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEvalNotA at h
  cases hr0 : cutRestA c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRestA_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1; set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mz := Nat.land (Nat.xor full a) c.1; set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avDA c.2.2.2 ma) = true := fun hkt => by
      subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avDA c.2.2.2 ma); rw [hx] at h; exact Bool.noConfusion h; rfl
    simp only [show (ka && !(ca || avDA c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + (bif ka && ca then 1 else 0)) =
        (sumc c.1 rest + cn c.1 (Nat.xor full a)) + keepC c.1 ka a := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (Nat.xor full a) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      rw [← hs0, e1, e2]; omega
    have key : ∃ q bank', ReachA (roots.map observe) q bank' ∧ PSA f bank' c.2.2.2 ∧ AvailableA bank' (RF f (Nat.xor full a)) ∧
        (∀ v, AvailableA bank v → AvailableA bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (Nat.xor full a)) + keepC c.1 ka a) := by
      cases hz : cz || avDA c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨ha', hlt⟩ := h
        have hnot : RF f (Nat.xor full a) = inv (RF f a) := by unfold RF; rw [W_not, obs_neg, restrict_inv]
        refine ⟨_, inv (RF f a) :: bank, ReachA.one hr (avDA_ok dom hP ha'),
          fun v hv => availableA_cons _ (hP v hv), hnot ▸ Or.inl (List.mem_cons_self ..), fun _ hv => availableA_cons _ hv, ?_⟩
        simp only [Nat.add_eq] at hlt; rw [hsum] at hlt; exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avDA_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h; rw [hsum] at h; exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' t' hk run
    have supp : supplyA bank' (((kidOneW rest a (Nat.xor full a) ka).map observe).map (restrictRows f)) := by
      rw [kidOne_map]; intro v hv
      rcases List.mem_cons.mp hv with rfl | hv; exact r3
      cases ka
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv; exact avDA_ok dom r2 (hka rfl); obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
    have bound := projected_boundA f (list_runA run _ nd rfl) nc r1 supp lo
    rw [kidOne_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (Nat.xor full a)
    omega
def mkCutA (Z : List SliceDA) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [])
  (s.1, s.2.1, c.2.length, mkPoolA s.1 (initPool s.1 s.2.2) c.2)
theorem cutsGoodA {R T} {Z : List SliceDA} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SlicePropA R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCutA Z), CutPA R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, []) ∈ Z := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PSA f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [])).1 (Z.getD q.1 (0, 0, [])).2.2) := fun v hv' => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'; rw [rf_land dom]; exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPoolA_ok dom q.2 (ReachA.start (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCutA, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_neg (f : Row → Row) (a : Sig) : rename f (neg a) = neg (rename f a) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_neg]
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := fun a b h => by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h; change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b; rw [bit_rename, bit_rename, hr] at he; exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem liveA_rename {T k t S} (h : LiveA T k t S) (f : Row → Row) (onto : Function.Surjective f) :
    LiveA (rename f T) k t (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) := ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using LiveA.ind with
  | stop hp => simp only [Finset.image_singleton]; exact LiveA.stop (pp _ hp)
  | @unary k t U a ha hf _ ih =>
    have fresh : rename f (neg a) ∉ (insert a U).image (rename f) := fun hm => by
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_neg] at fresh ih ⊢
    exact LiveA.unary (pp _ ha) fresh ih
  | @binary k t U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := fun hm => by
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact LiveA.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) = (Nat.land v (loM i)).testBit (shM i + r.val) := Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r; have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'; exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_soundA {T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : ImpossibleA (W T) k ((s.map (permN l)).map W).toFinset) : ImpossibleA (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : ImpossibleA (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      ImpossibleA (W T) k (s.map W).toFinset := by
    intro l; induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : ImpossibleA (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' t' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := liveA_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' t' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s; rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb; exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2) (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x := Nat.mod_two_eq_zero_or_one x; have hmod_y := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide); omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0 <;> first | omega | exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2; have hd2 := Nat.div_add_mod (x + y) 2; omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]; cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_xor, Nat.testBit_and]; cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0; rw [h1] at hadd; omega
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K; have hpos : 0 < 2 ^ K := Nat.two_pow_pos K; omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := Nat.eq_of_testBit_eq fun i => by
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  have he := and_sub_eq_xor v (2 ^ K - 1)
  change (2 ^ K - 1 - v).testBit i = _
  conv_lhs => rw [← allM_land_eq hv, show Nat.land (2 ^ K - 1) v = v &&& (2 ^ K - 1) from Nat.land_comm _ _]
  rw [he, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  cases v.testBit i <;> rfl
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := Nat.eq_of_testBit_eq fun idx => by
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]; cases hb : m.testBit idx; exact False.elim (h ⟨idx, hlt, hb⟩); rfl
    · simp only [hlt, decide_false]; exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, _, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, _, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]; rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p; exact Nat.two_pow_pos N; change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p; exact Nat.two_pow_pos N; change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm, Nat.testBit_shiftLeft]
        simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]; change (2 ^ N - 1).testBit j = true; rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt; refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm, Nat.testBit_shiftLeft, Nat.succ_mul]
      rw [decide_eq_true (by omega : i' * N + N + j ≥ N), Bool.true_and, show i' * N + N + j - N = i' * N + j by omega]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]; cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMaskU_sound {T k : Nat} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length)) (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false → w.testBit P[i] = w.testBit Q[j]) :
    ImpossibleA (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    cases hq : Q.length with
    | zero => rw [hq, Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  let i := idx / Q.length; let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  intro k' t' _ run
  obtain ⟨v, hv, hne'⟩ := liveA_row_diff run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩) (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  apply hne'; rw [bit_W, bit_W]; exact hcov i j hi hj x hx (eidx.symm ▸ htb)
theorem killMaskM_sound {T k : Nat} {P Q l : List Nat} {mask : Nat}
    (nd : (l.map W).Nodup) (htight : l.length = k + 1)
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length)) (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false → (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ImpossibleA (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    cases hq : Q.length with
    | zero => rw [hq, Nat.mul_zero] at hidx; exact absurd hidx (Nat.not_lt_zero _)
    | succ _ => exact Nat.succ_pos _
  let i := idx / Q.length; let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  intro k' t' hk run
  have hsz := (liveA_size run).2
  rw [List.toFinset_card_of_nodup nd, List.length_map, htight] at hsz
  have ht0 : t' = 0 := by omega
  obtain ⟨v, hv, hvp, hvq⟩ := mono_row_diffA run ht0 (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩) (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  rw [bit_W] at hvp hvq
  have hwx := hcov i j hi hj x hx (eidx.symm ▸ htb)
  simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h; rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..); exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h; exact Or.inr (List.mem_cons_self ..); exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h; cases h; exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with | some blk => nth blk (Nat.mod i 16) | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev TabsA := List CutV × List (List Nat) × List Nat × List Nat
def TabsA.cuts (t : TabsA) : List CutV := t.1
def TabsA.perms (t : TabsA) : List (List Nat) := t.2.1
def TabsA.mts (t : TabsA) : List Nat := t.2.2.1
def TabsA.xts (t : TabsA) : List Nat := t.2.2.2
def hintOKBinA (k n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with | some c => cutEvalBinA k rest a b z ka kb c | none => false)
  else
    let d := Nat.sub i n0
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def hintOKNotA (k n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a z : Nat) (ka : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with | some c => cutEvalNotA k rest a z ka c | none => false)
  else
    let d := Nat.sub i n0
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidOneRaw rest a z ka
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
-- Each wire info entry: (w, uw, vw, vwM, kwU, kwM)
abbrev WIA := Nat × Nat × Nat × Nat × Nat × Nat
def suffOrA : List WIA → List (Nat × Nat)
  | [] => [(0, 0)]
  | (_, _, _, _, ku, km) :: ws => match suffOrA ws with
    | [] => [(ku, km)]
    | (su, sm) :: sfs => (Nat.lor ku su, Nat.lor km sm) :: (su, sm) :: sfs
def chkBrBinA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (mU mM : Nat) (hs : List Nat) : Option (List Nat) :=
  let need := Nat.add rlen (Nat.add (bl ka) (bl kb))
  if Nat.blt k need then some hs
  else if Nat.beq k need then
    if !(Nat.beq mM allM) then some hs
    else if Nat.beq k 0 then if Nat.beq z T then none else some hs
    else match hs with
      | h :: hs' => if hintOKBinA k n0 nl cuts perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
      | [] => none
  else
    if !(Nat.beq mU allM) then some hs
    else match hs with
      | h :: hs' => if hintOKBinA k n0 nl cuts perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
      | [] => none
def chkOpKillA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaU kaM kbU kbM kRestU kRestM kzU kzM : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let mU0 := Nat.lor kRestU kzU
  let mM0 := Nat.lor kRestM kzM
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z true true (Nat.lor mU0 (Nat.lor kaU kbU)) (Nat.lor mM0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z true false (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z false true (Nat.lor mU0 kbU) (Nat.lor mM0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBrBinA allM T k rlen n0 nl cuts perms nx prefWs bsWs a b z false false mU0 mM0 hs3
def pairKillA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let z0 := Nat.land a b
  match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
    else chkOpKillA allM T k rlen n0 nl cuts perms nx a b z0 kaU kaM kbU kbM kRestU kRestM
      (Nat.xor (Nat.land ua ub) (Nat.land va vb)) (Nat.land (Nat.land ua ub) (Nat.lor vaM vbM)) prefWs bsWs hs) with
  | none => none
  | some hs1 =>
  let z1 := Nat.lor a b
  if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
  else chkOpKillA allM T k rlen n0 nl cuts perms nx a b z1 kaU kaM kbU kbM kRestU kRestM
    (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) (Nat.land (Nat.lor ua ub) (Nat.land vaM vbM)) prefWs bsWs hs1
def goBKA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va vaM kaU kaM : Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (b, ub, vb, vbM, kbU, kbM) :: bs, _ :: bsWs, _ :: sfs, prefU, prefM, hs =>
    let (sfU, sfM) := match sfs with | x :: _ => x | [] => (0, 0)
    match pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM b ub vb vbM kbU kbM (Nat.lor prefU sfU) (Nat.lor prefM sfM) prefWs bsWs hs with
    | none => none
    | some hs' => goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefU kbU) (Nat.lor prefM kbM) hs'
  | _, _, _, _, _, hs => some hs
def goAKA (allM T k rlen n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, vaM, kaU, kaM) :: as, _ :: asWs, _ :: sfs, prefU, prefM, hs =>
    match goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM prefWs as asWs sfs prefU prefM hs with
    | none => none
    | some hs' => goAKA allM T k rlen n0 nl cuts perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefU kaU) (Nat.lor prefM kaM) hs'
  | _, _, _, _, _, hs => some hs
def chkBrNotA (allM T k rlenU n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a z : Nat) (ka : Bool) (mU mM : Nat) (hs : List Nat) : Option (List Nat) :=
  let need := Nat.add rlenU (bl ka)
  if Nat.blt k need then some hs
  else if Nat.beq k need then
    if !(Nat.beq mM allM) then some hs
    else if Nat.beq k 0 then if Nat.beq z T then none else some hs
    else match hs with
      | h :: hs' => if hintOKNotA k n0 nl cuts perms nx (prefWs ++ bsWs) a z ka h then some hs' else none
      | [] => none
  else
    if !(Nat.beq mU allM) then some hs
    else match hs with
      | h :: hs' => if hintOKNotA k n0 nl cuts perms nx (prefWs ++ bsWs) a z ka h then some hs' else none
      | [] => none
def goNotA (allM T k rlenU n0 nl : Nat) (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List WIA → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, _, kaU, kaM) :: as, _ :: asWs, _ :: sfs, prefU, prefM, hs =>
    let z := Nat.xor full a
    let (sfU, sfM) := match sfs with | x :: _ => x | [] => (0, 0)
    let kRestU := Nat.lor prefU sfU
    let kRestM := Nat.lor prefM sfM
    match (if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
      else
        let kzU := kaU
        let kzM := Nat.land (Nat.sub allM ua) va
        let mU0 := Nat.lor kRestU kzU
        let mM0 := Nat.lor kRestM kzM
        match chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs asWs a z true (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs with
        | none => none
        | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs asWs a z false mU0 mM0 hs1) with
    | none => none
    | some hs' => goNotA allM T k rlenU n0 nl cuts perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefU kaU) (Nat.lor prefM kaM) hs'
  | _, _, _, _, _, hs => some hs
def mkWIA (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : WIA :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vwM := Nat.sub allM vw
  (w, uw, vw, vwM, Nat.xor uw vw, Nat.land uw vwM)
def stOKA (T : Nat) (k n0 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWIA blkM pow2N repM allM PM QM)
    let sfs := suffOrA winfo
    match goAKA allM T k (s.length - 2) n0 nl cuts perms nx s [] winfo s sfs 0 0 hs with
    | none => none
    | some hs1 =>
      if Nat.blt (Nat.add k 1) s.length then some hs1
      else goNotA allM T k (s.length - 1) n0 nl cuts perms nx s [] winfo s sfs 0 0 hs1
def levelLoopA (T k n0 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOKA T k n0 nl blkM pow2N repM allM PM QM cuts perms nx s hs with
    | none => false
    | some hs' => levelLoopA T k n0 nl blkM pow2N repM allM PM QM cuts perms nx ss hs'
abbrev TabsPA (R : List Nat) (T : Nat) (t : TabsA) : Prop :=
  (∀ c ∈ t.cuts, CutPA R T c) ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOKA (T : Nat) (t : TabsA) : Bool :=
  t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsPA {R T t} (hc : ∀ c ∈ t.cuts, CutPA R T c) (h : tabsRestOKA T t = true) : TabsPA R T t := by
  simp only [tabsRestOKA, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1, h.1.2, h.2⟩
theorem nodup_map_permN (l : List Nat) (hl : ∀ j ∈ l, j < 5) (xs : List Nat) (h : (xs.map W).Nodup) :
    ((xs.map (permN l)).map W).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h ⊢
    exact ⟨fun ⟨y, ⟨z, hz, eq1⟩, eq2⟩ => h.1 ⟨z, hz, permN_inj l hl (eq1 ▸ eq2)⟩, ih h.2⟩
theorem hintBin_soundA {R T t k next o rest a b ja jb i} (ht : TabsPA R T t)
    (hn : ∀ s ∈ next, ImpossibleA (W T) k (s.map W).toFinset)
    (ho : o < 2) (nk : (kidW rest a b (nbA o a b) ja jb).Nodup)
    (hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a b (nbA o a b) ja jb i = true) :
    ImpossibleA (W T) k (kidW rest a b (nbA o a b) ja jb).toFinset := by
  unfold hintOKBinA at hi; dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i t.cuts.length) next.length) with
    | none => rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i t.cuts.length) next.length) with
      | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1, hn1] at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen, hall0⟩ := hi
        have hall : ∀ x ∈ kidRaw rest a b (nbA o a b) ja jb, mem1 (permN l x) s = true := by
          cases hle : l.isEmpty
          · rw [hle, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
          · rw [hle, Bool.cond_true, List.all_eq_true] at hall0
            have el : l = [] := List.isEmpty_iff.mp hle
            intro x hx; rw [el]; exact hall0 x hx
        have hperm := List.all_eq_true.mp ht.2.1 l (nth_mem hp1)
        have hl5 : ∀ j ∈ l, j < 5 := by simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hperm; exact hperm.1
        have hsub : ((kidRaw rest a b (nbA o a b) ja jb).map (permN l) |>.map W).toFinset ⊆ (s.map W).toFinset := fun v hv => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨z, hz, ez⟩ := List.any_eq_true.mp (hall x hx)
          rw [← Nat.eq_of_beq_eq_true ez]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
        have hndP : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).Nodup :=
          nodup_map_permN l hl5 _ (kidRaw_nd nk)
        have hcard : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).toFinset.card = (s.map W).length := by
          rw [List.toFinset_card_of_nodup hndP, List.length_map, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
        have heq : (((kidRaw rest a b (nbA o a b) ja jb).map (permN l)).map W).toFinset = (s.map W).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact List.toFinset_card_le _)
        rw [← kidRaw_fin]
        exact perm_soundA l hperm _ (heq.symm ▸ hn s (get16_mem hn1))
  · rw [h1, Bool.cond_true] at hi
    cases hc1 : get16 (toC16 t.cuts) i with
    | none => rw [hc1] at hi; exact Bool.noConfusion hi
    | some c => rw [hc1] at hi; exact cutBin_sound (ht.1 c (get16_mem hc1)) ho nk hi
theorem hintNot_soundA {R T t k next rest a ja i} (ht : TabsPA R T t)
    (hn : ∀ s ∈ next, ImpossibleA (W T) k (s.map W).toFinset)
    (nk : (kidOneW rest a (Nat.xor full a) ja).Nodup)
    (hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) rest a (Nat.xor full a) ja i = true) :
    ImpossibleA (W T) k (kidOneW rest a (Nat.xor full a) ja).toFinset := by
  unfold hintOKNotA at hi; dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases hp1 : nth t.perms (Nat.div (Nat.sub i t.cuts.length) next.length) with
    | none => rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i t.cuts.length) next.length) with
      | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1, hn1] at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen, hall0⟩ := hi
        have hall : ∀ x ∈ kidOneRaw rest a (Nat.xor full a) ja, mem1 (permN l x) s = true := by
          cases hle : l.isEmpty
          · rw [hle, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
          · rw [hle, Bool.cond_true, List.all_eq_true] at hall0
            have el : l = [] := List.isEmpty_iff.mp hle
            intro x hx; rw [el]; exact hall0 x hx
        have hperm := List.all_eq_true.mp ht.2.1 l (nth_mem hp1)
        have hl5 : ∀ j ∈ l, j < 5 := by simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hperm; exact hperm.1
        have hsub : ((kidOneRaw rest a (Nat.xor full a) ja).map (permN l) |>.map W).toFinset ⊆ (s.map W).toFinset := fun v hv => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          obtain ⟨z, hz, ez⟩ := List.any_eq_true.mp (hall x hx)
          rw [← Nat.eq_of_beq_eq_true ez]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hz)
        have hndP : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).Nodup :=
          nodup_map_permN l hl5 _ (kidOneRaw_nd nk)
        have hcard : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).toFinset.card = (s.map W).length := by
          rw [List.toFinset_card_of_nodup hndP, List.length_map, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
        have heq : (((kidOneRaw rest a (Nat.xor full a) ja).map (permN l)).map W).toFinset = (s.map W).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact List.toFinset_card_le _)
        rw [← kidOneRaw_fin]
        exact perm_soundA l hperm _ (heq.symm ▸ hn s (get16_mem hn1))
  · rw [h1, Bool.cond_true] at hi
    cases hc1 : get16 (toC16 t.cuts) i with
    | none => rw [hc1] at hi; exact Bool.noConfusion hi
    | some c => rw [hc1] at hi; exact cutNot_sound (ht.1 c (get16_mem hc1)) nk hi
def WInvA (P Q : List Nat) (x : WIA) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2.2.2 < 2 ^ (P.length * Q.length) ∧ x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = x.1.testBit Q[j] ∧
    x.2.2.2.1.testBit (i * Q.length + j) = !(x.1.testBit Q[j]) ∧
    x.2.2.2.2.1.testBit (i * Q.length + j) = (x.1.testBit P[i] != x.1.testBit Q[j]) ∧
    x.2.2.2.2.2.testBit (i * Q.length + j) = (x.1.testBit P[i] && !(x.1.testBit Q[j]))
def KMaskCovA (P Q : List Nat) (mU mM : Nat) (l : List Nat) : Prop :=
  mU < 2 ^ (P.length * Q.length) ∧ mM < 2 ^ (P.length * Q.length) ∧
  (∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mU.testBit (i * Q.length + j) = false → w.testBit P[i] = w.testBit Q[j]) ∧
  (∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mM.testBit (i * Q.length + j) = false → (!(w.testBit P[i]) || w.testBit Q[j]) = true)
theorem kmCovA_zero (P Q : List Nat) : KMaskCovA P Q 0 0 [] :=
  ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, (fun _ _ _ _ _ hw => by cases hw), (fun _ _ _ _ _ hw => by cases hw)⟩
theorem kmCovA_lor {P Q u1 m1 u2 m2 l1 l2} (h1 : KMaskCovA P Q u1 m1 l1) (h2 : KMaskCovA P Q u2 m2 l2) :
    KMaskCovA P Q (Nat.lor u1 u2) (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, Nat.or_lt_two_pow h1.2.1 h2.2.1, fun i j hi hj w hw hm => ?_, fun i j hi hj w hw hm => ?_⟩
  · rw [tb_lor, Bool.or_eq_false_iff] at hm
    rcases List.mem_append.mp hw with hw | hw; exact h1.2.2.1 i j hi hj w hw hm.1; exact h2.2.2.1 i j hi hj w hw hm.2
  · rw [tb_lor, Bool.or_eq_false_iff] at hm
    rcases List.mem_append.mp hw with hw | hw; exact h1.2.2.2 i j hi hj w hw hm.1; exact h2.2.2.2 i j hi hj w hw hm.2
theorem kmCovA_single {P Q x} (hx : WInvA P Q x) : KMaskCovA P Q x.2.2.2.2.1 x.2.2.2.2.2 [x.1] := by
  refine ⟨hx.2.2.2.1, hx.2.2.2.2.1, fun i j hi hj w hw hm => ?_, fun i j hi hj w hw hm => ?_⟩
  · rw [List.mem_singleton] at hw; subst hw
    have hb := (hx.2.2.2.2.2.2 i j hi hj).2.2.2.1; rw [hm] at hb
    cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hb; exact hb))
  · rw [List.mem_singleton] at hw; subst hw
    have hb := (hx.2.2.2.2.2.2 i j hi hj).2.2.2.2; rw [hm] at hb
    cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hb; exact hb))
theorem wInvA_mk (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    WInvA P Q (mkWIA (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) (mkRep Q.length P.length)
      (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) (P.map (Nat.pow 2)) (Q.map (Nat.pow 2)) w) := by
  unfold mkWIA; dsimp only
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vwM := Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hvwM : vwM < 2 ^ (M * N) := sub_allM_lt
  refine ⟨huw, hvw, hvwM, Nat.xor_lt_two_pow huw hvw, Nat.and_lt_two_pow _ hvwM, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by rw [mul_mkRep_tb N M _ (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt : i * N + j < M * N := calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
    _ = (i + 1) * N := by rw [Nat.succ_mul]
    _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etvM : vwM.testBit (i * N + j) = !(w.testBit Q[j]) := by change (Nat.sub (2 ^ (M * N) - 1) vw).testBit (i * N + j) = _; rw [sub_allM_tb hvw hlt, etv]
  refine ⟨etu, etv, etvM, ?_, ?_⟩
  · rw [tb_xor, etu, etv]
  · rw [tb_land, etu, etvM]
theorem suffOrA_ok (P Q : List Nat) : ∀ (ws : List WIA), (∀ x ∈ ws, WInvA P Q x) →
    KMaskCovA P Q ((suffOrA ws).headD (0, 0)).1 ((suffOrA ws).headD (0, 0)).2 (ws.map Prod.fst)
  | [], _ => kmCovA_zero P Q
  | x :: xs, hxs => by
    have ih := suffOrA_ok P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCovA_single (hxs x (List.mem_cons_self ..))
    unfold suffOrA
    cases hs : suffOrA xs with
    | nil =>
      rw [hs] at ih; simp only [List.headD_nil] at ih ⊢
      have hl1 : Nat.lor x.2.2.2.2.1 0 = x.2.2.2.2.1 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      have hl2 : Nat.lor x.2.2.2.2.2 0 = x.2.2.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hl1, ← hl2, ← List.singleton_append]
      exact kmCovA_lor hx ih
    | cons sf tl =>
      rw [hs] at ih; simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCovA_lor hx ih
theorem kzA_cov {P Q : List Nat} {z kzU kzM : Nat}
    (hu : kzU < 2 ^ (P.length * Q.length)) (hm : kzM < 2 ^ (P.length * Q.length))
    (hb : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kzU.testBit (i * Q.length + j) = (z.testBit P[i] != z.testBit Q[j]) ∧
      kzM.testBit (i * Q.length + j) = (z.testBit P[i] && !(z.testBit Q[j]))) :
    KMaskCovA P Q kzU kzM [z] := by
  refine ⟨hu, hm, fun i j hi hj w hw h0 => ?_, fun i j hi hj w hw h0 => ?_⟩
  · rw [List.mem_singleton] at hw; subst hw; have e := (hb i j hi hj).1; rw [h0] at e
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at e; exact e))
  · rw [List.mem_singleton] at hw; subst hw; have e := (hb i j hi hj).2; rw [h0] at e
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at e; exact e))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem kidOneW_append_fin (rest : List Nat) (a z : Nat) (ja : Bool) :
    ((rest ++ z :: kept ja a []).map W).toFinset = (kidOneW rest a z ja).toFinset := by
  ext v; cases ja <;> simp only [kidOneW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_assoc]
theorem impossibleA_zero_ne {T z : Nat} (hT : T < 2 ^ 64) (hz : z < 2 ^ 64) (hne : z ≠ T) :
    ImpossibleA (W T) 0 ([W z]).toFinset := by
  intro k t hk run
  have hk0 : k = 0 := by omega
  subst hk0
  obtain ⟨_, hset, _⟩ := run
  have hmem : W z ∈ ({W T} : Finset Sig) := hset ▸ List.mem_toFinset.mpr (List.mem_cons_self ..)
  exact hne (W_inj hz hT (Finset.mem_singleton.mp hmem))
theorem chkBrBinA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a b o : Nat} {ja jb : Bool} {mU mM : Nat} {prefWs bsWs hs hs' extra : List Nat}
    (hT0 : T0 < 2 ^ 64) (hz_lt : nbA o a b < 2 ^ 64) (ht : TabsPA R T0 t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (ho : o < 2) (nk : (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).Nodup)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCovA t.mts t.xts mU mM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset)
    (hbr : chkBrBinA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      prefWs bsWs a b (nbA o a b) ja jb mU mM hs = some hs') :
    ImpossibleA (W T0) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  unfold chkBrBinA at hbr; dsimp only at hbr
  have hlt_f : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) = false := by
    rw [rlen_eq]; exact Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
  simp only [hlt_f, Bool.false_eq_true, ↓reduceIte] at hbr
  cases heq : Nat.beq k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb)))
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hmu : Nat.beq mU (2 ^ (t.mts.length * t.xts.length) - 1)
    · rw [← hefin]; exact killMaskU_sound ht.2.2.1 ht.2.2.2 hmc.1 hmu hmc.2.2.1
    · simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a b (nbA o a b) ja jb h
        · rw [hi] at hbr; cases hbr
        · exact hintBin_soundA ht hn ho nk hi
  · simp only [heq, ↓reduceIte] at hbr
    cases hmm : Nat.beq mM (2 ^ (t.mts.length * t.xts.length) - 1)
    · have hkl : (kidRaw (prefWs ++ bsWs) a b (nbA o a b) ja jb).length = k + 1 := by
        have := Nat.eq_of_beq_eq_true heq; rw [rlen_eq] at this
        cases ja <;> cases jb <;> simp only [kidRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons, Nat.add_eq] at this ⊢ <;> omega
      rw [← kidRaw_fin]
      refine killMaskM_sound (kidRaw_nd nk) hkl ht.2.2.1 ht.2.2.2 hmc.2.1 hmm fun i j hi hj w hw hm => ?_
      have hmem : W w ∈ (((prefWs ++ bsWs) ++ extra).map W).toFinset := by
        rw [hefin, ← kidRaw_fin]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
      obtain ⟨w', hw', ew⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have htb_eq : ∀ p < 64, w.testBit p = w'.testBit p := fun p hp => by
        have := congrArg (bit ⟨p, hp⟩) ew; rw [bit_W, bit_W] at this; exact this.symm
      have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
      have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
      rw [htb_eq _ hpi.1, htb_eq _ hqj.1]
      exact hmc.2.2.2 i j hi hj w' hw' hm
    · simp only [hmm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hk0 : Nat.beq k 0
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs with
        | nil => cases hbr
        | cons h hs'' =>
          dsimp only at hbr
          cases hi : hintOKBinA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a b (nbA o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hintBin_soundA ht hn ho nk hi
      · simp only [hk0, ↓reduceIte] at hbr
        have ek0 : k = 0 := Nat.eq_of_beq_eq_true hk0
        have eneed : (prefWs ++ bsWs).length + (bl ja + bl jb) = 0 := by
          have := Nat.eq_of_beq_eq_true heq; rw [ek0, rlen_eq] at this; omega
        cases hzt : Nat.beq (nbA o a b) T0
        · have hne : nbA o a b ≠ T0 := fun h => by rw [h, Nat.beq_refl] at hzt; exact Bool.noConfusion hzt
          have hja : ja = false := by cases ja; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hjb : jb = false := by cases jb; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hnil : prefWs ++ bsWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ek0 hja hjb; rw [hnil]; exact impossibleA_zero_ne hT0 hz_lt hne
        · rw [hzt] at hbr; simp only [↓reduceIte] at hbr; cases hbr
theorem chkOpKillA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a b o : Nat} {ja jb : Bool} {kaU kaM kbU kbM kRestU kRestM kzU kzM : Nat} {prefWs bsWs hs hs' : List Nat}
    (hT0 : T0 < 2 ^ 64) (ht : TabsPA R T0 t) (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (ho : o < 2) (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k) (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nbA o a b) ∉ s.map W)
    (hkR : KMaskCovA t.mts t.xts kRestU kRestM (prefWs ++ bsWs))
    (hka : KMaskCovA t.mts t.xts kaU kaM [a]) (hkb : KMaskCovA t.mts t.xts kbU kbM [b])
    (hkz : KMaskCovA t.mts t.xts kzU kzM [nbA o a b])
    (hchk : chkOpKillA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      a b (nbA o a b) kaU kaM kbU kbM kRestU kRestM kzU kzM prefWs bsWs hs = some hs') :
    ImpossibleA (W T0) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  set z := nbA o a b
  have hz_lt : z < 2 ^ 64 := by
    dsimp only [z, nbA]; cases Nat.beq o 0
    · exact Nat.or_lt_two_pow ha_lt hb_lt
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha_lt
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by cases jb; exact ndp.1.2; simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨fun hm => hfresh ((hperm.map W).mem_iff.mp ?_), kept_nd ja _ _ n1 n2⟩
    rcases mem_kept hm with h | h; rw [h]; exact List.mem_cons_self ..
    rcases mem_kept h with h | h; rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  unfold chkOpKillA at hchk; dsimp only at hchk
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1; set n0 := t.cuts.length; set nl := next.length
  set cuts := toC16 t.cuts; set nx := toC16 next
  set mU0 := Nat.lor kRestU kzU; set mM0 := Nat.lor kRestM kzM
  cases h1 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z true true (Nat.lor mU0 (Nat.lor kaU kbU)) (Nat.lor mM0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z true false (Nat.lor mU0 kaU) (Nat.lor mM0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBrBinA allM T0 k (s.length - 2) n0 nl cuts t.perms nx prefWs bsWs a b z false true (Nat.lor mU0 kbU) (Nat.lor mM0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (kmCovA_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBrBinA_ok hT0 hz_lt ht hn ho nk rlen_eq hfit (by have h := kmCovA_lor (kmCovA_lor hkR hkz) (kmCovA_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKillA_ok {R : List Nat} {T : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM o : Nat} {ja jb : Bool} {prefWs bsWs hs hs_out : List Nat}
    (hT : T < 2 ^ 64) (ht : TabsPA R T t) (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (ho : o < 2) (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInvA t.mts t.xts (a, ua, va, vaM, kaU, kaM)) (hb : WInvA t.mts t.xts (b, ub, vb, vbM, kbU, kbM))
    (hkR : KMaskCovA t.mts t.xts kRestU kRestM (prefWs ++ bsWs))
    (hfresh : W (nbA o a b) ∉ s.map W) (hnot0 : W (nbA o a b) ≠ zero) (hnot1 : W (nbA o a b) ≠ one)
    (hpk : pairKillA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 2)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      s a ua va vaM kaU kaM b ub vb vbM kbU kbM kRestU kRestM prefWs bsWs hs = some hs_out) :
    ImpossibleA (W T) k (kidW (prefWs ++ bsWs) a b (nbA o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kzU kzM hkz hchk =>
    chkOpKillA_ok hT ht hn ndW ho hperm hfit ha.2.2.2.2.2.1 hb.2.2.2.2.2.1 hfresh hkR (kmCovA_single ha) (kmCovA_single hb) (kzU := kzU) (kzM := kzM) hkz (hs := hs1) (hs' := hs2) hchk
  have hau := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).1
  have hav := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).2.1
  have havM := fun i j hi hj => (ha.2.2.2.2.2.2 i j hi hj).2.2.1
  have hbu := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).1
  have hbv := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).2.1
  have hbvM := fun i j hi hj => (hb.2.2.2.2.2.2 i j hi hj).2.2.1
  dsimp only at hau hav havM hbu hbv hbvM
  unfold pairKillA at hpk; dsimp only at hpk
  cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
      else chkOpKillA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 2)
        t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
        a b (Nat.land a b) kaU kaM kbU kbM kRestU kRestM
        (Nat.xor (Nat.land ua ub) (Nat.land va vb)) (Nat.land (Nat.land ua ub) (Nat.lor vaM vbM)) prefWs bsWs hs) with
  | none => rw [hr0] at hpk; cases hpk
  | some hs1 =>
    rw [hr0] at hpk; dsimp only at hpk
    have ho01 : o = 0 ∨ o = 1 := by omega
    rcases ho01 with rfl | rfl
    · have hns := not_skip_of hnot0 hnot1 hfresh
      change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
      have hkz := kzA_cov (z := nbA 0 a b) (kzU := Nat.xor (Nat.land ua ub) (Nat.land va vb))
        (kzM := Nat.land (Nat.land ua ub) (Nat.lor vaM vbM))
        (Nat.xor_lt_two_pow (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1))
        (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.2.1 hb.2.2.1)) (fun i j hi hj => by
        rw [tb_xor, tb_land, tb_land, tb_land, tb_land, tb_lor, hau i j hi hj, hbu i j hi hj, hav i j hi hj, hbv i j hi hj, havM i j hi hj, hbvM i j hi hj]
        change (_ = ((Nat.land a b).testBit _ != (Nat.land a b).testBit _)) ∧ (_ = ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
        rw [tb_land, tb_land]
        exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl,
               by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
      exact chk1 hs hs1 _ _ hkz hr0
    · have hns := not_skip_of hnot0 hnot1 hfresh
      change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
      have hkz := kzA_cov (z := nbA 1 a b) (kzU := Nat.xor (Nat.lor ua ub) (Nat.lor va vb))
        (kzM := Nat.land (Nat.lor ua ub) (Nat.land vaM vbM))
        (Nat.xor_lt_two_pow (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1))
        (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow vaM hb.2.2.1)) (fun i j hi hj => by
        rw [tb_xor, tb_lor, tb_lor, tb_land, tb_lor, tb_land, hau i j hi hj, hbu i j hi hj, hav i j hi hj, hbv i j hi hj, havM i j hi hj, hbvM i j hi hj]
        change (_ = ((Nat.lor a b).testBit _ != (Nat.lor a b).testBit _)) ∧ (_ = ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
        rw [tb_lor, tb_lor]
        exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl,
               by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
      exact chk1 hs1 hs_out _ _ hkz hpk
theorem goBKA_ok {allM T k rlen n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} {a ua va vaM kaU kaM : Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRestU kRestM : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCovA P Q kRestU kRestM (pW ++ bW) ∧
      pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 kRestU kRestM pW bW hs' = some hs_r := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInvA P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOrA_ok P Q tl htl
      unfold goBKA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        have hsf_cov : KMaskCovA P Q sf.1 sf.2 (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCovA_lor hkP hsf_cov
        cases hpk_eq : pairKillA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 (Nat.lor prefU sf.1) (Nat.lor prefM sf.2) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefU sf.1, Nat.lor prefM sf.2, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBKA allM T k rlen n0 nl cuts perms nx s a ua va vaM kaU kaM (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
theorem goAKA_ok {allM T k rlen n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goAKA allM T k rlen n0 nl cuts perms nx s prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
        pairKillA allM T k rlen n0 nl cuts perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 kRU kRM pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
        pairKillA allM T k rlen n0 nl cuts perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 kRU kRM pW bW hs' = some hs_r) := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInvA P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAKA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        cases hbk0 : goBKA allM T k rlen n0 nl cuts perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 prefWs tl tlWs (sf :: sfs) prefU prefM hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBKA allM T k rlen n0 nl cuts perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2 prefWs tl tlWs (suffOrA tl) prefU prefM hs = some hs1 := by rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := goBKA_ok tl tlWs prefWs prefU prefM hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRU, kRM, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ := goBKA_ok tl tlWs prefWs prefU prefM hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRU, kRM, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAKA allM T k rlen n0 nl cuts perms nx s (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem chkBrNotA_ok {R : List Nat} {T0 : Nat} {t : TabsA} {k : Nat} {next : List (List Nat)} {s : List Nat}
    {a : Nat} {ja : Bool} {mU mM : Nat} {prefWs bsWs hs hs' extra : List Nat}
    (hT0 : T0 < 2 ^ 64) (ha_lt : a < 2 ^ 64) (ht : TabsPA R T0 t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T0) k (sx.map W).toFinset)
    (nk : (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).Nodup)
    (rlen_eq : s.length - 1 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + bl ja ≤ k)
    (hmc : KMaskCovA t.mts t.xts mU mM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).toFinset)
    (hbr : chkBrNotA (2 ^ (t.mts.length * t.xts.length) - 1) T0 k (s.length - 1)
      t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next)
      prefWs bsWs a (Nat.xor full a) ja mU mM hs = some hs') :
    ImpossibleA (W T0) k (kidOneW (prefWs ++ bsWs) a (Nat.xor full a) ja).toFinset := by
  have hz_lt : Nat.xor full a < 2 ^ 64 := Nat.xor_lt_two_pow (by decide : full < 2 ^ 64) ha_lt
  unfold chkBrNotA at hbr; dsimp only at hbr
  have hlt_f : Nat.blt k (Nat.add (s.length - 1) (bl ja)) = false := by
    rw [rlen_eq]; exact Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
  simp only [hlt_f, Bool.false_eq_true, ↓reduceIte] at hbr
  cases heq : Nat.beq k (Nat.add (s.length - 1) (bl ja))
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hmu : Nat.beq mU (2 ^ (t.mts.length * t.xts.length) - 1)
    · rw [← hefin]; exact killMaskU_sound ht.2.2.1 ht.2.2.2 hmc.1 hmu hmc.2.2.1
    · simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a (Nat.xor full a) ja h
        · rw [hi] at hbr; cases hbr
        · exact hintNot_soundA ht hn nk hi
  · simp only [heq, ↓reduceIte] at hbr
    cases hmm : Nat.beq mM (2 ^ (t.mts.length * t.xts.length) - 1)
    · have hkl : (kidOneRaw (prefWs ++ bsWs) a (Nat.xor full a) ja).length = k + 1 := by
        have := Nat.eq_of_beq_eq_true heq; rw [rlen_eq] at this
        cases ja <;> simp only [kidOneRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons, Nat.add_eq] at this ⊢ <;> omega
      rw [← kidOneRaw_fin]
      refine killMaskM_sound (kidOneRaw_nd nk) hkl ht.2.2.1 ht.2.2.2 hmc.2.1 hmm fun i j hi hj w hw hm => ?_
      have hmem : W w ∈ (((prefWs ++ bsWs) ++ extra).map W).toFinset := by
        rw [hefin, ← kidOneRaw_fin]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
      obtain ⟨w', hw', ew⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have htb_eq : ∀ p < 64, w.testBit p = w'.testBit p := fun p hp => by
        have := congrArg (bit ⟨p, hp⟩) ew; rw [bit_W, bit_W] at this; exact this.symm
      have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
      have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
      simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
      rw [htb_eq _ hpi.1, htb_eq _ hqj.1]
      exact hmc.2.2.2 i j hi hj w' hw' hm
    · simp only [hmm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hk0 : Nat.beq k 0
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs with
        | nil => cases hbr
        | cons h hs'' =>
          dsimp only at hbr
          cases hi : hintOKNotA k t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) (prefWs ++ bsWs) a (Nat.xor full a) ja h
          · rw [hi] at hbr; cases hbr
          · exact hintNot_soundA ht hn nk hi
      · simp only [hk0, ↓reduceIte] at hbr
        have ek0 : k = 0 := Nat.eq_of_beq_eq_true hk0
        have eneed : (prefWs ++ bsWs).length + bl ja = 0 := by have := Nat.eq_of_beq_eq_true heq; rw [ek0, rlen_eq] at this; omega
        cases hzt : Nat.beq (Nat.xor full a) T0
        · have hne : Nat.xor full a ≠ T0 := fun h => by rw [h, Nat.beq_refl] at hzt; exact Bool.noConfusion hzt
          have hja : ja = false := by cases ja; rfl; simp only [bl, Bool.cond_true] at eneed; omega
          have hnil : prefWs ++ bsWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ek0 hja; rw [hnil]; exact impossibleA_zero_ne hT0 hz_lt hne
        · rw [hzt] at hbr; simp only [↓reduceIte] at hbr; cases hbr
theorem goNotA_ok {allM T k rlenU n0 nl : Nat} {cuts : List (List CutV)} {perms : List (List Nat)} {nx : List (List (List Nat))}
    {s P Q : List Nat} :
    ∀ (ws : List WIA) (wsWs prefWs : List Nat) (prefU prefM : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → (∀ x ∈ ws, WInvA P Q x) → KMaskCovA P Q prefU prefM prefWs →
    goNotA allM T k rlenU n0 nl cuts perms nx s prefWs ws wsWs (suffOrA ws) prefU prefM hs = some hs_out →
    ∀ x ∈ ws, ∃ (pW bW : List Nat) (kRU kRM : Nat) (hs' hs_r : List Nat),
      (x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ KMaskCovA P Q kRU kRM (pW ++ bW) ∧
      (if Nat.beq (Nat.xor full x.1) 0 || Nat.beq (Nat.xor full x.1) full || mem1 (Nat.xor full x.1) s then some hs'
       else
         let kzU := x.2.2.2.2.1
         let kzM := Nat.land (Nat.sub allM x.2.1) x.2.2.1
         let mU0 := Nat.lor kRU kzU
         let mM0 := Nat.lor kRM kzM
         match chkBrNotA allM T k rlenU n0 nl cuts perms nx pW bW x.1 (Nat.xor full x.1) true (Nat.lor mU0 x.2.2.2.2.1) (Nat.lor mM0 x.2.2.2.2.2) hs' with
         | none => none
         | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx pW bW x.1 (Nat.xor full x.1) false mU0 mM0 hs1) = some hs_r := by
  intro ws; induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefU prefM hs hs_out hwsWs hws hkP hgo x hx
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInvA P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInvA P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      have hsuf := suffOrA_ok P Q tl htl
      unfold goNotA at hgo
      cases hst : suffOrA tl with
      | nil =>
        have : ∀ l : List WIA, suffOrA l ≠ [] := fun l => by
          cases l with | nil => decide | cons _ tl => unfold suffOrA; cases suffOrA tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOrA (hd :: tl) = (Nat.lor hd.2.2.2.2.1 sf.1, Nat.lor hd.2.2.2.2.2 sf.2) :: sf :: sfs := by unfold suffOrA; rw [hst]
        rw [hsuf_eq] at hgo; dsimp only at hgo
        have hsf_cov : KMaskCovA P Q sf.1 sf.2 (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCovA_lor hkP hsf_cov
        cases hstep : (if Nat.beq (Nat.xor full hd.1) 0 || Nat.beq (Nat.xor full hd.1) full || mem1 (Nat.xor full hd.1) s then some hs
            else
              let kzU := hd.2.2.2.2.1
              let kzM := Nat.land (Nat.sub allM hd.2.1) hd.2.2.1
              let mU0 := Nat.lor (Nat.lor prefU sf.1) kzU
              let mM0 := Nat.lor (Nat.lor prefM sf.2) kzM
              match chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs tlWs hd.1 (Nat.xor full hd.1) true (Nat.lor mU0 hd.2.2.2.2.1) (Nat.lor mM0 hd.2.2.2.2.2) hs with
              | none => none
              | some hs1 => chkBrNotA allM T k rlenU n0 nl cuts perms nx prefWs tlWs hd.1 (Nat.xor full hd.1) false mU0 mM0 hs1) with
        | none => rw [hstep] at hgo; cases hgo
        | some hs1 =>
          rw [hstep] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨prefWs, tlWs, Nat.lor prefU sf.1, Nat.lor prefM sf.2, hs, hs1, ?_, ?_, hstep⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCovA P Q (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCovA_lor (kmCovA_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2.2.1 prefU = Nat.lor prefU hd.2.2.2.2.1 from Nat.or_comm _ _,
                   show Nat.lor hd.2.2.2.2.2 prefM = Nat.lor prefM hd.2.2.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goNotA allM T k rlenU n0 nl cuts perms nx s (hd.1 :: prefWs) tl tlWs (suffOrA tl) (Nat.lor prefU hd.2.2.2.2.1) (Nat.lor prefM hd.2.2.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hp', hk', hst'⟩ := ih tlWs (hd.1 :: prefWs) _ _ hs1 hs_out htlWs htl hkP' hgo'' x hx
            refine ⟨pW, bW, kRU, kRM, hs', hs_r, hp'.trans ?_, hk', hst'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
theorem stStepA {R T E t k next s hs hs_out} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset)
    (h : stOKA T k t.cuts.length next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) t.perms (toC16 next) s hs = some hs_out) :
    ImpossibleA (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOKA_ok hB
  unfold stOKA at h; dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := fun hm => by
      obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWIA (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInvA t.mts t.xts x := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact wInvA_mk t.mts t.xts (lt w hw)
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    cases hgoA : goAKA (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) T k (s.length - 2)
        t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) s [] winfo s (suffOrA winfo) 0 0 hs with
    | none => rw [hgoA] at h; cases h
    | some hs1 =>
      rw [hgoA] at h; dsimp only at h
      rw [allM_eq] at hgoA h
      apply enum_stepA ndW hTm
      · intro hlen_ws a' ha' ka fresh hprop hlen
        rw [List.length_map] at hlen_ws
        have hblt_f : Nat.blt (Nat.add k 1) s.length = false := Bool.eq_false_iff.mpr fun h => by simp only [Nat.blt_eq, Nat.add_eq] at h; omega
        simp only [hblt_f, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        rw [← hfst] at ham
        obtain ⟨xa, hxa, exa⟩ := List.mem_map.mp ham
        obtain ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hstep⟩ :=
          goNotA_ok winfo s [] 0 0 hs1 hs_out hfst.symm hwinfo (kmCovA_zero t.mts t.xts) h xa hxa
        rw [hfst, List.nil_append, exa] at hperm
        rw [exa] at hstep
        have hns := not_skip_of (W_not a ▸ hprop.1) (W_not a ▸ hprop.2) (W_not a ▸ fresh)
        simp only [hns, Bool.false_eq_true, ↓reduceIte] at hstep
        have hxa' : WInvA t.mts t.xts (a, xa.2.1, xa.2.2.1, xa.2.2.2.1, xa.2.2.2.2.1, xa.2.2.2.2.2) := exa ▸ hwinfo xa hxa
        have hkz : KMaskCovA t.mts t.xts xa.2.2.2.2.1 (Nat.land (Nat.sub (2 ^ (t.mts.length * t.xts.length) - 1) xa.2.1) xa.2.2.1) [Nat.xor full a] := by
          refine kzA_cov hxa'.2.2.2.1 (Nat.and_lt_two_pow _ hxa'.2.1) fun i j hi hj => ?_
          have hpi := List.all_eq_true.mp ht.2.2.1 t.mts[i] (List.getElem_mem hi)
          have hqj := List.all_eq_true.mp ht.2.2.2 t.xts[j] (List.getElem_mem hj)
          simp only [Bool.and_eq_true, Nat.blt_eq] at hpi hqj
          have hfp : full.testBit t.mts[i] = true := by
            have := bit_W ⟨t.mts[i], hpi.1⟩ full; rw [W_full, bit_one] at this; exact this.symm
          have hfq : full.testBit t.xts[j] = true := by
            have := bit_W ⟨t.xts[j], hqj.1⟩ full; rw [W_full, bit_one] at this; exact this.symm
          have hlt_ij : i * t.xts.length + j < t.mts.length * t.xts.length :=
            calc i * t.xts.length + j < i * t.xts.length + t.xts.length := Nat.add_lt_add_left hj _
              _ = (i + 1) * t.xts.length := by rw [Nat.succ_mul]
              _ ≤ t.mts.length * t.xts.length := Nat.mul_le_mul_right _ hi
          have hinv := hxa'.2.2.2.2.2.2 i j hi hj
          rw [tb_land, sub_allM_tb hxa'.1 hlt_ij, hinv.1, hinv.2.1, hinv.2.2.2.1, tb_xor, tb_xor, hfp, hfq]
          exact ⟨by cases a.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> rfl,
                 by cases a.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> rfl⟩
        have rp : ((s.map W).erase (W a)).Perm ((pW ++ bW).map W) := by
          have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1; exact e1.symm
        have rlen_eq : s.length - 1 = (pW ++ bW).length := by have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
        have lenr : ((s.map W).erase (W a)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
        have fits : (pW ++ bW).length + bl ka ≤ k := by
          have h' := hlen; unfold childOne at h'
          cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
        have ndp : ((a :: (pW ++ bW)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
        simp only [List.map_cons, List.nodup_cons] at ndp
        have nk : (kidOneW (pW ++ bW) a (Nat.xor full a) ka).Nodup := by
          refine List.nodup_cons.mpr ⟨fun hm => (W_not a ▸ fresh) ((hperm.map W).mem_iff.mp ?_), kept_nd ka _ _ ndp.2 ndp.1⟩
          rcases mem_kept hm with h' | h'; rw [h']; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ h'
        rw [Nat.add_sub_cancel]
        have heq : (childOne (s.map W) (W a) ka).toFinset = (kidOneW (pW ++ bW) a (Nat.xor full a) ka).toFinset := by
          unfold childOne kidOneW; rw [W_not]; ext v; cases ka <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
        rw [heq]
        cases h1 : chkBrNotA (2 ^ (t.mts.length * t.xts.length) - 1) T k (s.length - 1) t.cuts.length next.length (toC16 t.cuts) t.perms (toC16 next) pW bW a (Nat.xor full a) true
            (Nat.lor (Nat.lor kRU xa.2.2.2.2.1) xa.2.2.2.2.1) (Nat.lor (Nat.lor kRM (Nat.land (Nat.sub (2 ^ (t.mts.length * t.xts.length) - 1) xa.2.1) xa.2.2.1)) xa.2.2.2.2.2) hs' with
        | none => rw [h1] at hstep; cases hstep
        | some hs2 =>
          rw [h1] at hstep; dsimp only at hstep
          cases ka
          · exact chkBrNotA_ok b.1 hxa'.2.2.2.2.2.1 ht hn nk rlen_eq fits (kmCovA_lor hkR hkz) (kidOneW_append_fin (pW ++ bW) a (Nat.xor full a) false) hstep
          · exact chkBrNotA_ok b.1 hxa'.2.2.2.2.2.1 ht hn nk rlen_eq fits (by have hc := kmCovA_lor (kmCovA_lor hkR hkz) (kmCovA_single hxa'); rwa [List.append_assoc] at hc) (kidOneW_append_fin (pW ++ bW) a (Nat.xor full a) true) h1
      · intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
        obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
        obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
        have hac : a ≠ c := fun h => hab (by rw [h])
        rw [← hfst] at ham hcm
        obtain ⟨xa, hxa, exa⟩ := List.mem_map.mp ham
        obtain ⟨xc, hxc, exc⟩ := List.mem_map.mp hcm
        have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
        have hpairs := goAKA_ok winfo s [] 0 0 hs hs1 hfst.symm hwinfo (kmCovA_zero t.mts t.xts) hgoA xa hxa xc hxc hne_xc
        rw [Nat.add_sub_cancel]
        rcases hpairs with ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRU, kRM, hs', hs_r, hperm, hkR, hpk⟩
        · rw [hfst, List.nil_append, exa, exc] at hperm; rw [exa, exc] at hpk
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
            have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
          have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
            have h' := hlen; unfold childTwo at h'
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
          have r := pairKillA_ok b.1 ht hn ndW hd hperm fits (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hkR (W_nbA d a c ▸ fresh) (W_nbA d a c ▸ hprop.1) (W_nbA d a c ▸ hprop.2) hpk
          have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nbA d a c) ka kb).toFinset := by
            unfold childTwo kidW; rw [W_nbA]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
          rw [e]; exact r
        · rw [hfst, List.nil_append, exa, exc] at hperm; rw [exa, exc] at hpk
          have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
            have e := ((List.Perm.swap _ _ _).trans hperm).map W
            have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
            have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
          have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
          have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
            have h' := hlen; unfold childTwo at h'
            cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr, bl, Bool.cond_true, Bool.cond_false] at h' ⊢ <;> omega
          have hW : W (nbA d c a) = bin d (W a) (W c) := by rw [W_nbA, bin_comm]
          have r := pairKillA_ok b.1 ht hn ndW hd hperm fits (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
          have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nbA d c a) kb ka).toFinset := by
            unfold childTwo kidW; rw [W_nbA, bin_comm]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
          rw [e]; exact r
theorem levelLoopA_ok {R T E t k next} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hn : ∀ sx ∈ next, ImpossibleA (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoopA T k t.cuts.length next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) t.perms (toC16 next) Ws hs = true →
    LevelNA T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoopA at hl
    cases h1 : stOKA T k t.cuts.length next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStepA hB ht hn h1
      · exact levelLoopA_ok hB ht hn ss hs' hl st hst
def cfgChkA (t : TabsA) (n0 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) && Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) && Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfgA (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : TabsA)
    (n0 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) : Prop :=
  baseOKA T R E = true ∧ TabsPA R T t ∧ n0 = t.cuts.length ∧ M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧ blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧ allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧ cuts = toC16 t.cuts
theorem mkDagCfgA {R T E t n0 blkM M N pow2N repM allM PM QM} (hB : baseOKA T R E = true) (ht : TabsPA R T t)
    (hc : cfgChkA t n0 blkM M N pow2N repM allM PM QM = true) :
    DagCfgA R T E t n0 blkM M N pow2N repM allM PM QM (toC16 t.cuts) := by
  simp only [cfgChkA, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN,
    Nat.eq_of_beq_eq_true hpow, Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep,
    Nat.eq_of_beq_eq_true hall, hPM, hQM, rfl⟩
theorem levelStepA_fast {R T E t k next Wpart n0 nl blkM M N pow2N repM allM PM QM cuts nx}
    (hs : List Nat) (hC : DagCfgA R T E t n0 blkM M N pow2N repM allM PM QM cuts)
    (hI : LevelNA T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoopA T k n0 nl blkM pow2N repM allM PM QM cuts t.perms nx Wpart hs = true) :
    LevelNA T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts⟩ := hC
  subst e0 epow eblk erep eall ePM eQM ecuts hnl hnx
  exact levelLoopA_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat := match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def unpack32 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let lo := Nat.mod w 18446744073709551616
    let hi := Nat.div w 18446744073709551616
    unpack16 [lo, hi] ++ unpack32 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 8 then let h := get16D pal b; rdNib pal h n bs (h :: acc)
    else if Nat.beq b 8 then let h := Nat.add prev 1; rdNib pal h n bs (h :: acc)
    else if Nat.blt b 11 then
      match bs with
      | x :: rest => let h := get16D pal (Nat.add 8 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)); rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 11 then
      match bs with
      | x :: rest => let h := Nat.add prev (Nat.add x 2); rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 12 then
      match bs with
      | n0 :: n1 :: n2 :: rest2 => let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))); rdNib pal h n rest2 (h :: acc)
      | _ => acc.reverse
    else if Nat.beq b 13 then
      match bs with
      | a :: b2 :: rest2 => let h := get16D pal (Nat.add 40 (Nat.add (Nat.mul 16 a) b2)); rdNib pal h n rest2 (h :: acc)
      | _ => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 => rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 14 then
          match rest with
          | b2 :: rest2 => let h := get16D pal (Nat.add 296 (Nat.add (Nat.mul 16 a) b2)); rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 => let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))))); rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 => let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0))))))))); rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack32 ws) []
def decOne (wt : List (List Nat)) (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, x => get16D wt (Nat.sub (Nat.mod x base) 1) :: decOne wt base f (Nat.div x base)
def decSt (wt : List (List Nat)) (base : Nat) (xs : List Nat) : List (List Nat) :=
  xs.map (decOne wt base 12)
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p; unfold PEqualNP.MetaComplexity.tableIndex; rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := fun k => by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]; omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r); rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := fun r => by rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0; set a1 := bif b1 then 1 else 0; set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0; set a4 := bif b4 then 1 else 0; set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) : sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x; rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem tooSmall_aon {T V : Nat} {E} (hB : baseOKA T [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowNA [0, 1, 2, 3, 4, 5] T V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have b := baseOKA_ok hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable T r).symm)
  have out := get_repA (execute C.gates theInputs) C.output
  rw [goalEq] at out
  obtain ⟨k, u, S, hk, run, sub⟩ := extractA C.gates theInputs legal b.2.2.2 (out.resolve_right (fun hn => hn b.2.2.2))
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.1 a (List.mem_toFinset.mp ha); exact raw_requiredA run theInputs a sub r s hd iso
  have steps := list_runA (eq ▸ run) theInputs b.2.1 rfl
  obtain ⟨q, bank, built, hit, _⟩ := contractionA (observe_proper b.2.2.2) steps (theInputs.map observe) ReachA.start (fun _ h => Or.inl h)
  have bound := hf q bank built hit
  omega
def W_tab : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffff0000ffff,0xf0f0f0f0f0f0f0f,0xffccffccffccffcc,0x3333333333333333,0x5555555555555555,0xffffaaaaffffaaaa,0x33003300330033,0xa0a0a0a0a0a0a0a0,0xfcfcfcfcfcfcfcfc,0xff00ff00ff00ff,0x8888888888888888],[0xc0c0c0c0c0c0c0c0,0xfffff0f0fffff0f0,0xffcc0000ffcc0000,0xeeeeeeeeeeeeeeee,0xcc00cc00cc00cc00,0xfafafafafafafafa,0xf0f0fffff0f0ffff,0xffffccccffffcccc,0xccccffffccccffff,0xf0f00000f0f00000,0xf0f00000f0f0000,0xffa0ffa0ffa0ffa0,0xfffcfffcfffcfffc,0xf0f0a0a0f0f0a0a0,0x3333000033330000,0xffeeffeeffeeffee],[0xffffffccffffffcc,0xaaaa0000aaaa0000,0xffaaffaaffaaffaa,0x555500005555,0xfff0ff00fff0ff00,0xcfcfcfcfcfcfcfcf,0xa0a0ffffa0a0ffff,0x303030303030303,0x8888aaaa8888aaaa,0x2222222222222222,0x3030303030303030,0xf0f0a0a0f0f0a0a,0xf000f000f000f000,0xaa00aa00aa00aa00,0xfff0fff0fff0fff0,0xffffa0a0ffffa0a0],[0xa0a0aaaaa0a0aaaa,0xbbbbaaaabbbbaaaa,0xaaaaffffaaaaffff,0xffccff00ffccff00,0xf3f3f3f3f3f3f3f3,0x3300330033003300,0xaa88aa88aa88aa88,0xc0c0c0c0c0c0c0c,0xdddddddddddddddd,0xffc0ffc0ffc0ffc0,0xcccc0000cccc0000,0xf0fff0fff0fff0ff,0xf000f000f000f00,0x3333222233332222,0x5555000055550000,0xa0a0a0a0a0a0a0a],[0xffcc0000ffcc,0x33ff33ff33ff33ff,0xffff0033ffff0033,0xfc00fc00fc00fc00,0xfcf0fcf0fcf0fcf0,0xfffcf0f0fffcf0f0,0xaaaa0000aaaa,0x3333303033333030,0xff88ff88ff88ff88,0xafafaaaaafafaaaa,0xf0c0f0c0f0c0f0c0,0xccffccffccffccff,0x333300003333,0xa8a8a8a8a8a8a8a8,0xa2a2a2a2a2a2a2a2,0xbbaabbaabbaabbaa],[0xf0c0f0c0f0c0f0c,0xddddccccddddcccc,0xcfcfcccccfcfcccc,0x3300ff003300ff,0xf0f3f0f3f0f3f0f3,0xf8f8f8f8f8f8f8f8,0xfffc0000fffc0000,0xf00ff000f00ff,0xffffeeeeffffeeee,0xffecffecffecffec,0xfff0ffa0fff0ffa0,0x33ffff0033ffff,0xbbbbbbbbbbbbbbbb,0xff33ff33ff33ff33,0xaeaeaeaeaeaeaeae,0xecececececececec],[0xffeeaaaaffeeaaaa,0xccccddddccccdddd,0xfffcffccfffcffcc,0x5f5f5f5f5f5f5f5f,0xaabbaabbaabbaabb,0xf0f00000f0f,0xb0b0b0b0b0b0b0b0,0xff22ff22ff22ff22,0xffccf0c0ffccf0c0,0x5f5f00005f5f,0xff0cff0cff0cff0c,0xff00ffaaff00ffaa,0xc0c0ffffc0c0ffff,0xf0f00000f0f0,0xf3f3f0f0f3f3f0f0,0xff88ffaaff88ffaa],[0xf0a0f0a0f0a0f0a,0xa0ffa0ffa0ffa0ff,0xa0aaa0aaa0aaa0aa,0xafaaafaaafaaafaa,0xfcccfcccfcccfccc,0xee00ee00ee00ee00,0xccc0ccc0ccc0ccc0,0xfefefefefefefefe,0x5f005f005f005f,0xffa0ffaaffa0ffaa,0xcccc8888cccc8888,0xcccccfcfcccccfcf,0xffccaa88ffccaa88,0xfcfc0000fcfc0000,0xffccffffffccffff,0xfcfcf0f0fcfcf0f0],[0x88aa88aa88aa88aa,0xc8c8c8c8c8c8c8c8,0xfa00fa00fa00fa00,0xeecceecceecceecc,0xfaf0faf0faf0faf0,0xcececececececece,0x77007700770077,0xa0b3a0b3a0b3a0b3,0xf0f0f5f5f0f0f5f5,0x3f003f003f003f,0xf0f30033f0f30033,0xfffffafafffffafa,0x505050505050505,0xf0f5f5f0f0f5f5f,0x5544554455445544,0xfcfcccccfcfccccc],[0xf0fffff0f0fffff,0x1111111111111111,0xc0ccc0ccc0ccc0cc,0xcfcccfcccfcccfcc,0xbabababababababa,0xfac8fac8fac8fac8,0x3232323232323232,0xaaffaaffaaffaaff,0x8888dddd8888dddd,0x5f5f00005f5f0000,0xfffcff00fffcff00,0xafaeafaeafaeafae,0x4444555544445555,0x8888ffff8888ffff,0xfafa0000fafa0000,0x33000000330000],[0x7777555577775555,0xafafafafafafafaf,0x5050505050505050,0xf5f5f5f5f5f5f5f5,0xffff0f0fffff0f0f,0xc0c0f0f0c0c0f0f0,0xff30ff30ff30ff30,0xf030f030f030f030,0xaa22aa22aa22aa22,0x8800880088008800,0xcc88cc88cc88cc88,0xf0a0f0a0f0a0f0a0,0xf2f2f2f2f2f2f2f2,0x3333323233333232,0x5050555550505555,0xffccffeeffccffee],[0xaa88aaaaaa88aaaa,0xaabbaaaaaabbaaaa,0xf300f300f300f3,0xfcfcfffffcfcffff,0xffa8ffa8ffa8ffa8,0xffee0000ffee0000,0x3000300030003,0x3300000033,0xf5f4f5f4f5f4f5f4,0xf5f5f0f0f5f5f0f0,0xffff0a0affff0a0a,0xf0f0fafaf0f0fafa,0xfff0ffc0fff0ffc0,0xa0affff0a0affff,0xb0b0a0a0b0b0a0a0,0xcfcf0000cfcf0000],[0x5f5f55555f5f5555,0xeeee0000eeee0000,0xa0a00000a0a00000,0xfafaf0f0fafaf0f0,0xfffffcfcfffffcfc,0xfafaaaaafafaaaaa,0xf0f0c0c0f0f0c0c0,0xeaeaeaeaeaeaeaea,0xb0b0b0b0b0b0b0b,0x88ff88ff88ff88ff,0xe0e0e0e0e0e0e0e,0xb3b3b3b3b3b3b3b3,0xbb33bb33bb33bb33,0x3322332233223322,0xc0ffc0ffc0ffc0ff,0xfcfffcfffcfffcff],[0xeeaaeeaaeeaaeeaa,0xc000c000c000c000,0xc000c000c000c00,0xf333f333f333f333,0x3330333033303330,0xf300f300f300f300,0xf3f0f3f0f3f0f3f0,0x13001300130013,0xc0c0d5d5c0c0d5d5,0x300ff000300ff,0x3003300030033,0x2222333322223333,0x3030333330303333,0xa0b0a0b0a0b0a0b0,0xaabaaabaaabaaaba,0xa0a2a0a2a0a2a0a2],[0xfff8fff8fff8fff8,0xffe0ffe0ffe0ffe0,0xffec0000ffec0000,0xffffffa0ffffffa0,0xffa0ff00ffa0ff00,0xffcca080ffcca080,0xfffefffefffefffe,0xffffffeeffffffee,0xffccff88ffccff88,0xffeaffeaffeaffea,0xffffffc0ffffffc0,0xfaf8faf8faf8faf8,0xffffaa88ffffaa88,0x11001100110011,0xfffffffcfffffffc,0xdcdcdcdcdcdcdcdc],[0xffff0022ffff0022,0x22002200220022,0xffff0030ffff0030,0x30003000300030,0xfffcfff0fffcfff0,0xfffaffaafffaffaa,0xff44ff44ff44ff44,0xffff2222ffff2222,0xc0cffff0c0cffff,0xcccceeeecccceeee,0xaaaaeeeeaaaaeeee,0xff00ffccff00ffcc,0xffff8888ffff8888,0xe0e0e0e0e0e0e0e0,0xeeeecccceeeecccc,0xfcfcececfcfcecec],[0xffffc0c0ffffc0c0,0xccccc0c0ccccc0c0,0xeeeeaaaaeeeeaaaa,0xdddd0000dddd0000,0xf5f50000f5f50000,0xf4f4f4f4f4f4f4f4,0x4444444444444444,0xcccc0000cccc,0xf0f0fcfcf0f0fcfc,0xffff5555ffff5555,0xc3c3c3c3c3c3c3c3,0x33cc33cc33cc33cc,0x22ff22ff22ff22ff,0x30ff30ff30ff30ff,0xf030f030f030f03,0xf800f800f800f800],[0x707070707070707,0xf888f888f888f888,0xfef0fef0fef0fef0,0x11ff11ff11ff11ff,0xeee0eee0eee0eee0,0xec00ec00ec00ec00,0x1313131313131313,0xeca0eca0eca0eca0,0xc800c800c800c800,0x3737373737373737,0xfeccfeccfeccfecc,0x5ff05ff05ff05ff,0xfefcfefcfefcfefc,0x1133113311331133,0xc8c0c8c0c8c0c8c0,0x50f050f050f050f],[0xeac0eac0eac0eac0,0xfca8fca8fca8fca8,0xfcf8fcf8fcf8fcf8,0x3377337733773377,0x3ff03ff03ff03ff,0x300030003000300,0x30f030f030f030f,0xf3fff3fff3fff3ff,0x333033303330333,0x333f333f333f333f,0xbb00bb00bb00bb00,0x88cc88cc88cc88cc,0x33ffcc0033ffcc,0xa0b0a0b0a0b0a0b,0x5051505150515051,0xffdd0000ffdd],[0x22ffff0022ffff,0xffcf0000ffcf,0x30ffff0030ffff,0x33aabb0033aabb,0x33001100330011,0xb0b0a0a0b0b0a0a,0xffa0ffffffa0ffff,0x5f5f0a0a5f5f0a0a,0xa0a0f5f5a0a0f5f5,0xffeca0a0ffeca0a0,0xaabb0033aabb0033,0x8080aaaa8080aaaa,0xa8a8aaaaa8a8aaaa,0x3333330033333300,0xffff0f0cffff0f0c,0xaabb0000aabb0000],[0xf0f30000f0f30000,0xaa88ffccaa88ffcc,0xffccfffcffccfffc,0xf0c0ffccf0c0ffcc,0xf0f0fffcf0f0fffc,0xf003f000f003f,0xf0ff0f00f0ff0f0,0x2222ffff2222ffff,0x5151515151515151,0xff0c0000ff0c0000,0x3030ffff3030ffff,0xf0fcfcf0f0fcfcf,0xf0f03030f0f0303,0xffffff88ffffff88,0xf0f0e0e0f0f0e0e0,0xffeeffccffeeffcc],[0xfcfca8a8fcfca8a8,0xfcfcf8f8fcfcf8f8,0xfaeafaeafaeafaea,0xfffff0c0fffff0c0,0xffeeffaaffeeffaa,0xf0f0c0c0f0f0c0c,0xffccffc0ffccffc0,0xffff3030ffff3030,0xafaf0000afaf0000,0xffff0c0cffff0c0c,0xa0a0f0f0a0a0f0f0,0xccccfcfcccccfcfc,0x5555ffff5555ffff,0xaaaa8888aaaa8888,0xaaaaa0a0aaaaa0a0,0xffffffff00000000]]

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3 : List (List Nat) := decSt W_tab 353 [0x5b706]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 4 := lowSearchA s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 9910603678816504201
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[[],[0]],[0,3,7],[1,2,4,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [1,8,128]
def s1_QM : List Nat := [2,4,16,32,64]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,4,1,2]]
def s1_d_3 : List (List Nat) := decSt W_tab 353 [0x29d759,0x5b5ad,0x3ceea]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 3 = s1_d_3.length := by decide +kernel
def s1_d_4 : List (List Nat) := decSt W_tab 353 [0x5b706]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelNA s1_T 4 s1_d_4 := levelStepA_fast (nl := 3) (nx := s1_x_3) (decHints s1_P 5 [0x83810]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 5 := lowSearchA s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 10055284024492657547
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[],[0,1,3,7],[2,4,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [1,2,8,128]
def s2_QM : List Nat := [4,16,32,64]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := decSt W_tab 353 [0x5b706]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 4 := lowSearchA s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 1880844493789993498
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,8,16]
def s3_QM : List Nat := [1,4,32,64,128]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3,4]]
def s3_d_2 : List (List Nat) := decSt W_tab 353 [0x4eb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelNA s3_T 2 s3_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_2 : 1 = s3_d_2.length := by decide +kernel
def s3_d_3 : List (List Nat) := decSt W_tab 353 [0x5cfd8,0x5cbb5,0x5b70f,0x5b5ad,0x3ceea]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 1) (nx := s3_x_2) (decHints s3_P 1 [0]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 5 = s3_d_3.length := by decide +kernel
def s3_d_4 : List (List Nat) := decSt W_tab 353 [0x5b706]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 5) (nx := s3_x_3) (decHints s3_P 5 [0x88880]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 5 := lowSearchA s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 2170205185142300190
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceDA := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16]
def s4_QM : List Nat := [1,32,64,128]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[1,0,4,6,2,3]]
def s4_d_2 : List (List Nat) := decSt W_tab 353 [0x4b5,0x1b9b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelNA s4_T 2 s4_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 2 = s4_d_2.length := by decide +kernel
def s4_d_3 : List (List Nat) := decSt W_tab 353 [0x5cfd8,0x437,0x5b5ad,0x3ceea]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 3 [0x81]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 4 = s4_d_3.length := by decide +kernel
def s4_d_4 : List (List Nat) := decSt W_tab 353 [0x5b706]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 4) (nx := s4_x_3) (decHints s4_P 6 [0x843021]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 5 := lowSearchA s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 139050760241283566
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SlicePropA s5_R s5_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s5_B s3_B s3_L (by decide +kernel)
def s5_Z : List SliceDA := [(6148914691236517205,5,[1,2,3])]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64,128,256]
def s5_QM : List Nat := [1,16,512,1024,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := decSt W_tab 353 [0xa82778a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelNA s5_T 5 s5_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 2 [0x7e0]) s5_cfg (LevelNA_nil s5_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 6 := lowSearchA s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 4485090715960753726
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceDA := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32]
def s6_QM : List Nat := [1,64,128]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,3,1,5,2]]
def s6_d_3 : List (List Nat) := decSt W_tab 353 [0x5cfd9,0x5b70f,0x3ceea]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 3 = s6_d_3.length := by decide +kernel
def s6_d_4 : List (List Nat) := decSt W_tab 353 [0x5b706]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 3) (nx := s6_x_3) (decHints s6_P 5 [0x43210]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 5 := lowSearchA s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 9476562641788044163
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceDA := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[],[1]],[0,1,7],[2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [1,2,128]
def s7_QM : List Nat := [4,8,16,32,64]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,3,1,5,2]]
def s7_d_3 : List (List Nat) := decSt W_tab 353 [0x5b715,0x5b70f,0x3ceea]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelNA s7_T 3 s7_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 3 = s7_d_3.length := by decide +kernel
def s7_d_4 : List (List Nat) := decSt W_tab 353 [0x5b706]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 3) (nx := s7_x_3) (decHints s7_P 5 [0x43210]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 5 := lowSearchA s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 170576438676554334
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SlicePropA s8_R s8_T (71777214294589695,5,[1,0,2]) := mkSliceA (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SlicePropA s8_R s8_T (3689348814741910323,5,[0,3,2]) := mkSliceA (w := 0) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceDA := [(1085102592571150095,4,[0,1,3]),(71777214294589695,5,[1,0,2]),(3689348814741910323,5,[0,3,2])]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(2,[]),(2,[(2,0,0)]),(1,[(2,1,0)]),(2,[(2,2,0)]),(1,[(2,2,0)]),(1,[])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,64,512]
def s8_QM : List Nat := [1,32,128,256,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 8 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[2,7,0,1,8,10,9,3,4,5,6,11,12]]
def s8_d_4 : List (List Nat) := decSt W_tab 353 [0xa97633f,0xa827650,0xa809bd7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 3 = s8_d_4.length := by decide +kernel
def s8_d_5 : List (List Nat) := decSt W_tab 353 [0xeafb94fe0,0xa976336,0xe7de6d554,0xa827793,0xa808f6e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelNA s8_T 5 s8_d_5 := levelStepA_fast (nl := 3) (nx := s8_x_4) (decHints s8_P 17 [0x8195020958043624382]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 5 = s8_d_5.length := by decide +kernel
def s8_d_6 : List (List Nat) := decSt W_tab 353 [0xa82778a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelNA s8_T 6 s8_d_6 := levelStepA_fast (nl := 5) (nx := s8_x_5) (decHints s8_P 21 [0x11ab200851100600114200]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 7 := lowSearchA s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 11212726789901884315
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceDA := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[]],[0,1,3,4,7],[2,5,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [1,2,8,16,128]
def s9_QM : List Nat := [4,32,64]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3,4]]
def s9_d_2 : List (List Nat) := decSt W_tab 353 [0x310]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelNA s9_T 2 s9_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_2 : 1 = s9_d_2.length := by decide +kernel
def s9_d_3 : List (List Nat) := decSt W_tab 353 [0x3cef0,0x1aa151,0x5b70f,0x5b5ad,0x3ceea]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelNA s9_T 3 s9_d_3 := levelStepA_fast (nl := 1) (nx := s9_x_2) (decHints s9_P 1 [0]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 5 = s9_d_3.length := by decide +kernel
def s9_d_4 : List (List Nat) := decSt W_tab 353 [0x5b706]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 5) (nx := s9_x_3) (decHints s9_P 5 [0x88880]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 5 := lowSearchA s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 9497673587168805838
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SlicePropA s10_R s10_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SlicePropA s10_R s10_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SlicePropA s10_R s10_T (1085102592571150095,5,[0,1,3]) := mkSliceA (w := 0) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceDA := [(6148914691236517205,5,[1,2,3]),(18374966859414961920,5,[0,1,2]),(12297829382473034410,5,[1,2,3]),(1085102592571150095,5,[0,1,3])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,1)]),(2,[]),(3,[(1,0,1)]),(1,[(2,1,0)]),(0,[(2,0,0)]),(3,[(2,1,0)]),(2,[(2,0,0)]),(1,[(0,0,2)]),(1,[]),(0,[(2,2,0)]),(3,[(2,2,0)]),(3,[]),(3,[(1,0,2)]),(2,[(2,1,0)]),(1,[(2,2,0)]),(0,[(1,0,1)]),(2,[(0,0,2)]),(0,[(2,1,0)]),(2,[(2,2,0)]),(3,[(2,0,0)]),(1,[(2,0,0)]),(0,[(0,1,2)]),(2,[(1,1,2)])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[[]],[1,2,3,6,7,8,9,15],[0,4,5,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,64,128,256,512,32768]
def s10_QM : List Nat := [1,16,32,1024,2048,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 24 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,12,9,2,7,4,5,6,10,18,15,19,14,11,20,21],[25,24,27,31,33,35,36,37,42,43,26,28,30,32,16,34],[38,17,39,41,44,47,48,49,50,51,52,62,63,66,73,74],[160,1,3,29,40,46,53,59,60,70,72,165,13,45,54,55],[57,58,64,65,68,69,71,75,80,85,93,95,109,110,111,129],[136,145,151,152,155,157,158,159,162,167,168,170,180,181,183,189],[191,192,198,226,56,61,67,76,78,79,82,87,90,91,92,94],[97,98,99,101,103,104,113,116,117,119,123,127,128,130,132,133],[135,139,140,141,142,146,148,153,154,156,161,166,169,171,173,182],[184,186,187,188,197,200,202,203,204,239,268,269,8,77,81,83],[84,86,88,89,96,100,102,105,106,108,112,114,115,118,120,121],[122,131,134,137,138,143,144,149,150,163,164,22,172,174,175,176],[177,179,185,190,193,194,195,196,199,201,205,206,207,210,212,213],[23,215,217,218,220,221,222,223,227,230,232,233,234,236,238,241],[242,244,251,252,255,260,261,264,265,266,267,272,273,279,280,281],[282,285,288,289,304,311,316,318,320,352,356,357,366,367,107,124],[125,126,147,178,208,209,211,214,216,219,228,229,231,235,237,240],[243,247,248,250,256,258,259,270,271,274,275,276,277,278,283,284],[286,287,290,291,292,293,295,298,300,305,307,310,313,317,321,324],[325,326,329,330,333,334,338,339,343,344,345,348,349,350,351,354],[355,358,360,361,363,368,370,371,374,378,379,380,381,385,224,225],[245,246,249,253,254,257,262,263,294,296,297,299,301,302,303,306],[308,309,312,314,315,319,322,323,327,328,331,332,335,336,337,340],[341,342,346,347,353,359,362,364,365,369,372,373,375,376,377,382],[383,384,386,387,388,389,390,391]]
def s10_d_3 : List (List Nat) := decSt W_tab 353 [0xc5c191,0xc64c78]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelNA s10_T 3 s10_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 2 = s10_d_3.length := by decide +kernel
def s10_d_4 : List (List Nat) := decSt W_tab 353 [0xa80a487,0x8039aab,0x5c44e296,0x5c46c957,0x24b87123,0x7e0145f,0x5664fe9,0xa7eb41f,0xa81fe32,0xa97cc0a,0xa80fb1d,0xa9829c6,0x24b90df2,0x25cc2411,0x7e16052,0x7e1cc77,0x805ec91,0x8f714ed,0x566ee12,0x1842fc251,0x1b5de279d,0xbbc3cff,0x1a4907c9,0x110b144ca,0xa811c37,0xa80fb20,0xf6796373,0xb316e93,0x8d2e41c,0x110b1c1f1,0x110ad8099,0xb40a4be,0x7df849a,0x10e0e5080,0xa7eb477,0x8f8eb30,0xb1302a7,0x7df849b,0xb130283,0x873d26a,0xf679ceba,0xb14e944,0x875b92b,0xbbe225d,0xa7eb4bd,0xb595c68,0x8b8458e,0x61912ab,0x5f30b97,0x61af96c,0x633b139]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 4 [0x8989999]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 51 = s10_d_4.length := by decide +kernel
def s10_d_5_0 : List (List Nat) := decSt W_tab 353 [0xf5783860e,0xf57d533ca,0x113f2e501a,0xf578556c7,0xf57837004,0xe7de6d65b,0x136f156c8ab,0xe7e092394,0xeaa791c31,0xb0cf7beb8,0xeafb96336,0xeafb77c73,0x4f90ff7d1a,0x7e9091438d,0x7e93325383,0x7e93306cc0,0x11446cb05c,0xfa8cc2acd,0xe78c31ea5,0xadb41c12c,0x73dc060e9,0xe7de6d614,0xaddc5761f,0xe9ae021b5,0xe7e091f71,0xb0cf7ba95,0xe7e094cf2,0xeaa79458f,0xb0cf7e816,0x1cf4c8dc24,0x11470be07d,0xa9f37e1acb,0xe7ec364c7,0xe7de6d65e,0xfab697424,0xc0de816ab,0xe7e09b193,0xe7ff1b7ff,0xeaa772bc9,0xb0cf5ce50,0xe7de6d615,0xe7b45c779,0x48535b9ecd,0xe7ff39ec0,0xe7e999031,0xe7de6d661,0xbd439f3d5,0x654207996b,0x496ef949,0x7e93472a84,0x7e9091438a,0x7e93324f60,0xfb0bea6d9,0xf28520db8,0xe9abc1089,0xe7b45cf1c,0x32a253760d,0xe7ff76c42,0xf2af13dd9,0xe7de7ed36,0xe7f66e99d,0xadb3c0ce9,0xe7de6d5bc,0xf13588cb0,0xaddc4fcc7,0x7e15fb8,0xd8ef92433b,0xeafb98c94,0xeafb7a5d1,0x4f90ffa678,0xe9ac07f58,0xe7de85763,0xe7de6d664,0xe7eda35d3,0xe7c3b05b0,0xadeb9a837,0xfff516060,0xab423b8298,0x115c056185,0xfcd80cc94,0xfcd7ee5d1,0xe7de6d666,0x1d9a1143858,0xe7de6d5e1,0xe7de4fa28,0xeafb58c0b,0x4f90fd8cb2,0x4f8e5e59cf,0xe7ede1ee1,0x116143c1c7,0xe7ede0355,0xe7de6d668,0xfd01e15f2,0xc329cb879,0xe7de85fa9,0xfd30f09d9,0xfd2bf2cd6,0xfd2bd4613,0xe7de6d66a,0x1e0dc16f35a,0xe8008890b,0xe7de7ee97,0xe7f68d05e,0xe78fc2943,0xadb7acbca,0x73df96b87,0x7f3afe486d,0x116e5fb26c,0x7e90914427,0x7f3d9d788e,0x7e9091282b,0x7e90b54845,0x7e8e161822,0x1170fee28d,0xe7de6d66e,0xe7f282abc,0xe7c88fa99,0x1038fd9b1c,0xbc3cb9a,0xe7de6d618,0xe7de4fa5f,0x7e932e7c58,0x7e90912826,0xe7de6d5bb,0x7e8df0198a,0xe7b45c71f,0xa808fd8,0x1cf6a2628c,0xe9abdfccf,0xe9ada6c0d,0xe7b642aa0,0x32a271d191,0xf2af153dd,0x1cf41081b2,0xe7e03670b,0xadde2d96f,0xf010023df,0xf01002286,0xb05183ded,0xe7de7f159,0xadf4c1044,0xfb0a9bccf,0x1d9e596bd2,0xe9b0faa8b,0xe9b0fa929,0xeec04badc,0x33131261cd,0xe9ac0702d,0xaa9d0eaa79,0xf2af325ef,0x6989f61767,0xf2853f5d7,0xf2853f475,0xf28520db2,0xe7de6d66f,0xf5de3e3599,0xe9abfd9e8,0xe9abdf325,0xe7de6e1db,0x32a4f488cc,0xe9b1ee08a,0xe9b1edf31,0xe9abc0b03,0xe7de4f9b9,0x32a4f2a0aa,0xe9abde6ed,0xe9abde6f2,0xe7b45c6d6,0x32a2536dc7,0xf00fe3be4,0xe7de6d670,0x13fb9b4c5241,0xaddc496bd,0xe9b2c2fd1,0x10976247da,0x333a6633bc,0x2f000fd5825,0xe7f706d64,0xf2af25dfe,0xf2b430199,0xf2853f5ce,0xf2af325f8,0xf2af32496,0xf2af13dd3,0xe7de6d671,0xf97bbf931a,0x1cf3ec66ec,0x1cf3ec4b90,0x1cf4106baa,0x1cf1713b87,0xfa8cc4652,0xa9f2a1a593,0xa9f2a18a37,0xa9f2c5aa51,0xa9f0267a2e,0xe7de6e1f5,0xe7e0b020f,0xe7b6bd1ec,0xaddea7473,0xaddea6831,0x117e1ad332,0xaddc4babe,0xe7de6d580,0xe7de54833,0x13fb9b4c7613,0xe7b461810,0xaddc4ba97,0xb0f94fe98,0xead165bea,0xb0f94fe71,0xe7de6d61d,0xaddea6838,0xe7b45c781,0x772139e5c,0x772139e2e,0xb9fca4cc7,0xd8f2336517,0x1cf68d6ea2,0x1cf68b87df,0xe7de4f9c7,0x1cf6899fbd,0xe7de6d59b,0xe7b45c6ff,0xfa8cc2c28,0xfa8cc2ac6,0xe7de6d673,0x1a704011b4a,0xe7e38a427,0xb4e8369ab,0x10a1df085e,0x10a1df0705,0xb4e818189,0xe7de7780a,0xe7de6d674,0xe7ec54b88,0xe7c261b65,0xa9f542ad49,0xa9f540c686,0xe7de6d61f,0xe7de4fa66]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_0 : LevelNA s10_T 5 s10_d_5_0 := levelStepA_fast (nl := 51) (nx := s10_x_4) (decHints s10_P 116 [0xb0d46730a900b2a82a5860883898099,0x932a8610542359b0d8b0fb59db0e886b,0xbab3db298b0e89b31b956403574351ba,0x8a828e902d9cb37a4c904b8b060fb29f,0x5610ab341a10a49ba1db34c0d3aa009a,0x5413]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_1 : List (List Nat) := decSt W_tab 353 [0xa9f53ede64,0xe78b7b61f,0xadb3658a6,0x73db4f863,0xe7de6d553,0xa827631,0xf010023e8,0xe7de6e1e9,0xe7b56e640,0xaddd588c7,0xe7df61685,0xf01002eef,0xe7df61690,0x153e002d7f8,0xe7de6e1bc,0xe7df61661,0xa8fd07e,0xe7df61669,0x7f0a065,0xe7de6e1eb,0xe7de6e1f0,0xaddd58605,0xe7b56e3af,0xe7b56e3b4,0xe7b56e386,0x5516d82,0xe7e738a7f,0xf135a74cf,0xb9fca3daa,0xd8f23355fa,0x178046f5bb7,0xe7de75450,0xe7c07af57,0xe7de7a167,0xe9abfcd7f,0x25bc7455e76,0xf00fe3be7,0xe7de740e1,0xf0100242d,0x10a71d68a0,0xf00fe3bc3,0xbfa3a9bb0a,0xe7de74242,0x153dd61b4da,0xe7de7426f,0x10a9bc98c1,0xe7b460784,0xaddc4aa0b,0xe7de7bcfb,0xe7e0af5a6,0x102e80da98,0xe7de6d572,0xe7de4f9c9,0xe78b5cccd,0x73db311a2,0xe7de6d58c,0xe7e73891d,0xb9fc85588,0x103b9eb1fe,0x110b14315,0xe7e93e717,0xe78b5fcdf,0xadb349f66,0xb409995,0xe801b8b3c,0xf69dbe532,0xbcc5a87b9,0xa834245,0x1b5de1b34,0xf00fc602e,0xadb34a0c7,0xf01008e14,0xa82e1bf,0x10a71d6747,0xf00fc600a,0xbfa3a7df51,0xe7e7b2f56,0xa82e320,0x10a9bc9768,0x153dd5fd921,0xe78b60d6b,0xadb34aff2,0xa835dd9,0xbbc3096,0x153dfff0913,0xe7b45c977,0xaddc46bfe,0xe7de4f9ce,0xadb346f23,0xe78b5ccbd,0xe78b5ccd5,0xe78b5ccd2,0xe78b5cca4,0x2b056a0,0xf135a736d,0xadba0d2de,0xc670a9f54,0xd8f2316dd8,0xe7de75720,0xaddc4accd,0xe7de7741a,0xe7efc70be,0xaddc4b3b2,0xf13588caa,0xd8ef923af5,0xfd55c7634,0xe7b461164,0x73daf92b9,0xe7bf881c4,0xa81110c,0x73daf87b1,0xe7c206f9e,0xa812e01,0xffa111802,0x73daf8e96,0xf3d4b8eba,0x8c9893f11,0x112c7a81305,0xe7e738af6,0xf135a7538,0xe7de79e9d,0xd8f23419ba,0xaddc5fd41,0xb9fcae1c1,0x7e20fd5,0xd8f233e6c3,0x7e1fc87,0xaded9fb08]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_1 : LevelNA s10_T 5 s10_d_5_1 := levelStepA_fast (nl := 51) (nx := s10_x_4) (decHints s10_P 165 [0x900d0d51b4d0d79b451d464ca6035740,0x9c9fafa4ea8da6da39fb33d0d3b090e1,0x60566e0d620d610d43b498bc0d00d091,0x1d91d481d74374471d0b61d0be0d561d,0x30d830d6068f0d801d57ca15f0d74348,0xdc1d5751d155e3d60688a1d8b1d43488,0x1b1e1d195b1ba3911d6d0d9b57d1d4e3,0x1960d11a2bd1dab30a4921d21d10dab3,0xf92811d8b0e90970d20d8b0209d9270d]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5 : List (List Nat) := (s10_d_5_0 ++ s10_d_5_1)
theorem s10_l_5 : LevelNA s10_T 5 s10_d_5 := (LevelNA_append s10_l_5_0 s10_l_5_1)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 368 = s10_d_5.length := by decide +kernel
def s10_d_6 : List (List Nat) := decSt W_tab 353 [0xf57855820,0xe7e09104d,0xeafb94fef,0x7e9332403c,0x13fb9b6a888b,0x1423627c37e8,0x13fb9b72238f,0x27eff8f64c62,0x13fc0c0b18c7,0xea5b30e1b0a9,0x13fb9b4c3123,0xe7de50341,0x13fb9b4c3121,0xe7b45d31e,0x13fb9b4c3129,0xaddc475a5,0xe7e09104a,0xe7e09106b,0x13fbca7f7b8f,0x1423629e72cc,0x13fbca7f8113,0x27eff9188746,0xe7ec36620,0x13fc0c2d53ab,0xea5b3103eb8d,0x13fbca7f6587,0xe7e090ee5,0x13fbca7f6585,0xeaa790782,0x13fbca7f658d,0xb0cf7aa09,0xe7e99918a,0x496efaa2,0x7e93324039,0xe9abde6c2,0x13fb9b72238c,0x27eff8f64c5f,0x13fb9b4c2d00,0xe7de4ff1e,0x13fb9b4c2d06,0xaddc47182,0xeafb9500d,0x1423944eb26e,0xe7de7872c,0x14404e873f75,0x27f02ac8c6e8,0xea5b62b42b2f,0xfcd80cded,0x14404e8723e9,0xeafb94e87,0xeafb767c4,0x14404e8723ef,0x4f90ff686b,0xe7ede04ae,0xfd2bf2e2f,0x13fb9b6a88a9,0x1423627c3806,0x13fb9b7223ad,0x13fc0c0b18e5,0x13fb9b4c5a81,0xe7de52c9f,0x13fb9b4c5a7f,0xe7b45fc7c,0xaddc49f03,0xae88f84a941e,0xae891523779b,0x7e9091437e,0xe7de7bfb5,0xbc3ccf3,0xae88f84a7e16,0x7e93323ed4,0xae88f84a7e14,0x7e93305811,0xe9abdfcc6,0x13fb9b723990,0x27eff8f66263,0x13fb9b6a8885,0xe7de6eb64,0x13fb9b6a8884,0xe7e035aa2,0x13fb9b6a888a,0xadde2cd06,0x1423627c3826,0x15a2b6e5e8d0,0x1423627c536d,0x27f015cf45e0,0xe9b0faa82,0xea5b4dbaaa27,0x14240ce9585c,0xf2853f5ce,0x909ff8d7de55,0x1423627c37e2,0xe9abfcee1,0x1423627c37e1,0xe9abfcd7f,0xe9abde6bc,0x1423627c3800,0xe7de6d572,0x1423627c37e7,0x32a4f47c63,0x13fb9b722429,0x13fdba060970,0x13fb9b7343b1,0x14ea39476a24,0xf2af325ef,0x1cf3ec66e3,0x13fc0c0b344c,0xa9f2a1a58a,0x13fb9b722389,0xe7de6f0e8,0x13fb9b7223c1,0xe7de6d58c,0x13fb9b722388,0xe7e0af5a6,0x13fb9b722386,0xe7b6bc583,0xaddea680a,0x27eff8f64c5c,0x1cf68d639b,0x27eff8f64c5b,0x1cf68d6239,0x27eff8f64c59,0x1cf68b7b76,0xfa8cc2c1f,0x13fc0c0b18c1,0xe7e389920,0x13fc0c0b18c0,0xe7e3897be,0xb4e835d42,0xe7de77801,0xea5b30e1b0a3,0xa9f542a242,0xea5b30e1b0a2,0xa9f542a0e0,0xa9f540ba1d,0x13fb9b4c28dd,0xe7de4fafb,0x13fb9b4c28db,0xe7b45cad8,0x13fb9b4c28e3,0xaddc46d5f,0xa82778a,0xe7de6e1bc,0xa82829a,0xe7de6e1ba,0xa809bd7,0xe7de6e1c2,0x7e16bbe,0x13fb9b4c279d,0x13fb9bfb09d0,0x13fb9b4c279e,0x14b061317688,0xf010023df,0x13fb9b4c27a9,0xe7de6d580,0x1d4a7e3dc8bf1,0x13fb9b4c277a,0xe7b45c977,0x13fb9b4c2782,0xaddc46bfe,0xe7de4f9bb,0xe7e93dbee,0xe7de4f9bc,0xf01002286,0xe7de4f9c7,0x153e002cb8f,0xe7de6d553,0xe7de4f998,0xa7eb3b5,0xe7de4f9a0,0x7df839c,0xe7de6d582,0xe7de6d587,0x13fb9b4c24c0,0xaddc4693c,0xe7b45c6ee,0xe7b45c6e6,0xe7b45c6eb,0xe7b45c6bd,0x54050b9,0xe7e738a76,0xf135a74c6,0xadee37ccd,0xb9fca3141,0xd8f2334991]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 368) (nx := s10_x_5) (decHints s10_P 1853 [0x330085a3b903300888a9028bb1399000,0x139930890d88a03890d3f9000e9387a0,0x3634b903890d202ba389c0d03f932303,0x29194b1195beb101080a6602b7a56a96,0xdd0d290d28b051d00b0a191905bcb1b,0x3ea08333da00081a098b01bc9094a7b9,0x30e0d0203010da0810d300d03300fa8,0x71d01d01311b0888c3d3861d1e0d0233,0xa1d3830d4404c3d870bea0640b90334b,0xd4930dcb0295b10dcb4b1b1da0d0b183,0x40d3906b59ebc9098b28b25b20d32350,0x22113e011d18c1d012e3d13100050d39,0xf1d03341d9b3860d00022118e1d00111,0x7d08804d2b12b60df3d3da111347d41d,0xd604dea1bc1d61077d0132026b70d326,0x934d097d012d86607f1d7421d5668687,0xd809fa11d0944d09b7d09a7d21b47d20,0x3074d0122d3854d033005912d098b002,0xd03d7d02332d0888c7d374d232d01330,0x7a36dd3888c4d3b4d015b32d330330b4,0xd9011052d442d404ab54d74418d4484d,0x2bb22d32362d4942dcb029d4d494b64d,0xd128d00039852d39039a4d809fb8b28b,0x88868d0134be4d58d1e088838d023e4,0x38d608dd0315d302328d303e4d0137dd,0xd78d1010835d6605454d68d669dd600d,0x2320b35d19190291910df4d194b11964,0xd13120845d098b022d20d25d0905d6b3,0x288a8d6b22275d70df965d03855d1060,0x5d3311122113e3288c8d32202b8d1330,0xf1d4e8d54b5d42b85d8a3d8d2322118b,0xd491b10b9b38d5d34592d404c5d87554,0x292992dcb0292b82d2919aa109d298e5,0x690330034ba2d816d22188f5d18a2d11,0x157467776bf5d18f2d69e2d6b169b2d8,0xf2d859c2d7b0929d225919d103d77e2d,0x18b12136d1a2d2131df3d31d85903d59,0xd1255d3057d59d128856d1846d1813d2,0x2d03cb30eb036a59d88881b49d66d136,0x604d17a9d1f5d1888843d1796b13d69b,0x9d4919873d1173d6a884b43d156b23d4,0x4d2d9d80dc9d173086d183b3b53d1298,0x9d27b33da3d2882b2b3b76d146d706d1,0xd3b2b2b3b63d859c2d7b0902dd6d22be,0xd18f6d1216d75d3024d2e6de6d21ad65,0x12cb29bf6d07d128885ad2d2d288882a,0x9ad793b2ad1bfb03db30fb0328889ad2,0x20ed5edda8d8862f12530fad28881ed2,0x9b3ad785d4624ed256adfad28886b1ed,0x49196ed16b8b9b4ad15ed1883b5bcad2,0xb09817d217d29a4b1b6bdad2297ad82d,0xd2869795ad0330033b1b6bead2ddd597,0x551b7bd2574858ed556adb3d2797987b,0xba29290b8bd2297ad294b192f1b1182f,0x3693039d038a2f189ed207d11fdd1301,0x71b2f1bbd6969abd186913d9ed6939d0,0x90b20b2cbd77abd1577467c2f723daed,0x6d1201d3059591bbbd133dbed59597b0,0xed9ad038ad307903cb2888ced256d126,0x5f2f55dedaad2e2f279798dbd186979c,0x9eedbad291b291b119b552bdbd157485,0x4646646446644664300329291bebd12,0x192b492b49494b14949194b1300380cd,0x9397b09827b82fb30030b0cd0492b49,0x827d001122113e081cd07b097b09097b,0xb27d7bdcad43de2d64798fed69032211,0x8888b37d405fd7babd64648881fd6482,0x4b5cd1ebd6953d0b2b49697fd696fd03,0x90698bddad2b492b49699fd698fd2b49,0xd79ead0939bfd69afd790386b6b3cd11,0x97b0939dfd79cfd9b09395b7cd279bb,0x64efd6803f42b1b7b4cd28b07963df2d,0x263f7186d73053f07a9d800f7888813f,0x3f1253383f04ed20f5810f1ccd26dfed,0x7ecd18840f53b20f830f8ed0fd25fad9,0x2bd30d0a2930f49ab750f13b96d7ccd1,0xf51bd253bd2dcd0dd5d3f2fcd2b27dab,0xf6fcd3b27db6d03d40d1a10f597b0960,0x4f404f71e470f880f6066648f3f566e3,0xf71fd11e7834f57724f8868a0f44341,0xf6f0fecde0f2fd80d564f4844f67c0fd,0x585501f811f3fdb3d0dd5894f784f474,0x462b3d80d1305531f4fd25b4f5754a4f,0x42d7e0f7561f467a6d841f5fd5dbffd7,0x5d2bdb2b80f781f771f781dd5cd1fbd7,0xf91f5460bd582dddb0cd141f37d792d3,0xfb1f5a1f5d4f52dd7cd25cbd545d521,0x3b1ddeb1cd251f37d552d12d3b2b2b9,0xf0c1f1ecd6fd80d73d124bd173d33e4f,0x1f7fd21b15edb9dd5d112905f4bd33f4,0xf7b09d1f2b0b22b0b24dd5dd1124dd16,0x11291915f191dd9cd193d5962d5959c1,0x1295bd35f4925f19fb71f1900e19e1f1,0x1f65f5bd55f4945f1902f50f8fd1ccd1,0xf8494b12912f81f9fd15dd6ede5d111e,0x2f2b59292ddacd2296bd2972d2912f22,0xcd2cd25912950dca5902f59f1f42f293,0xd0ddafd217da3d1217d3075f03ddfcdb,0xb2597eda3d95fc6d23085f034d222fb3,0xb36b5939a5f393952f1e217b91fbfd80,0xcd60fcfd2d6d59398b5f82232fa1f39f,0xfd2d6df5f0ad398d5f0944d2222b42fd,0x4dd5bb1fd]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 185 = s10_d_6.length := by decide +kernel
def s10_d_7 : List (List Nat) := decSt W_tab 353 [0xe7de6d55a,0xe7e09103e,0xe7de6d557,0xeafb94fe0,0xe7de6d578,0x7e9332402d,0xe7de6eb5b,0xe9abfced8,0xe7de6f0df,0x1cf68d6392,0xe7e389917,0xa9f542a239,0xe7de6d554,0xa827793,0xe7de6d553,0xa827631,0xe7de6d551,0xa808f6e,0xe7de6d559,0x7e15f55]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelNA s10_T 7 s10_d_7 := levelStepA_fast (nl := 185) (nx := s10_x_6) (decHints s10_P 603 [0x7a1e0888888a9002a008900200099000,0x3d0d333138880a3ba03c0d0890088888,0xc3d21e071d00088810d338fa308da3,0xd118d3d1e01118891d1181d00100c0d,0x11d18c1d33e3d350d13b1d010032a084,0xd00057d0008f1d3370d1821d3033e1d3,0x8877d1e0224d28814d200b1d00ba0004,0x3354d3244d28a7d200381d03a9034d28,0x1cb3a3101332288822d303364d313222,0x18e7d118d7d11894d184d121117b14d1,0x4d17b02d36dd008d6b91d1cbb0d8d4d1,0xd08888815d188848d2888852d1818d18,0xd28b94d835d19dd44d2bb7bdbcb4a38d,0x227bdbcbb9a5d28888888898d255d272,0x5a1e288888b5d2211e272d28ba4d3202,0xd211255d52d11add111224d1113101db,0xd262d13201e211d1dbc9b2d21e1888e5,0x3000301e2e2d188806d21122f5d2298,0x883b4b5b7bfbdbd7d3000300032e0300,0x88888831d04b5b7bfbdbb4d030303888,0x8b9b9b9b8cb87a2888869d159d366d08,0x888888888cb5b1b4b4b84b882d8cb87b,0x188883d5b80d31db9d4ba2d8b9b9b30d,0x1118b9b70d111dbe911f9d111e9d1310,0xd1d6d1884b9bab5b1be2d1115bc8d15d,0x8b9bab5b03d31d15b95d8b97ddbf911a,0xd2234d2ab8bdb8a2ad21207d22232028,0xd23b2b9bab5b19d22b2d222a5d288dd4,0xb29d31d225df7dab8bdbaacdd24ad23a,0x3b2b9bab5]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_x_7 := toC16 s10_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_7 : 20 = s10_d_7.length := by decide +kernel
def s10_d_8 : List (List Nat) := decSt W_tab 353 [0xa82778a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_8 : LevelNA s10_T 8 s10_d_8 := levelStepA_fast (nl := 20) (nx := s10_x_7) (decHints s10_P 20 [0x888888888888888888899]) s10_cfg s10_l_7 s10_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 9 := lowSearchA s10_B s10_l_8 (by decide +kernel)

def s11_T : Nat := 287671815721845758
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceDA := [(6148914691236517205,5,[1,2,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16,32,64,128,256,512]
def s11_QM : List Nat := [1,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5 : List (List Nat) := decSt W_tab 353 [0xa82778a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelNA s11_T 5 s11_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x7e0]) s11_cfg (LevelNA_nil s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 6 := lowSearchA s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 9852337469565601978
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceDA := [(17361641481138401520,4,[0,1,3])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,128,2048,32768]
def s12_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,4]]
def s12_d_3 : List (List Nat) := decSt W_tab 353 [0x7e15f52]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelNA s12_T 3 s12_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_3 : 1 = s12_d_3.length := by decide +kernel
def s12_d_4 : List (List Nat) := decSt W_tab 353 [0x14ff380e,0xa827793,0xa827631,0x7e15f55]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 1 [1]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 4 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := decSt W_tab 353 [0xa82778a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := levelStepA_fast (nl := 4) (nx := s12_x_4) (decHints s12_P 8 [0x40820800]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 6 := lowSearchA s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 9277275317393653951
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceDA := [(14757395258967641292,4,[0,2,3])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[0,1,2,3,4,5,7,15],[6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [1,2,4,8,16,32,128,32768]
def s13_QM : List Nat := [64,256,512,1024,2048,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := decSt W_tab 353 [0xa82778a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelNA s13_T 4 s13_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelNA_nil s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 5 := lowSearchA s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 9260386561089044611
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceDA := [(12297829382473034410,5,[1,2,3])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[0,1,7,15],[2,3,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [1,2,128,32768]
def s14_QM : List Nat := [4,8,16,32,64,256,512,1024,2048,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 1 4095 4 12 4096 68736258049 281474976710655 s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := decSt W_tab 353 [0xa82778a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelNA s14_T 5 s14_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x5e0]) s14_cfg (LevelNA_nil s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 6 := lowSearchA s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 12609708415564820222
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceDA := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s15_QM : List Nat := [1,256,4096,16384]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 0 15 12 4 16 18764998447377 281474976710655 s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_4 : List (List Nat) := decSt W_tab 353 [0xa82778a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelNA s15_T 4 s15_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelNA_nil s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 5 := lowSearchA s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 9924677642403678651
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (1085102592571150095,5,[0,1,3]) := mkSliceA (w := 0) s16_B s9_B s9_L (by decide +kernel)
def s16_Z : List SliceDA := [(1085102592571150095,5,[0,1,3])]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[],[0,1,3,4,5,7,8,11,15],[2,6,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [1,2,8,16,32,128,256,2048,32768]
def s16_QM : List Nat := [4,64,512,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5 : List (List Nat) := decSt W_tab 353 [0xa82778a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelNA s16_T 5 s16_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x5e0]) s16_cfg (LevelNA_nil s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 6 := lowSearchA s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 9260491336816254926
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOKA s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SlicePropA s17_R s17_T (56294136361779,4,[3,0,2]) := mkSliceA (w := 0) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SlicePropA s17_R s17_T (12297641735351828480,5,[1,2,3]) := mkSliceA (w := 17) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SlicePropA s17_R s17_T (12249977906276641280,4,[1,2,4]) := mkSliceA (w := 9) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SlicePropA s17_R s17_T (1229782938247303441,5,[3,2,4]) := mkSliceA (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SlicePropA s17_R s17_T (361700864190383365,5,[1,3,4]) := mkSliceA (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SlicePropA s17_R s17_T (6148914691236517205,6,[1,3,2,4]) := mkSliceA (w := 0) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SlicePropA s17_R s17_T (23925738098196565,5,[1,2,4]) := mkSliceA (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SlicePropA s17_R s17_T (4222189076152335,5,[0,1,4]) := mkSliceA (w := 0) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SlicePropA s17_R s17_T (217020518514230019,5,[0,3,4]) := mkSliceA (w := 0) s17_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SlicePropA s17_R s17_T (71776119077928960,5,[0,1,2]) := mkSliceA (w := 16) s17_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SlicePropA s17_R s17_T (3689348814741910323,7,[3,0,4,2]) := mkSliceA (w := 0) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_11 : SlicePropA s17_R s17_T (47851476196393130,5,[1,2,4]) := mkSliceA (w := 1) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_12 : SlicePropA s17_R s17_T (71777214294589695,9,[0,1,2,4]) := mkSliceA (w := 0) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_13 : SlicePropA s17_R s17_T (17294086455919964160,4,[1,0,4]) := mkSliceA (w := 12) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_14 : SlicePropA s17_R s17_T (1085102592571150095,6,[0,1,3,4]) := mkSliceA (w := 0) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_15 : SlicePropA s17_R s17_T (17361641481138401520,6,[1,0,3,4]) := mkSliceA (w := 4) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_16 : SlicePropA s17_R s17_T (18374966859414961920,5,[1,0,2,4]) := mkSliceA (w := 8) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_17 : SlicePropA s17_R s17_T (18446462603027742720,6,[0,1,2,3]) := mkSliceA (w := 16) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_18 : SlicePropA s17_R s17_T (281470681808895,5,[1,3,0,2]) := mkSliceA (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_19 : SlicePropA s17_R s17_T (12297829382473034410,6,[1,2,3,4]) := mkSliceA (w := 1) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceDA := [(56294136361779,4,[3,0,2]),(12297641735351828480,5,[1,2,3]),(12249977906276641280,4,[1,2,4]),(1229782938247303441,5,[3,2,4]),(361700864190383365,5,[1,3,4]),(6148914691236517205,6,[1,3,2,4]),(23925738098196565,5,[1,2,4]),(4222189076152335,5,[0,1,4]),(217020518514230019,5,[0,3,4]),(71776119077928960,5,[0,1,2]),(3689348814741910323,7,[3,0,4,2]),(47851476196393130,5,[1,2,4]),(71777214294589695,9,[0,1,2,4]),(17294086455919964160,4,[1,0,4]),(1085102592571150095,6,[0,1,3,4]),(17361641481138401520,6,[1,0,3,4]),(18374966859414961920,5,[1,0,2,4]),(18446462603027742720,6,[0,1,2,3]),(281470681808895,5,[1,3,0,2]),(12297829382473034410,6,[1,2,3,4])]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SlicePropA s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_19
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(2,[]),(3,[]),(4,[(1,0,1),(2,2,0)]),(5,[]),(3,[(2,2,0)]),(4,[(2,2,0)]),(6,[(2,2,0)]),(7,[]),(4,[]),(6,[]),(6,[(2,1,0)]),(8,[(2,1,0)]),(8,[(2,2,0)]),(9,[]),(10,[(2,0,0),(2,2,0)]),(4,[(1,0,1)]),(11,[]),(10,[(1,1,2),(2,0,0)]),(10,[(1,1,2),(2,4,0)]),(1,[]),(10,[]),(10,[(2,0,0)]),(4,[(1,0,1),(2,3,0)]),(11,[(2,1,0)]),(12,[(2,2,0),(2,1,0),(1,5,0)]),(8,[]),(11,[(2,2,0)]),(12,[(2,3,0),(2,1,0),(1,5,0)]),(5,[(2,3,0)]),(12,[(1,0,1),(0,0,2),(2,3,0),(1,6,5)]),(13,[]),(14,[]),(7,[(2,2,0)]),(15,[(2,0,0)]),(16,[]),(3,[(2,0,0)]),(1,[(1,1,2)]),(1,[(2,1,0)]),(17,[]),(6,[(2,0,0)]),(1,[(2,0,0)]),(12,[(0,0,2),(1,4,3),(2,1,0),(2,5,0)]),(15,[]),(8,[(1,0,2)]),(15,[(2,1,0)]),(15,[(2,3,0)]),(18,[]),(12,[(0,0,2),(1,0,3),(2,3,0),(1,6,4)]),(19,[]),(12,[(0,0,2),(1,1,2),(2,3,0),(1,6,4)]),(8,[(1,0,1)]),(12,[]),(12,[(0,0,2),(2,1,0),(2,3,0),(1,6,4)]),(12,[(1,0,2),(2,1,0),(0,5,4)]),(8,[(2,0,0)]),(12,[(1,0,3),(2,1,0),(0,5,4)]),(3,[(2,1,0)]),(10,[(1,1,2)]),(4,[(2,0,0)]),(12,[(1,0,3),(0,2,4),(2,0,0),(2,1,0)]),(12,[(1,0,3),(0,2,4),(2,1,0),(2,3,0)]),(19,[(2,1,0)]),(12,[(1,0,3),(2,2,0),(0,5,4)]),(12,[(1,0,3),(2,1,0),(2,2,0),(0,6,4)]),(12,[(1,0,3),(2,1,0),(2,4,0),(1,6,2)]),(12,[(1,0,3),(2,2,0),(0,5,4),(2,3,0)]),(4,[(2,1,0)]),(12,[(2,0,0),(2,1,0),(1,5,2)]),(12,[(2,3,0),(2,1,0),(1,5,2)]),(12,[(1,1,2),(2,3,0),(1,5,2),(0,0,6)]),(12,[(1,2,3),(2,1,0),(0,5,4)]),(7,[(2,0,0)]),(12,[(0,1,3),(2,1,0),(0,5,3)]),(12,[(2,0,0),(2,1,0),(0,5,3)]),(12,[(2,1,0),(0,4,3),(2,2,0)]),(12,[(2,1,0),(0,4,3),(2,3,0)]),(10,[(2,2,0)]),(3,[(1,0,1)]),(12,[(2,0,0),(2,2,0)]),(12,[(2,0,0),(2,1,0),(2,2,0)]),(12,[(2,0,0),(2,3,0)]),(12,[(2,0,0),(2,1,0),(2,3,0)]),(12,[(2,1,0),(2,3,0)]),(12,[(2,1,0),(0,4,0),(2,3,0)]),(12,[(2,1,0),(0,4,2),(2,3,0)]),(12,[(2,2,0),(2,3,0)]),(12,[(2,1,0),(2,2,0),(2,3,0)]),(12,[(1,0,1),(2,1,0),(2,3,0)]),(12,[(1,1,2),(2,1,0),(2,3,0)]),(12,[(2,1,0),(0,4,3),(1,5,0)]),(12,[(1,1,3),(2,1,0),(2,3,0)]),(12,[(2,1,0),(2,3,0),(1,5,1)]),(12,[(2,0,0),(2,2,0),(2,3,0)]),(12,[(2,0,0),(2,1,0),(2,2,0),(2,3,0)]),(12,[(2,1,0),(2,3,0),(1,5,1),(0,0,6)]),(12,[(2,1,0),(0,4,3),(1,5,0),(0,6,2)]),(12,[(2,1,0),(0,4,3),(1,5,0),(2,6,0)]),(12,[(2,1,0),(0,4,3),(1,5,0),(2,2,0)]),(12,[(2,1,0),(0,4,3),(1,5,0),(2,3,0)]),(12,[(2,1,0),(2,2,0),(0,5,3),(1,6,0)]),(9,[(2,1,0)]),(12,[(2,1,0),(2,3,0),(1,5,2),(0,0,6)]),(12,[(2,2,0),(2,3,0),(1,5,2),(0,0,6)]),(12,[(2,2,0),(0,4,1),(1,5,0),(2,3,0)]),(12,[(2,2,0),(0,4,3),(1,5,0),(2,3,0)]),(9,[(2,2,0)]),(12,[(2,2,0),(2,3,0),(1,5,1),(0,0,6)]),(12,[(0,0,1),(1,4,2),(2,3,0)]),(10,[(1,0,2)]),(12,[(0,0,1),(2,3,0)]),(12,[(2,3,0)]),(12,[(0,0,1),(1,4,3),(2,2,0)]),(12,[(0,0,1),(1,0,3),(1,2,3)]),(12,[(0,0,1),(1,0,3),(2,2,0)]),(12,[(0,0,1),(1,0,3),(2,3,0)]),(12,[(2,1,0),(1,4,0)]),(12,[(0,0,1),(2,2,0),(2,3,0)]),(12,[(0,0,1),(2,3,0),(1,5,4)]),(12,[(1,0,1),(0,0,2),(2,3,0)]),(12,[(1,0,1),(0,0,3),(2,2,0)]),(12,[(2,2,0)]),(12,[(1,0,1),(2,1,0)]),(12,[(1,0,1),(0,4,2),(2,3,0)]),(12,[(2,1,0)]),(12,[(1,0,1),(1,4,2),(2,1,0)]),(12,[(1,0,1),(0,4,3),(2,2,0)]),(12,[(1,0,1),(1,4,3),(2,1,0)]),(12,[(1,0,1),(1,4,3),(2,2,0)]),(12,[(1,0,1),(2,0,0),(2,2,0)]),(12,[(1,0,1),(2,1,0),(2,2,0)]),(12,[(1,0,1),(2,4,0),(2,2,0)]),(12,[(1,0,1),(2,2,0),(2,3,0)]),(12,[(0,0,2),(1,4,1),(2,3,0)]),(12,[(0,0,2),(2,3,0)]),(12,[(2,3,0),(0,0,2),(1,4,5)]),(12,[(0,0,2),(1,4,3),(2,1,0)]),(12,[(0,0,2),(1,0,2),(2,3,0)]),(12,[(0,0,2),(1,0,3),(1,1,2)]),(12,[(0,0,2),(1,0,3),(0,2,3)]),(15,[(1,1,3)]),(12,[(0,0,2),(1,0,3),(1,2,3)]),(12,[(0,0,2),(1,0,3),(2,1,0)]),(12,[(0,0,2),(1,0,3),(2,2,0)]),(12,[(0,0,2),(1,0,3),(2,3,0)]),(12,[(0,0,2),(1,1,2),(2,3,0)]),(12,[(0,0,2),(2,1,0)]),(12,[(0,0,2),(0,2,3),(2,3,0)]),(12,[(0,0,2),(2,1,0),(2,3,0)]),(12,[(0,0,2),(2,2,0),(2,3,0)]),(12,[(0,0,2),(2,3,0),(1,5,2)]),(12,[(1,0,2),(2,1,0)]),(12,[(1,0,2),(0,4,3),(2,1,0)]),(12,[(1,0,2),(1,4,3),(2,1,0)]),(12,[(1,0,2),(2,0,0),(2,1,0)]),(12,[(1,0,2),(2,3,0)]),(12,[(1,0,2),(2,1,0),(2,2,0)]),(12,[(1,0,2),(2,1,0),(2,4,0)]),(12,[(1,0,2),(2,1,0),(2,3,0)]),(12,[(1,0,2),(2,2,0),(2,3,0)]),(12,[(0,0,3),(1,4,1),(2,2,0)]),(12,[(0,0,3),(1,4,2),(2,1,0)]),(12,[(0,0,3),(1,0,3),(2,1,0)]),(12,[(0,0,3),(1,0,3),(2,2,0)]),(12,[(0,0,3),(2,1,0)]),(12,[(0,0,3),(2,1,0),(2,2,0)]),(12,[(0,0,3),(2,1,0),(2,3,0)]),(12,[(0,0,3),(2,2,0),(2,3,0)]),(12,[(1,0,3),(2,1,0)]),(12,[(1,0,3),(1,2,3),(2,1,0)]),(12,[(1,0,3),(1,2,3),(2,2,0)]),(12,[(1,0,3),(0,2,4),(2,1,0)]),(12,[(1,0,3),(0,2,4),(2,5,0)]),(12,[(2,0,0),(2,1,0)]),(12,[(1,0,3),(2,0,0),(2,1,0)]),(12,[(1,0,3),(2,0,0),(2,2,0)]),(12,[(1,0,3),(2,2,0)]),(12,[(1,0,3),(2,1,0),(2,2,0)]),(12,[(2,1,0),(2,2,0)]),(12,[(1,0,3),(2,1,0),(2,3,0)]),(12,[(1,0,3),(2,1,0),(2,4,0)]),(12,[(1,0,3),(2,2,0),(0,5,3)]),(12,[(1,0,3),(2,2,0),(1,5,0)]),(12,[(1,0,3),(2,2,0),(2,3,0)]),(12,[(1,0,3),(2,2,0),(2,4,0)]),(12,[(0,1,2),(2,3,0)]),(12,[(2,1,0),(1,4,2)]),(12,[(0,1,2),(2,0,0),(2,3,0)]),(12,[(0,1,2),(2,3,0),(1,5,4)]),(12,[(2,0,0)]),(12,[(1,1,2),(2,1,0)]),(12,[(1,1,2),(2,3,0)]),(12,[(1,1,2),(0,2,3),(2,0,0)]),(12,[(1,1,2),(0,2,3),(2,3,0)]),(3,[(0,1,2)]),(12,[(1,1,2),(0,4,3),(2,0,0)]),(12,[(1,1,2),(0,4,3),(2,3,0)]),(12,[(1,1,2),(1,4,3),(2,1,0)]),(12,[(1,1,2),(2,0,0),(2,1,0)]),(12,[(1,1,2),(2,0,0),(2,2,0)]),(12,[(1,1,2),(2,0,0),(2,4,0)]),(12,[(1,1,2),(2,0,0),(2,3,0)]),(12,[(1,1,2),(2,2,0),(2,3,0)]),(12,[(1,1,2),(2,4,0),(2,3,0)]),(12,[(1,1,2),(2,3,0),(1,5,2)]),(12,[(1,1,2),(2,3,0),(1,5,4)]),(12,[(1,1,3),(2,1,0)]),(12,[(0,2,3),(2,1,0)]),(12,[(1,2,3),(2,1,0)]),(12,[(0,1,3),(2,1,0)]),(12,[(2,1,0),(1,4,3)]),(12,[(2,1,0),(0,4,3)]),(12,[(2,3,0),(1,4,1)]),(12,[(2,1,0),(0,4,0)]),(12,[(2,1,0),(0,4,2)]),(12,[(0,1,3),(1,0,4),(2,2,0)]),(12,[(0,1,3),(1,4,2),(2,0,0)]),(12,[(0,1,3),(1,4,2),(2,3,0)]),(12,[(0,1,3),(2,0,0)]),(12,[(0,1,3),(2,2,0)]),(12,[(0,1,3),(2,4,0)]),(12,[(0,1,3),(1,1,3),(2,2,0)]),(12,[(0,1,3),(2,0,0),(2,2,0)]),(12,[(0,1,3),(2,0,0),(2,3,0)]),(12,[(2,2,0),(2,3,0),(1,5,1)]),(12,[(0,1,3),(2,2,0),(2,3,0)]),(12,[(1,1,3),(2,0,0),(2,1,0)]),(12,[(1,1,3),(2,0,0),(2,2,0)]),(12,[(1,1,3),(2,1,0),(0,5,3)]),(12,[(1,1,3),(2,1,0),(2,2,0)]),(12,[(1,1,3),(2,1,0),(2,4,0)]),(12,[(1,1,3),(2,2,0),(2,3,0)]),(12,[(1,1,3),(2,2,0),(2,4,0)]),(12,[(0,2,3),(1,0,4),(2,1,0)]),(12,[(0,2,3),(1,1,4),(2,0,0)]),(12,[(0,2,3),(1,1,4),(2,3,0)]),(12,[(0,2,3),(2,0,0)]),(7,[(2,1,0)]),(12,[(0,2,3),(2,3,0)]),(12,[(0,2,3),(1,2,3),(2,1,0)]),(12,[(0,2,3),(2,0,0),(2,1,0)]),(12,[(0,2,3),(2,0,0),(2,3,0)]),(12,[(0,2,3),(2,1,0),(2,3,0)]),(12,[(1,2,3),(2,0,0)]),(12,[(1,2,3),(2,0,0),(2,1,0)]),(12,[(1,2,3),(2,0,0),(2,2,0)]),(12,[(1,2,3),(2,1,0),(2,2,0)]),(12,[(1,2,3),(2,1,0),(2,3,0)]),(12,[(1,2,3),(2,1,0),(2,4,0)]),(12,[(1,2,3),(2,2,0),(2,3,0)]),(12,[(2,0,0),(0,4,3),(2,1,0)]),(12,[(2,0,0),(0,4,3),(2,2,0)]),(12,[(2,0,0),(0,4,1),(2,2,0)]),(12,[(2,0,0),(0,4,2),(2,1,0)]),(12,[(2,0,0),(2,1,0),(0,5,2)]),(12,[(2,0,0),(2,2,0),(0,5,3)]),(12,[(2,0,0),(2,2,0),(0,5,1)]),(12,[(2,0,0),(2,3,0),(1,5,1)]),(12,[(2,0,0),(2,3,0),(1,5,2)]),(12,[(2,1,0),(0,4,0),(1,5,2)]),(12,[(2,1,0),(0,4,0),(1,5,3)]),(12,[(2,1,0),(0,4,0),(2,2,0)]),(12,[(2,1,0),(0,4,2),(1,5,0)]),(12,[(2,1,0),(0,4,2),(1,5,3)]),(12,[(2,1,0),(0,4,3),(1,5,2)]),(12,[(2,1,0),(2,2,0),(0,5,3)]),(12,[(2,1,0),(2,2,0),(0,5,0)]),(12,[(2,1,0),(2,3,0),(1,5,0)]),(12,[(2,1,0),(2,3,0),(1,5,2)]),(12,[(2,1,0),(2,3,0),(0,5,4)]),(12,[(2,1,0),(2,3,0),(0,5,0)]),(12,[(2,1,0),(2,3,0),(0,5,2)]),(12,[(2,2,0),(0,4,3),(1,5,1)]),(12,[(2,2,0),(0,4,3),(2,3,0)]),(12,[(2,2,0),(2,3,0),(1,5,2)]),(12,[(2,2,0),(0,4,0),(1,5,1)]),(12,[(2,2,0),(0,4,0),(1,5,3)]),(12,[(2,2,0),(0,4,0),(2,3,0)]),(12,[(2,2,0),(0,4,1),(1,5,0)]),(12,[(2,2,0),(0,4,1),(1,5,3)]),(12,[(2,2,0),(0,4,1),(2,3,0)]),(12,[(2,2,0),(0,4,3),(1,5,0)]),(12,[(2,2,0),(2,3,0),(1,5,0)]),(12,[(2,2,0),(2,3,0),(0,5,4)]),(12,[(2,2,0),(2,3,0),(0,5,0)]),(12,[(2,2,0),(2,3,0),(0,5,1)]),(12,[(2,3,0),(1,4,1),(0,0,5)]),(12,[(2,3,0),(1,4,2),(0,0,5)]),(12,[(2,3,0),(1,4,0),(1,4,2)]),(12,[(0,0,1),(1,4,2)]),(12,[(0,0,1),(1,0,3)]),(12,[(0,0,1),(1,2,3)]),(12,[(0,0,1),(2,2,0)]),(12,[(1,0,1),(0,0,2)]),(12,[(1,0,1),(0,0,3)]),(12,[(1,0,1),(1,1,2)]),(12,[(1,0,1)]),(12,[(1,0,1),(0,4,3)]),(12,[(1,0,1),(0,2,3)]),(12,[(1,0,1),(2,2,0)]),(12,[(1,0,1),(2,3,0)]),(12,[(0,0,2),(1,4,1)]),(12,[(0,0,2),(1,0,3)]),(12,[(1,0,3),(0,4,2)]),(12,[(0,0,2),(1,4,3)]),(12,[(0,0,2),(1,1,2)]),(12,[(0,0,2),(1,1,3)]),(12,[(1,0,2),(0,1,3)]),(12,[(1,0,2),(0,4,3)]),(12,[(1,0,2),(2,2,0)]),(12,[(0,0,3),(1,4,1)]),(12,[(0,0,3),(1,4,2)]),(12,[(0,0,3),(1,1,2)]),(12,[(0,0,3),(2,2,0)]),(12,[(0,0,3),(2,3,0)]),(12,[(1,0,3),(0,1,2)]),(12,[(1,0,3),(1,1,2)]),(12,[(0,1,2),(2,0,0)]),(12,[(1,1,2)]),(12,[(1,1,2),(1,1,3)]),(12,[(1,1,2),(0,2,3)]),(12,[(1,1,2),(0,4,3)]),(12,[(1,1,2),(2,0,0)]),(12,[(1,1,2),(2,2,0)]),(12,[(1,1,2),(2,4,0)]),(12,[(1,1,3)]),(12,[(0,1,3),(1,4,2)]),(12,[(0,1,3)]),(12,[(0,1,3),(2,3,0)]),(12,[(1,1,3),(2,0,0)]),(12,[(1,1,3),(2,2,0)]),(12,[(0,2,3),(1,1,4)]),(12,[(0,2,3)]),(12,[(2,3,0),(1,4,2)]),(12,[(1,2,3),(2,2,0)]),(12,[(2,2,0),(0,4,3)]),(12,[(2,2,0),(0,4,0)]),(12,[(2,2,0),(0,4,1)]),(12,[(2,3,0),(1,4,0)]),(12,[(0,0,1)]),(12,[(0,0,2)]),(12,[(1,0,2)]),(12,[(0,0,3)]),(12,[(1,0,3)]),(12,[(0,1,2)]),(12,[(1,2,3)])]
def s17_t : TabsA := (s17_C.map (mkCutA s17_Z),[[]],[1,2,3,6,7,8,9,11,12,14,15,16,17,23,31],[0,4,5,13,18,19,20,21,22,24,25,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsPA s17_R s17_T s17_t := mkTabsPA (cutsGoodA s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,64,128,256,512,2048,4096,16384,32768,65536,131072,8388608,2147483648]
def s17_QM : List Nat := [1,16,32,8192,262144,524288,1048576,2097152,4194304,16777216,33554432,134217728,268435456,536870912,1073741824]
def s17_C16 := toC16 s17_t.cuts
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfgA s17_R s17_T s17_E s17_t 347 32767 15 15 32768 (ofL [35185445863425,35185445863425,35185445863425,1073774593]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,35184372088831]) s17_PM s17_QM s17_C16 := mkDagCfgA s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[3,27,10,0,21,5,33,40,22,50,44,15,32,2,18,7],[11,42,14,9,6,39,48,36,17,1,30,78,53,58,63,45],[23,56,8,24,125,47,37,87,60,13,84,34,59,46,112,179],[35,82,38,174,4,122,190,80,16,20,88,135,111,141,81,83],[212,213,354,169,192,209,359,360,94,110,152,347,351,356,361,362],[386,392,396,397,401,402,448,452,186,353,355,357,364,366,371,372],[373,376,377,385,387,388,389,393,395,433,447,451,453,454,457,123],[136,177,191,348,349,350,358,363,365,367,368,52,378,379,382,383],[384,394,398,400,404,412,413,416,417,419,420,421,444,450,456,463],[300,323,331,352,369,375,380,390,391,405,406,409,414,415,418,422],[423,431,434,440,441,91,442,449,455,458,461,464,147,500,502,506],[511,523,535,555,556,563,207,214,215,225,319,328,374,399,403,407],[408,410,411,427,429,430,432,443,445,446,465,496,503,504,513,514],[515,522,524,532,536,541,546,564,208,287,25,41,370,381,424,426],[435,437,438,439,460,462,466,467,468,469,478,488,492,494,505,507],[510,517,518,529,531,533,534,537,538,542,547,548,551,552,565,566],[655,657,665,668,678,727,809,810,811,878,220,938,943,239,962,966],[969,1008,303,57,64,68,72,425,428,470,472,475,476,477,479,480],[481,482,483,485,487,490,491,497,498,499,501,508,512,165,519,520],[521,530,540,543,549,550,557,558,559,567,569,570,573,575,172,587],[600,610,622,626,632,635,654,656,663,664,667,681,683,687,688,690],[691,696,699,700,732,743,744,748,751,764,795,796,801,815,817,821],[868,877,879,927,219,942,945,237,955,959,985,986,987,988,991,1009],[1027,288,293,318,322,333,334,341,19,77,436,459,473,474,484,489],[493,495,156,509,516,525,526,527,528,539,544,545,553,554,560,561],[562,568,571,572,574,576,577,578,579,580,581,582,585,597,598,599],[603,604,611,612,613,614,615,617,619,620,621,627,628,633,634,636],[187,639,640,641,642,643,644,647,648,651,652,653,661,666,669,670],[673,675,676,677,680,682,684,686,689,692,693,694,695,697,698,704],[705,706,707,709,710,714,715,716,717,720,722,723,724,729,731,736],[737,738,741,745,749,750,752,754,757,759,762,763,765,766,767,775],[776,777,211,778,779,784,785,787,788,790,793,794,797,799,800,802],[805,806,808,814,816,818,819,820]]
def s17_d_4 : List (List Nat) := decSt W_tab 353 [0xd2bf9ad]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelNA s17_T 4 s17_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelNA_nil s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 1 = s17_d_4.length := by decide +kernel
def s17_d_5 : List (List Nat) := decSt W_tab 353 [0x73daff497,0x27da502eef,0x412ff56edc,0x287c2567cc,0x27d9acbbfd,0x27d1ba4174,0x27d1c96af3,0x27d9a6fb50,0x12289eca68,0x27cc8b1190,0xd2b2b69,0x121e08348b,0x1311e75c25,0xb028a2eaf,0x3c781bf6a,0xb028df42c,0xaddc58964,0x280dfdff53,0xadb350c4c,0xaddc4707c,0x287c256668,0x27d1b0acbd,0x1228868fff,0xe7de7a867,0x27cf0fc85f,0x12f7dd09ab,0x692b917b32,0xaddc51b14,0xaddc49559,0x1b94bf7c1e6,0x1228860adf,0x287c257b0b,0x122887340a,0x12296a34d5,0x1228b960ca,0x6c7a694cb3,0x1d1de1345d,0x1228843005,0x12288290d3,0x1cf3eab8b0,0x12288247e3,0x122984d340,0x1cf14b6fbd,0x12293aabd7,0x121e16a428,0xe78b5ffa0,0xaddd63a9f,0x12cb1d4a0e,0xb05295ed0,0x3d7843c58b,0x230653508d0,0xaddc58c26,0x165f0e89498,0xaddc58d87,0x137ffbac7f,0x1f68d1f2457,0x1d1de13467,0x12288616e2,0x1cf3eac67a,0x1cf3ec4c7b,0xb6df7c72f,0x12291c3fc7,0xb6e08e3f8,0x1228843107,0x1228861776,0x12291c4c30,0x1d0653f3c8,0x1228867b4d,0x12291e32f1,0x75547fc25,0xb3c2734bc,0x1d28a0810c,0x1cf1a680e8,0x1e4b600dbc,0x1d4fae6766,0x1d4fae1cf0,0x8963e07120,0x122885c3e5,0x1cf271f393,0x1228851365,0x1cf1d609c1,0x1228836c12,0x1dc5a97729,0x1e31282c72,0x27c4e309960,0x1cf1974ae0,0x1cf299e168,0xadf1314c8,0xaddc47142,0xaddc47143,0x73f481713,0xadf6a8b76,0xaddc47144,0xaddc47145,0xadf6c7237,0xadf14fb89,0xaddc60840,0xade107e40,0xade1fb448,0xaddc609a1,0x1218d8414c,0xbc03986bad,0xaddd5f029,0x73dafae44,0x121b777433,0x85cba32401,0xaddd5f5ad,0xadb34decb,0x1218d841ab,0x182da638264,0xee19551c3,0x121f2e24d6,0x121e62b35a,0xef92e02ec,0xef68ed2cb,0x121f505e68,0xf381a8604,0x1867543c903,0x73db03143]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelNA s17_T 5 s17_d_5 := levelStepA_fast (nl := 1) (nx := s17_x_4) (decHints s17_P 14 [0xc0d2b30b332d1a5932d881a32d3]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 119 = s17_d_5.length := by decide +kernel
def s17_d_6_0 : List (List Nat) := decSt W_tab 353 [0x462ad96d7fcd6,0x107f1c5157e,0x1218c724b6,0x19f4dc0da4de,0x107ef23fa79,0x18f7caaec418,0xaddc519b3,0x412ffedeb8,0x27d1ba54a6,0x27d9acaa19,0x27d1ba414f,0x27d1b0bf8f,0x27d98e4fec,0x1228861f04,0x36e8273cbb72,0x36e484978fae,0x18fb684bf686,0x121e094ba7,0x90ae520288bf,0x59d872c40001,0x190aec4509aa,0x59cd70492c97,0x1311e74a41,0x19ea13487267,0x190a0acaf33d,0x190a0ac725b8,0x1931a5632838,0xa49444221c66,0x121b82ddce,0x1cf406f64b,0x1909dbb23c51,0x1216447969,0x1909dbb23c4b,0x1ceec891e6,0x190ab7d54716,0x27ec56513c4e,0x1a2040bd437a,0x14e128207e5a8,0x18f7c82b6fab,0xadb41c546,0x1cf406f108,0x18fb68304151,0x13f7fc561b72,0xe7de70c78,0xe7e091064,0x1bbbea1902fb0,0x19354045492f,0x2829ce6b15cc,0xf3ce181724c,0x3311415eb2e,0x1bbbe97119373,0x14390e53602f,0x1a349f91ee08,0x121b6833a3,0x1a325445e90b,0x145675c3ea6,0x18fb9ff2fe83,0x1444dfdcfd64,0x65420799cc,0x373b4b3ced9f,0x19522ef15477,0x19522ef143ee,0x195263610668,0x8ba00c7ab5ef,0x6542079989,0x8be85a95e029,0x1c21e00e8e6a,0x1c10dea759482,0x77b68c96985c,0x470ac902e8d32,0x654207a5d1,0x121b66578b,0x19522eef6814,0x654205bdaf,0x19522c503531,0x653f668acc,0x18f7caaeb0ca,0xaddc50665,0x19522f1d0080,0x8ba048c9bb41,0x8be85d36e67f,0x60ec2d200ccbf,0x33bec9a03b1,0xef66003dffb1,0x190c33ff8b19,0xef5afdc4fd07,0xad92c217b2,0xef682972aae4,0xef65d649158a,0xad9022e782,0x1cf3ec4bb8,0xe7de4f9fb,0xe7b45c718,0x36e4a3f33af2,0x18fb87a7a1ca,0x36f327167938,0x36e8249d870e,0x36f2fd219f8b,0x1909e0d60663,0x27d1f151e4,0x27d257fe9a,0x27cf117cae,0x36e8273e8ff1,0x36e4871ca17e,0x18fb6ad10856,0x36e487310e4e,0x18fb6ae57526,0x36e8273cb73e,0x36e8273cb74f,0x36e48491db6b,0x18fb68464243,0x36e4871c4d68,0x27cf117c3b,0x18fb6ad22df4,0x18fb6b87097d,0xe9abde6dc,0x167b81bdd32e,0x1a327e3ad338,0x1c0c59c5a466e,0x125fcc2231,0x1960ceeba40a,0x9fa2e02a3800,0x1a2788ddc134,0x90ae4f63547b,0x1d5c329592ad,0x1a4bafed5060,0x19ea13468ba3,0x1909e0d5f63b,0x18f7caaec57f,0x121b683353,0xefbcbe08025,0x190a1545b854,0x1cf3ec4b75,0x2834a6ef3695,0x85c8f2dc9b,0x18fb9f4042a7,0x1443e967f308,0xe7de709ba,0x18fb9f3e6c17,0xe7de522f8,0x1443e6df1678,0x13f7fb4283b5,0x18fb682f9d3a,0x13f7fb73d7bb,0xe7b45f2d5,0x1443e9679ef2,0xe7de71780,0xe7de709e1,0x1867a74e244,0x1443e9c2bf41,0x28310c0f29e0,0x190b62407f70,0x29ffccbd9fea,0x1c3021a44081,0x1b2bc8241cd6,0x2b9fc1214ad46,0x1909e0d41a87,0x28310c0d03b1,0x2831096dd0ce,0x6db6f02ef76e,0x18fb6ad0805d,0x18fb6acea4a4,0x13fb98bcf12e,0x144049561b31,0x36e831b994a3,0x36e8249da403,0x36e8277989c6,0x18f42acc44dd,0x27e8b8f2117a,0x18f7cd031412,0xefbcc086dfa,0x13f4b43ea3dd,0x37a7c065d231,0x36f327168ddb,0x190b20b4e23f,0x36e824b9fbd1,0x36f2fd3e144e,0x1909e0f27b26,0x36e4871cade2,0x18fb6ad1a988,0x36e4871c8328,0x18fb6ad0ea00,0x59e32e7108a1,0x36e831b9b198,0x36f2fd21d975,0x36e8329f785b,0x59d988adeefd,0x36f40890a442,0x59e32e710712,0x59e32e6f204f,0x59e321532faf,0x36e831eea440,0x36e831b967a9,0x190a0afe3641,0x1228b961f7,0x1262324652,0x1d3ab65ecf,0x37d32f940cff,0x36f3271677d3,0x36f327149110,0x36f2fd218f55,0x190b20b4cc37,0x190b20b2e574,0x29a56b1b7e51,0x4849d19468622,0x36e831b9738b,0x36e831bb4e1a,0x1228860a6f,0x36e831b78b69,0x36f2fd1fb346,0x1909e0d41a1e,0x36f2fd218f14,0x36f2fa808078,0x36e831b96747,0x122884239c,0x36e821fc67e6,0x36f2fa808063,0x1909de34e73b,0x36e0e6f9b3c3,0x36f3319339b0,0x1909e18c7f75,0x1228868ff3,0x122984d499,0x36e8a515acce,0x18fb689db0b3,0x36ea7fa2b423,0x18fb691760f3,0x36e87dc3c1a2,0x59e323f08412,0x36e90b57e898,0x14904dd9c27,0xeb28bd65c,0x36e90b8b3ef3,0x18fbb19a9368,0x18fbb198b7af,0x36e8273acb6c,0x1494ba7afa2,0x121e3cac7a,0xec4af0d12,0xe7b4680db]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelNA s17_T 6 s17_d_6_0 := levelStepA_fast (nl := 119) (nx := s17_x_5) (decHints s17_P 764 [0x3893932d5b5b32a932d88888884b351a,0xdb59eb1a1ac4d0acb0b4d0e0a32d6b6b,0xb590b342d35959d4d3fb1a590a0aeb59,0xb859c4dfb59eb598813dcb042db6d0ad,0x6933d0bfb1a0ba1d30830383591b13de,0x911d23d2b0bb6d1a5923dfb881afb069,0x1d3083c4d8ab4d091a469e4ddb5433d6,0xeba59eb0e5942de1d0d4d0933eb59e,0xa82bdf1dc0d4b30c93b1a1af1dbaba59,0xdcb318bc0da1d0a62dbaba59113dbab,0x1d01dd10c4b52dba5988ac10c00962dc,0x32a532a79272d2b30833838f1deb3590,0x959898830d8c9796c98fba943533385b,0xa5c9a0df4d6bc91b0c9c9f4d49ea5904,0x88c92a50ec92a2aa0d43d54943d88c92,0x92a0c905d10dea6b0ea88c92a5c911b0,0x30d05daa2a1baa30d5b792a6a905d6bc,0xb0d9b91271d9598a0cb85b32a530e2a5,0x1a393953d10deaea010dbbbabb893bd6,0x765b79b20ca90b70c99953d6b3b1a03b,0x592211d49c6d3305f815d329330d5b79,0x69a0d597a269eb59259a0d597a20e,0x35e943dda63d80d34bd50d254bd82042,0xccb3c961e329c6d1944130c63d35443,0x3d83d4983d595935d35d73d5935d0a33,0x94959cb6909015d4933000983d591597,0xeaea0bbba25d49bb9b10d4abaea598a4,0xb0e79d6dcb31b03e33901d49d849d10d,0x39988854c9c97b4730d5b79796a9a0d5,0x5b7964a95b0e7963d294630c6b1b041e,0xb42a85b352a332a385b32a5332acb30d,0xc0d09a3d730c34a93d88c92a50bc9c97,0x1d4955dcb3382b05f0945d379a3d0b8b,0x4d1cb0b4d0ae6d30adb0a2955d190b51,0xb81a590a9a8db590a1b3910a495bdeac,0xba9bb1aa965d10d9b593b10dba5910de,0xed3914a342d493b9bfbd4d65da9bb1a2,0xedb3d06975d0004a140d095bd5a85d1b,0x4949e6db6d0a0a13d3d6ba98b3d882db,0xa1de3d10d13d49e3d491b85d6949db0a,0x59c6d11d0b4b9b0365d01d823df6d1a9,0xd3deb594959cb1bbb59f6d0eb594a1bb,0x795b79685b7917a117ae6d1efbbb5949,0x97980d995bd3b7a39679a94795b7930d,0xea999800d16b992b9a30d795b7965b7,0x30d5b79765b7979e30ca90b71]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := decSt W_tab 353 [0x36e8274be7ae,0x121e076f81,0x18fb682fbcf1,0x13fb9b4c708e,0x18fb682f7401,0x18fb6b870818,0x18fcca23b0fe,0x18fb659fc2d8,0x13fb98bc7675,0x36e4871a3d57,0x36e481eb105b,0x36e8273acb0a,0x121e05875f,0x36e481eb1046,0x18fb659f771e,0x36e4bb8dc253,0x121f0812bc,0x13fb9b4c4069,0x36e9354903e5,0x13f7fb371b4d,0xe7b45f9b9,0x18fc63e35bf5,0x48f5506b4e830,0x5a8d0c135a58,0x494513616d711,0x121b683fbe,0x19bea41a4554,0xd1b7309aef,0x19bea1792a4f,0xd1b48f7fea,0x18f7caaec83b,0xaddc51dd6,0x1960ceebb8ad,0x9fa2e046acc3,0x90ae5220e020,0x59d848eb9c75,0x1a4bafed6503,0x12cb1d4a05,0x190a0acaf49e,0x190a0ae57d19,0x1931a5817f99,0xa4944425eb4c,0xa49f0fa89ba4,0x1909e0f28777,0x121b84c48f,0x1909e0f28771,0x1cf408dd0c,0x12401af62a,0x190a0588b90c,0x1d189f0ea7,0x1909e0f304e7,0x14e128f27a525,0x27ec8027b90f,0x18f7f2c000ab,0x14e1282263d09,0x18f7f201ec6c,0xb05184207,0x1909e0f27b43,0x27ec8027b104,0x18fb6ad114a5,0x13fb9c198246,0x18fb68fcc240,0x13f91653e501,0xe7de887ab,0x1b7b514225e6,0x28e64587b81,0x1443e967d4b2,0x191f91de332e,0x28142003ffcb,0x45d5751f8066,0x14239ec9973e,0x13a9eeae8f,0x121b6833a5,0x2306534fc67,0x15b84b152cb7,0x18fb87a9e78d,0x18fb87a9e796,0x1423628b78ee,0x14235fec460b,0x13fb9b5d6f01,0x142396ec06db,0x167b845ee5ed,0x21a96a2454346,0x1423627c6f06,0xe9abe28eb,0xe7de8890c,0x2b36b6330940,0x49d8a062e49c4,0x9fa2e02a71ea,0x18f42af432b2,0x27e8b919ff4f,0xefbcc305bcf,0x1a27c7cc2c62,0x1956187cfbcf,0x910516251ee9,0x1960ceeba2a5,0x1960cee9bbe2,0x1960a4f6ba27,0x1b7efbdf740d,0x1b7eeec3836d,0x1960b212b6e0,0x1960b210cebe,0x1909e0d41ae8,0x9fa2e0284bbb,0x9fa2dd8918d8,0x9f90ca024c38,0x77c18f0f9aa2,0x77c18f0db27d,0x77e929a9b4fd,0x77b699b294f8,0x77b68c96a458,0x77b689f58953,0x77c16279a1d0,0x1909de34e764,0x7896b1eb3d2d,0x77af4ef2d530,0x18f7caae1ac4,0x90af0ec9e419,0x18f88a14b7eb,0x27ed183a8488,0x1003b84c8903,0x7831cc1fde,0xa4947b34c7f0,0xa4eafb28c1ea,0x1a2788dfa953,0x1a2788ddc12e,0x1a277bc1d08e,0x4a78264f40e49,0x1955d9908520,0x1955d98e9e5d,0x90ae5204673a,0x1909e0d41ab1,0x90ae52027f18,0x90ae4f634c35,0x14e12c636832b,0x909c3bdc7f95,0x27ec58d4d2eb,0x1955cc72a189,0x909c3bdc778a,0x1eda346cbac57,0x13171c2757,0x121b6833a6,0x165f0e8882f,0x59cdac9851a0,0x18f8099c819a,0x27ec97c24e37,0x190b45696f5e,0x1ae37a08cec2,0x137ffbac76,0xf529289a352,0x59d872c4015c,0x59d872c3fffa,0x59d848cf177c,0x190aec450b05,0x190aec4509a3,0x295d1d00303d,0x59cd7d68e275,0x59cd7d66fbb2,0x59cd704b0b12,0x59cd7d68d64b,0x1228860a79,0x59d848cd3b6d,0x1909e0d41a60,0x59d8462e088a,0x59c632a73bea,0x1909e1bdef0f,0x122886b3cd,0x1a4bafed4efb,0x1a4bafeb6838,0x19ea134873c2,0x19ea13487260,0x15d11e8b39cda,0xa49f3980ff29,0xa49f0f8c16ab,0xa49460faffe3,0x190a0acb2bbd,0x190a0acb2bc6,0x190a0acaeaf6,0x190a0ac90433,0x1909e0d60278,0x1931a56506b3,0x2826338ad350,0x190a0acadeae,0x190a0acadeaf,0x190a0ac71c11,0x190a0acb118a,0x190a0b0d6aee,0x1909de34e773,0x1931a2c3ebae,0x282630e9b84b,0x18f7caae88d3,0x5ec262092acb,0xa4944425e1a4,0xa4944423fae1,0xa4944425d55c,0xa4944425d55d,0xa4944425d670,0xa494442212bf,0xa49f0f8a3a9c,0x1909e0d41ab2,0xa49f0ceb07b9,0xa48cf9643b19,0x121bd0c64e,0x1cf454decb,0x1229e018c9,0x1909de35a2a6,0x12288679e3,0x1909de353456,0x18f42a9ea2c5,0x27e8b8c46f62,0xefbcbdacbe2,0x12288657f8,0x12288657a8,0x121bd0d2b7,0x1cf454eb34,0x12288753ca,0x190bbe041555,0x1229e018d2,0x1909de46bf6f,0x12288679ec,0x190bc0a34576,0x1909de46511f,0x1228936487,0x1909e0e536c9,0x1cf3fb8c64,0x1909e0d6026d,0x1909e0d60237,0x18f7cabf3067,0x27ec58e4fd04,0x1909de460431,0x1909de4603fb,0x1909de4603ec,0x1218d84104,0x1909de4603e6,0x1cf15c5981,0x190ab7d54871,0x27ec58e503e9,0x1a2040bf21f5,0x14e128209c423,0x18f7cabf3746]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelNA s17_T 6 s17_d_6_1 := levelStepA_fast (nl := 119) (nx := s17_x_5) (decHints s17_P 488 [0xdced82d4b3d6acb2bd07d291985d207d,0xd92d140c07d0b99140c6b137ad3d69c3,0xd4b60b99240c80d99db80d240c9b0192,0x1af3ddedea4b089f6d340c92dd9729e3,0xd01df3d3b93930d5b5b36a9f3d84b30,0x540c3b195d34949395d345d493093493,0x4904dc0d4b30c904dbaba490baba540c,0x9a2d8b2b310ea9a2dbaba3b1baba6bba,0x9a2d01d04d3eb01d01d640c88a640c10,0x1595988c92a5c985b32a5332ae979241,0xb3b2d13a9a5d499b59159b9b2d599a9a,0xcda3c92934b32ac944c91919b2da5dc,0x983d0ebf973d0ba9ba1385b32a532a74,0xb313f934930b3f959598bc9baf9aa4bc,0x59d590a9a1db595930d30d8eed3b1590,0xdcb359d13cb3b5d499b591495959b9f9,0x2dd2d110d10dc2d494a10dbaba59d8b5,0xeed1c5d3969d14a090ea5ac5d394a08d,0x8939493b11afb394a0900ba90917d17d,0x1101a591bab027da40cdb34b095d1e1d,0xd88a5901eba0e598c40c1100b40c493b,0x40c69cb6979dc0d3a1a086b0e4b31a79,0xbaba89d35989d38594a1bbb911a5949f,0xb590a69fb1a59cb01e69f1d79dc0dc0d,0x1a1b0e1a37dbaba590ba1e81a59cb0e,0x40cdb0eb1a590a9a06b00037dc0d3b1a,0x598a9d85989cb00eeb1a5999df40c69f,0xbc0dc9e5d61d1cb0f0d5a0e0ad5d01a,0xbbc0dc0dbaba47d06b071de5d31a090d,0xdf5d61d49590ababaf0d8f0d0a57d1e,0xba5990d0691be5dbb1abbc0dc]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 : List (List Nat) := decSt W_tab 353 [0xaddd58ce1,0x1909e101b275,0x190a1547a073,0x27ec95231e16,0x2834a9904954,0x279387581d95c,0x1909e0d44781,0x1cf3ea9d1c,0x1909e0d448e2,0x1cf3ea9e7d,0x1909dba4ed04,0x1ceebb429f,0x1909e0d41a3b,0x27ec5643e4fc,0x121baca5fb,0x1909e11a68dd,0x1cf430be78,0x1228860c2e,0x27ec58d44645,0x1228860bdc,0x1228867b44,0xefbcbd5179f,0x2834a6ef2e4f,0x12297f1efb,0x3a448c50da1d2,0x27e8b8bf09b8,0x1228c896e5,0x1228c896af,0x127729e8df,0x190a3c97abc1,0x1d4fae015c,0x1909df5b95b3,0x122884f932,0x63651338ccdd6,0x27e8b8bf2129,0x1909debfabe1,0x1228848820,0x12291e2688,0x27e8b8bed6b3,0x1909def3023c,0x14e128f25a85a,0x27e8b8bec204,0x18f530bc52e0,0x14e127f68a91e,0x18f42a98f561,0x73daf4afc,0x1909de93f08a,0x190a1a841890,0x1909de34e758,0x27e8b8beba1e,0x27e8b8beb9ff,0x27e93bcab90b,0x283be1f1e951,0x27e8b8beb9f9,0x2793872e0be57,0x2914cee4e229,0x1228860c44,0x18f7caae1ab8,0xefbcbde9159,0x279265f59f1b7,0x4b17ab69a14a8,0x3674eaa65c3,0xefbcbdfd68a,0x1a2040bf9f65,0x1218c84cb2,0x18f7cd0c95d7,0xefcd1f87bfd,0x121b6964f5,0x4bb73155df26a,0x36e89ad20c5,0xefbcbdfd94c,0x14e1359090a63,0x121b696656,0x1d7574014878,0x1a7c69948c0cd,0x121b6926e8,0x14e128209b84e,0xefbcbdf6578,0x14e0b4465f4fb,0x18f806fd4510,0xefbcbde91d0,0xefbcc76b5b4,0xefbcbde915f,0xefc4ee1158b,0xf4ef50845d1,0xefbcbde9186,0x72b31f90e64f,0x2a892df18110,0x36d7d87408604,0x27c50d1a7fc,0x27ec58d59296,0x27ec952311e8,0x1cf3ec827c,0x64a4cbc7cb137,0x2834a9903d26,0x1cf3ec8d84,0x27efa5104838,0x2c78782c8b19,0x279387581cd2e,0x1cf3ed3e04,0x15bf8617e7b9,0x4c6155ee1fad5,0x129be0758c,0x121b683f88,0xbc062869e9,0x1218c72483,0x19a8f070f949,0xbc03874ee4,0x103447da95914,0x18f7caae7dc5,0xaddc4d360,0x13f8934d9b58,0x77b68c96983b,0x77b68c969929,0x2ab50636789,0x77b68f45091b,0x77b68f340aa8,0x77b2e9e431b3,0x18fb659f7747,0x15f95e2dbfc9,0x1c66a8412ecd,0x1ee0c1e7343f4,0x12748e8a60,0x121b683f8c,0x85cb93ef5a,0x121b66576a,0x85cb920738,0x1972b5dc7eba,0x85c8f2d455,0x18f7caae8349,0xaddc4d8e4,0x121e076433,0x13fbda49c75a,0x18fb6ad08c60,0x18fb6adfc107,0x59cd72f96fd5,0x13fb9b4c7e58,0x18fb6bb877b2,0x13fb98bc843f,0x59c9cd98986d,0x18fc39f059e5,0x18fb66062679,0x13f4755220c5,0x121e07701e,0x149b221eaf,0x18fb6ad08d60,0x18fb6ad08cd6,0x18fb6ad08cf4,0x18fc39f0664e,0x18fd4a9dda79,0x18fb7d9ed7a2,0x18fb6840aefb,0x13fb9b5d6298,0x13f812d37e46,0x18fb6afc4778,0x13fbd7aa9739,0x13fbb0550d6b,0x18fc85fac0ce,0x18fb7d384942,0x13fbb054fcdf,0x18fb6adfc0da,0x13fbb054dbc7,0x18fb7d38283e,0x18fb7d382829,0xe904e7dc4,0x18fb9f423576,0x1443ec17c277,0x18fb6b6a842b,0x13fb9b5d5d14,0x1443e9788f94,0x132c13cca3,0x13f812cff455,0x18fc3c8f966f,0x13f812cfcc58,0x18fba47eaef5,0x144b247b4a96,0x18fc85fab5ef,0x18fb688d99db,0x18fb6ad156ea,0x18fb688cbd23,0x121e07a684,0x13f7fb64a1b3,0x18fba47cc6d3,0x144b21da33b4,0xe7e3107bf,0x166235d36f44,0x4d46004e4f132,0x13f472f1af85,0x18fc85faf7f6,0x18fbe771bd62,0x18fb6bf741b1,0x18fbe617ce6a,0x18fbe6087a0c,0x121e63ad23,0x121e0a20d2,0x121e62b22b,0xe7e422488,0x1582107eca06,0x13f472dcc53a,0x121e09ae5f,0x1443e6d778b2,0x3a448ba8f0595,0x13f472af71bb,0x18fc24f4fd24,0x121e905443,0x13f472af3eb6,0x18fbe8a7aa2d,0x13f472af2221,0x13f472af2208,0x13f472af2202,0x14a920fdb2ce,0x16987067e9d3,0x1867a72f5ff,0xe7e403dc7,0x144447cc15ea,0x18fb688ab549,0x1443e9c67c38,0xe7ba10ae4,0x15d5347efdba,0x18fb682f71d1,0x13f7fb37fbf2,0x121e09273b,0xe7bf88192,0x1a73233398c4,0x1218c724e2,0x1a6fc73c1000,0x182da52659b,0x18fb682f720c,0x13f7fb384d4d,0x147a23fc08ee,0x18fb68312fde,0x16a6e3ce2cf4,0x121e0852e1,0xe7bd093bd,0x18fb68309830,0x151cd3b95d07,0x13f87e42fd9c,0x18fb687b7f41,0x18fba47ed9b4,0x15b10d7156b0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelNA s17_T 6 s17_d_6_2 := levelStepA_fast (nl := 119) (nx := s17_x_5) (decHints s17_P 660 [0x1a06969f5d71d20d1a5904d37d90d71d,0x33550cc0d3b1aebc9c97b4b3331a3b1a,0x1fa8bc0da9650c8bc0da96b6bc97b4b3,0x906d7b8aba1ba6b0eba494921de5dcb3,0xcb6906da93ac0d1a9db3a96bc967da94,0x10359493eb0b3691bcb1a1a594935d69,0x3b13b11a9867da2d06d33b1347d34a09,0x36d3b10a2e49c0d26d4926d495acb0b9,0xaba3b1ba1e4977d3b10a49db0a0a0e49,0x87d8bc0da91fac0d36dc0da977d187db,0xa4936dfafedfed4935d6bd6935d3b10a,0x149b90a149b9d497a7bd6949bb493b10,0xfa21dba49fa14977d0bb9dc9d49bb57d,0xd8bc0d8d9d0a121df5d20da94962d87d,0x5989f9f9a7d32b49369f9369693c98e9,0x59eb595910dea950c88bd49ea5904949,0x9f99bd01df99bd9b5910deb0e5910dba,0x91495949b9f9abd499b5969495959cb6,0x9bbba598949ea10da50cabd8bbd499b5,0x5959f969f901dc7d10dc7d49eaea0494,0x2df9dd50ceac50ce7de7d49d7d596949,0x333db97d3b1a00e3b833301d846d01d7,0xb3330ad16d31b0334b33abe9d31b034b,0xa0b24d8f9089824d5a100a814d31b034,0xe2d391a956d10d24d7b1b98e2dc9ab01,0x5b3796379e2d56d01df7d39f93956da9,0xb9259940c834d00d122b9a135d59d30d,0x110d10d44d79f2d3b259d7944dded34d,0x3965b7954da9f2d391cb354d10d34db9,0xf2de9b912fb130d844d4bb90e30d5b79,0xb2bd5a1190a0acb2bdcb29195a1b8c5d,0x95af50c5a0c9eb9999e5d02d2a28a9dc,0x8dcb2900a0a7b2a47d9999f50c5b799,0x9cb2bd7abb3b7a6a5d96a7957d66d798,0xe8b80d0180d3060c64dc9404b364d5ad,0x260c18d06b9911d99160c997a6b0e990,0xccbd9940993cbd360c18d6a07a35f99,0x2938b0e80d28d3560c1b996b993cbd46,0x33660c38d0b70c94b3876d76d560cdbd,0xd7942916d1e7967d79760c28dc9404b3,0xca9d9429a9cb2bdcb29195a26d860c28,0xa966d329a9a92ad10d08df9ab49b9960,0x9429b9dd9cb2bddbd29197bd6a77d2ad,0x880fda60c76dd]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3 : List (List Nat) := decSt W_tab 353 [0x1778931d5c2e,0x18677d3c31c,0xe7b4786d9,0xe7d211f2e,0x38f10985bac,0x144b24b63bf5,0xe7b91d4dc,0x1a81dd642949,0x18fb6ad15c55,0x1a81dd8faed4,0x1a81dd8faefc,0x18fb6afc3d08,0x1aa60471db5b,0x18fb6ad18875,0xe7b47883a,0x22e5fd4ec1d15,0x194f07a47bc,0x22e5fd4ec543d,0x13fbd79c32c9,0x194f07a7ee4,0xe7de7b1f0,0x26081c32c9d1d,0x1b91787eec6,0x26081c32cdf4d,0x1443ec098a27,0x1b9178830f6,0xe7de7de10]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelNA s17_T 6 s17_d_6_3 := levelStepA_fast (nl := 119) (nx := s17_x_5) (decHints s17_P 94 [0x30d5b7976a9b60c38d797297d7997d79,0x942e9d79b60ca9d971a9b60ca9d971a9,0xa5390e2ab60ca9d9729a9195c60c64d7,0x2a93d88c945c92a88c92a5c97b488c92,0x2a88c92a5c9c92a7b493d88c92a5c90e,0x88c945c9c92a]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6 : List (List Nat) := ((s17_d_6_0 ++ s17_d_6_1) ++ (s17_d_6_2 ++ s17_d_6_3))
theorem s17_l_6 : LevelNA s17_T 6 s17_d_6 := (LevelNA_append (LevelNA_append s17_l_6_0 s17_l_6_1) (LevelNA_append s17_l_6_2 s17_l_6_3))
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_6 : 747 = s17_d_6.length := by decide +kernel
def s17_d_7_0 : List (List Nat) := decSt W_tab 353 [0x2273da5d12796b,0x1527aede8426,0x36e8dc26879f,0x1c1b1b074935,0x59ce27d40fc6,0x68118a4b6ed82,0x12d2f143fd,0x12d2ef5bd8,0x121b683352,0x19f4deaeb37a,0x107f1c50915,0x4ed4cf1d07750,0x36e831bb4dec,0x27d1ba2f6b,0x59e323f447f6,0x36e82771e524,0x36e8273cbb4d,0x36e4871c2daa,0x18fb6ad09482,0x1960b2149141,0x1955d99078be,0x59cd7d68d613,0x190a0acade94,0xa4944425d542,0x1228861eea,0x1228825165,0x1909e0d423ad,0x121b6660c5,0x1909e0d423a7,0x1cf3ea7942,0x13fb9b68ae29,0x2272aaa97c11a9,0x13f7fb481c64,0x18fb6ad0804d,0x13fb9b4cf4ee,0x13fb9b68a8e6,0x1bbbe97155754,0x13fbca7f7610,0x18fb9762df68,0x263e1ce714653d6,0x1bc4cafc7c4b52,0x190b1398dceb,0x1bbbea19217cc,0x2286d8e1e0f71a,0x190a0d6827eb,0x18f7f9e1546b,0x27ec88072108,0x14641507ad,0x13fe300163ae,0x18fc9d93658e,0x2272b040e61138,0x18fd5f956855,0x1220808d5b,0x1bbbe971555ef,0x263e1ce546d5a4f,0x1bbbe97136f2c,0x1972b89fc844,0x18fb9762be50,0x18fb9760d62e,0x13fbca7d89cb,0x2272ae4980d9a8,0x18fb683030c5,0x2272ae78b35ade,0x1b8e3239aafc6b,0x2272ebbf174fa2,0x143910e35a48,0x12ff837625,0x2272af3ff5a495,0x13fc91c1af50,0xef5b3f529857,0xadd1b082d2,0x36e8662b11de,0x22ea52baae875a,0x8ba00c7a9215,0x36e8662b11d2,0x1a3295d38461,0x77b6ce24333f,0x59cdb1d899f9,0x470ac902e8e8b,0x125cf5ce30,0x125cf5ccce,0x125cf3e60b,0x121b683344,0x19522ef143cd,0x6542079968,0x146bf29810,0x36e8273e8f7c,0x13fb9b4d27f3,0x37839bf94371,0x13fb9b4c2d61,0xef5b0ae2d5c3,0xef5b006613e6,0xef5b00642d23,0xad9d40c03e,0xad92f75615,0xad92c3ffc3,0xad92c3fe61,0xad92c2179e,0xe7de6d5b4,0x14404e873472,0x36e827537911,0x36e831bb4f4a,0x36e8276a4a1d,0x59e323f447f3,0x36e82771e521,0x36e8273e8f1d,0x36e8273e9ded,0x36e8273cb72a,0x36e4871c2987,0x18fb6ad0905f,0x2272d60e0f26cd,0x14235fdb3188,0x1a326163c1cd,0x1960b214929f,0x1955d98e91fa,0x2286d8e1bebc33,0xe2f071f82ce221,0x22869f0707ddcc,0x18f7caae1be4,0x22869f0707ddc6,0x27ec58d3e881,0x12748c973a,0x144ec1eb9394,0x18fb6ad08049,0xe7de6d5e4,0x2272ae49809a39,0x13fb9b4ca4f4,0x13fb9b62f9e6,0x2272ae46f7bda9,0x13fb98c3c864,0x18fb682f7974,0x2272aaa9765d66,0x13f7fb426821,0x2272ae49804623,0x18fb6ad07fd6,0x2272ae85cf4b75,0x18fb9f404250,0x1b8df1243b8224,0x13fb9b4c50d7,0x13fb9b4c50de,0xe7de6d571,0x13fb9b62f4a3,0x1b8e444d31d836,0x1bf1a877ba78b4,0x1443e9677b11,0x190a12a8707f,0x190b624080c9,0x1c3021a441da,0x190b79d931f2,0x2b9fc1214ae9f,0x2286d9139136bc,0x190a12a87052,0x190a12a86ef0,0x190a12a6882d,0x1909e0d5f640,0x193c7de912cd,0x28310c0edf6a,0x19a924e48275,0x18fd03d3ba95,0x3c27486787f5344,0x2b9fc0797ecc2,0x18fb9ca30555,0x2272f2fcbb1944,0x2272ae49801d45,0x1becac4858844f,0x18fb6acea48d,0x2272f2fcb93d8b,0x18fb9c9f3670,0x18fb6acea483,0x14404e85482d,0x14404be6154a,0x18fdff83e032,0x190bdadb26b7,0x18fd64d5af5a,0x4bb61e3a1bc829,0x36e831bb4f5f,0x36e8273ebae2,0x36e8273cd41f,0x2272ae49803f59,0x1bc4cacd492fc0,0x1dabbbb39bc3,0x22ef6100385032,0x1909de350c59,0x22869f0707fac1,0x18f7caae38d9,0x27ec58d40576,0x18fb65cf029c,0x13fb98ebb639,0x13f7fb6a55f6,0x36e8b4d2b5b0,0x36e831bb63ed,0x4bb11e4ddcd74c,0x2272ae499e7de4,0x36e8273e8f07,0x4bb62cb0213e0c,0x4bb61e3a47835f,0x4bb61e3a4f1e63,0x4bb61f5fc0d678,0x4bb62188f581ab,0x4bb61e3a1bc811,0x4bb61e3a1bc6af,0x4bb61e3a19dfec,0x4bb61e1d42cea2,0x4bb14614ee86a9,0x2272d610b02d41,0x36e831bb4f74,0x36e831bbf617,0x4bb62c93d312e9,0x4bb62c9375e7f8,0x59e32e71086b,0x4bb62c937d82fc,0x36e831eea599,0x1228b961ee,0x4bb62cbd3d2eb1,0x36f32716792c,0x190b20b4cd90,0x4849d1946877b,0x36e831bb4f47,0x36e831bb4de5,0x4bb62c93484485,0x36e831b96722,0x36e8249d7682,0x36f2fd218eff,0x1909e0d5f5d7,0x4bb61f64ff36ba,0x36e8a51794ea,0x4bb61e1b0fff59,0x4bb6218b94b1cc,0x36ea7fa49c3f,0x4bb61e1b89af99,0x4bb61f8ef238ca,0x36e87dc3c2fb,0x4bb61e1d70709b,0x7bf23493d72590,0x59e323f4468e,0x59e323f25fcb,0x4bb620b497473a,0x36e90b57e9f1,0x4bb61e1d780b9f,0x130222a646]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_0 : LevelNA s17_T 7 s17_d_7_0 := levelStepA_fast (nl := 747) (nx := s17_x_6) (decHints s17_P 3727 [0x7909da393a3a4342a2a6b737e932b729,0x2fb1a82050e82e200902e5d60c79793a,0x22109125232df98212f93f9221091252,0x2d0e89f92f9cb5b2b4b5491a49212f98,0xa8982200fb58981e24e05e5f91a89491,0x8988c4d3b1122ab249c00c2e1be2b4d1,0xaab89899b8949ded8a8a7bab7e894a1e,0xa838333cb83f99b3232bbb581bc4d7b8,0xa341d41d792a3a33835b3332a0bd4d31,0x13daa42d793a3b4d6b09332d79841d33,0xb0db00d9d9170c120949b91e12226292,0xd40d0fb1a59cb00eb5959691691cb00d,0xd0eb595952d36923d0aa1d8359fb3040,0x1d270c7a222f1d69e1d3e4d5933d0a40,0x7a219221923d697a1e244270c27a252a,0x370c7a257a33d370c7a2262d221946b2,0x94470c72d33544e1d470c3335434872d,0xb54f1d6911d811ddb5191911d43d11d1,0xb59cb006931a69159db1e0469f4d11dd,0x1105d595915910b3591159db859111ae,0xa25d10a159853d11db0a1d1a0a109109,0x35953d4bd152d381ac6d3db0330931a1,0xd5912d35959159db85912d383d3863d3,0xacb000985963d0adb59cbce881a5949,0xa0a110910bdb33d1e0a8e193d1ad6d59,0xba0e598a1a595bd1db069eb59888a3d0,0x975d0e5969570c8a3ba3d598a5983d59,0x598a8095925dbae4d59ba5982e8a85d5,0x3e1d381e38831db00330985b45dbad6d,0x1d1ac93a3a338383c3d8334b55d83838,0xb1e42b0be6da993d1a3a309305dbb1a4,0x88c97b4593d0bc9b4daa2a2a792a7b47,0x2d670c2e79e3d79fb72dd979d4d2d3d2,0x1955e9670c5b797942e6d670ca95b794,0x4770cd3d3484e9344409abf97b9b6709,0xce3d34e9434e939e979747f6d4e9e91e,0xdb3e085b3354c3d6b1e34434f6d34770,0xc4440e4b34407dc94194697a000e194,0xd9970cd95a25d95a22870ca94c98587,0x3e01a5969100693694a2e041ec9fb660,0xe181adb001bbb5992d00694a59691691,0x7b59598f3d5a15a0992d5a49d0d5a5a3,0xd5974d590959ea59cb8aeacb8a5959f9,0x3a1a091a60d1ac93ac94b33a3db30bf3,0xb9661e0b9b91e62e0661e06600895d1a,0xc70ca2dc70c797b0e4b32e47a2da0db9,0xcdb106b99399ca00020c70c798c9419,0xad91949b9d95a216a126299b660b99e7,0x1198b772e67716969665e9bd9f70cd95,0xb2d06b99cadb1db10099000776969661,0xd9ab6296a296a9b67a4b296b9999080c,0x66212211e26ad9180cb2dbb1949b992d,0x5a5a6a1221222a0d592591239abf9b92,0xc5a5a12112111d9280c3b5a256ad93b,0x2a3a32a3993a5d380c5a5a209b2d5a38,0x6fb619950ca5d999940999c999c9c93a,0x95ad95a6ad96a49b926a16a6a629cb9b,0x6ad979a94c94614b299bd9480c5a6a21,0xa5dd942d9fa95d5b79796b1ed9296a29,0x6b788b5d7b111e0f959d1e1be0580cd9,0x9393a4c97942a2ac5d6b7a97e9c2d69d,0x51e894e62e01e5680c6b0e85d2d680cc,0x966005589892e62e0665e5a0da0d8960,0x9d5827d820581e26b00055517da0d898,0x92ad5d2aa9d2a99d2a7927d6b2a37d58,0x2e588c92a2a531dc9c931d792ac9c,0x9891616b2e0500069a0d820589826262,0x57d100f989161e0547df989100f9e5df,0x94b549a0db9618b98966101252a0da0d,0x5e5f9a0d0bb9f5d0e0bb96b96b9f90f,0xdcb1e1ce006da0d8982200558981e24e,0x2256b9b92e13e25e68867dcb110050f5,0x4b50bb9b957deab9b9ce89836db9b911,0xb2af989496fed0bb5887db9b967dea89,0xb2a0b0b16da0da0daaa0d79a0dc9c2d6,0xb7931d2a792ac92a0fdaab9d797bdc96,0x7d7926dc906d2a531d31d79d2d47dc95,0x9898966005589891e62e0665e56bdaa7,0xaae9db3e9484de94448205200055c9de,0x444820581e26b0005585b34e95334c9d,0x2a50bc9c91e417daadb7bc97b4484d7b,0x9d1003997d39d9d4e10090095e088c94,0x99980c10599ca8cb4e11e0091e03939e,0xd9b91251eb92e12292264b6614d4b699,0x266229bd3988bd111e039a7d2e1ce0d9,0xe05e577b9b9661122776667711166772,0x100508cb2e1ce0448982200558982e24,0x256b9b92e13e2614d4e6abd99980ccb1,0x39399bd3985b793e46e7bbdd9b9b9112,0x54daa945b794793939bbd79abdc94457,0xb80c7a0049297a7a593e0a80c4795b0b,0xf9d7a0049e7d490e7a595e040d008b7d,0x7a2244c80c27a241ad59247a7a221988,0x24d6b23b7a7a1e244e80c27a25251d7a,0xb000f7d5e2de95519501946b27a21922,0x7a05f80c1e7af80c4e0856d820581e26,0x97a7a1e22908d2954d2221928f2df80c,0xbb7d27d35451d4818d4866d090c7a254,0x29198cbd194190c2b0b56d5444190c42,0x92b0b34d544692bc7d4479ddb5196929,0xca94c94b376dc9dbd4b3a9b7d3290346,0x3f938d1e13e0290c6b0ec96290cc9290,0xfbd35d6949ebd59493e02adf97b100db,0x911cd0e5969ebd59593e10cd0e490049,0x5fe7dfbd2fdd9d38d7d1c031fd595915,0xbdf9cb8a16b055f0159fbab039f912d4,0xcb8a8aba598948d494fdea3fdf959498,0x8deaea010dbbbaf9d4959bbba2be9d0e,0x6fd4b38a946ddb3c2d32cd0305fd10d4,0x90cdbb1ac9c9d2d2ad0ec93a3c97fdc9,0x11ad28b9221225e65fd6b0e1b01fdc9c,0x4a929447978fda0db9b9112266b9b92e,0x490c79a947968fd490c79a9a91e47977,0x48989661e0e2de9550894a6190fb5e95,0x61e0661e505589896600e2d55e989605,0x7956d7e9399fd557898966005584ddb6,0xac9db39397b42a2a32a2aafd2a6b72a7,0x2a7b4465f7b44488c97b450bc9c98792,0x3088c97b450bc9c906daa2a2ac90e7b4,0x3c9cfdc96e1c4b399a9f2d99316dbfd0,0xc6bc9c940590c590ca99926d590c2e4b,0xb154d8b9114d4b661b91194b9b629590,0x797966dd97936d3cd275f663cdb9126f,0x7d690c79795b0e7947947979efd79dfd,0x8d2954e989d690c5b797946a9690ca97,0x3335f1e45abf97b290be9091955e9791,0x69d2957fede95484d75f3454e94e94e9,0xc6bfd49fd629292cd294444b2947744b,0x85f4e9e94e94e92e42a99d4cd7b44790,0xa2a2a4b384ddfd34e94334e93974e937,0x2a88c92a52a0bc9c98794c94cd2aa9da,0xdbdcb347b42a07d43e9aae979e9345cd,0xdaaefd796e1c365f45e984d796fd84d3,0xbc9c92a347b495faa4794c985f7b484,0xcd72ab9de976d2a7bde92ae988c92a54,0xcfd4afd29790cfb76d443ad46bc5d444,0xcb69db859ffd5959490859f92e0790c8,0x96910f59594900f59db359014a095909,0x369db0fb31a692b4958d69693492bcb6,0x69094959cb69320f3fb30af934901309,0xdb85969331bbb594968d69eb5959692b,0xacb0101a598cb0080aeb592e069db00,0x1105ad22d4ad10068d30b00f0006b03b,0xb69696cd493b1cb0db0a493b1e13b101,0xaddb04959cb691b3969f9db080a0a692,0xf598a598a49490e59f97b5981a59494,0x83c0dffdbb1a833978d594922d598592,0xf959000900078d1a85ad1a01a10f1a3a,0x6b9939901db109930931a595910039ab,0x30fa90c990968d097cd693990c300d99,0xd10010009999a90c80d996b99ca7a09,0xd0909191926b99b90c9900d050e990,0x993730cca0090095ad993a5f4794ad69,0xd00d111011099399b5f730c10000d3e0,0xdb19909998cdd90c00d00d6080d00d80,0x99e90c00d9919000d99e90c99300dca0,0x90c998cd99409920da999f90c3b5f399,0x98cd7946d9796cdd9792a79792ad979f,0x1a0cd95a2515b49b9d95a2226290a0c7,0x2e00901a0e4900132b4930090093e0d9,0x8d003ab3e050992a0c9900d051399ca3,0xd988d2d929933a0c6ad05991e0393988,0xdb337b1f92e04e93145d9d94a0c6ad25,0xa5a0adb0a5a10a149f90f91af92b4900,0x50fc5ff9f9ea8b1a087ad5a0acb088d0,0x7ad50feaea0ba40f59bbba49eacbab89,0x5a15a0b8ad38303338383331b396931b,0x996e3acd6a0c5a5a206ad5a6a0c0e5a1,0x8add9d979d93e79d97a0cacd99370993,0x9200f9b9262620093e08a0cacd797972,0x870f3b10a1cb0090092e040d085960f5,0x1d29e5fdb7998d7360f38889adcb0049,0x40d8f5f82058929222001e5aad7591,0xa2195911957a59157a19120120691109,0x7d51d17a4b294bfb122951ddb1100199,0xbcd3e040d0006fc7d294b2b7a9a9f5fb,0x1691ab2e040d0859ccd5990f00f90e59,0x31691391000a1bbb59bad00eb595969,0xcd39139390bab0bcd7aa1d7a0a15917a,0x1bab8591cb07a00b393988a8d1a0108d,0xb5959bb596916910b39eb597a23d7a69,0xf8e180aeb5969169111bbb5980dd69e,0x3939a0f3303b0f391dd591e1dad1b39a,0x9f9595926f595970f590b30e7d52d359,0xd5914a09590980f69db80e598836f593,0x6912b492bcb69d0f595983dd59ab03dc,0xe0db000edb001b392b494dd1b39f9691,0xcb00fb1a595dd00eb595969dad8eb1a2,0x1b1b36f68d10dd1a8d1e009846f06b0,0xcad10a7a0a6949f0f0a698c8db1db8d0,0x88d0a90f33d7a0a1866f4901f0abb3b1,0x97b5959885b1b5dd0491bead92d1bad1,0xcd598a598a8b40f59f9de4dfb5959f95,0x397ddab8591b86fb1d598591dd5910df,0x9b0f8a9393adb398dccd46de1d31a039,0x69811f692b691b390b5bc8d1a039d0f3,0xad39eb590adf1d0bdb069f96921fcb69,0xab0093e01917150bb595be0fdb85939a,0x5031f2a6f39bb5931f00bb5959391391,0xb59b6f00eb5959691691ab0093e01911,0x1ad222191596157a26abadb6f241f1bb,0xf7a039bb592c6f24bb92626239159222,0xb7010db19907aaa0c990a8d7a3941c6,0x51f27662cad222d926d929999aa0c51f,0x5922224d22219159619157a2d9d9ba0c,0x90d6f7a01bbb592d6f27bb9262622691,0x9b9661128b9b92e62e1661e266622999,0xe6f4bb]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_1 : List (List Nat) := decSt W_tab 353 [0x13fbe4b746ce,0x4bb620b4ca9d95,0x36e90b8b404c,0x4bb61e640ce1fe,0x36e82771e3bc,0x36e8273ca725,0x130255fca1,0x121e3ca173,0x121e3ca011,0x121e07637a,0xec4b0e8cb,0x36e8273e99ca,0x36e8273cb307,0x4bb61e1d42ce99,0x4bb61e1d42ceb8,0x18fb6ad07fed,0x4bb61e1aa1c2a7,0x4bb11e4dbe7644,0x2272ae49801cdc,0x4bb61e1d40f2ec,0x4bb61e1d40f2e0,0x4bb61e1d40f2ff,0x18fb6acea434,0x4bb61e1d40f2c8,0x36e8273acae5,0x36e4871a3d42,0x18fb6acea41a,0x4bb61e1d42ce95,0x36e4871c1910,0x4bb61e1d42cea6,0x4bb11e4dbe7382,0x2272ae49801a1a,0x36e8273d849f,0x4bb61e1aa1c016,0x4bb61e1aa1bff9,0x36e4847b0a74,0x4bb61e1aa1c00a,0x36e8273ca6c3,0x121e076318,0x36e4847b0a5f,0x18fb682f7137,0x36e4bb8dc3ac,0x18fb6b870971,0x121f081415,0x1c3b7d3fc0cf,0x59ce00803dd7,0x493922a83ba90,0x12ab9d720e,0x12ab9b89e9,0x121b683355,0x19bea41a38eb,0xd1b7308e86,0x5013daf5832d4,0x2272d610ccb272,0x14236298bd2d,0x1960b214a742,0x1955d9908ebf,0x59cd7d68ec14,0x190a0acaf495,0xa4944425eb43,0x122886204b,0x1228a0a8c6,0x1909e0f27b0e,0x121b84b826,0x1909e0f27b08,0x1cf408d0a3,0x7bcf4ba8259513,0x2272ae499e8a2f,0x13fb9b6a94ea,0x2272aad3528e6a,0x13f8251e9925,0x18fb6ad1149c,0x13fb9c1975dd,0x13ee1991e0,0x2272ae49807be3,0x13fb9b4c869e,0x3d6229ee2deb8,0x2286d8fe97b5b4,0x1909fdaeef4a,0x191f91de26c5,0x2286c6ce37e8a7,0x28142003f362,0xa512bb98a2df5e,0xa50de373759df6,0x2272d610b02d6a,0x18fb87d5349d,0x14239ec98ad5,0x13a9eeae86,0x22746af9491597,0x18fcad4e87b6,0x15b84b15204e,0x3d62294661cdb,0x2272d610b02d5c,0x2272ae49801e41,0x1bc4cacd490ea8,0x2272d610b039c5,0x18fb87a9844d,0x18fb87a79d8a,0x18fb6ad08c40,0x2272d610b0398c,0x1423627c4447,0x2272d610ae516a,0x1423627a5c25,0x2272d60e0f1e87,0x14235fdb2942,0x2272ae4980477d,0x13fb9b4c5238,0x2272d610b07210,0x2272d610dbe9d6,0x1bc4cacd490965,0x1bc4cacda813f1,0x1bc4cb09983bf7,0x142396ebfa72,0x167b845ed984,0x190c43baabdf,0x49d8a063031e0,0x1960b21492c9,0x7bd459ed91027c,0x2286d8e1bebc5d,0x1909de35294e,0x18f7caae55ce,0x22869f070817b0,0x27ec58d4226b,0x1956187cfd28,0x22fe558e8bc02d,0x22fe55b85306e6,0x1960ceeba3fe,0x1b7efbe15c29,0x1960b214929c,0x1960b214913a,0x1960b212aa77,0x1960a4f6b9d7,0x1909e0d5f6a1,0x9fa2e02a2774,0xa51315ea89e028,0x77c18f0f9a99,0x77b699b470b4,0x77b699b2888f,0xa512c9f1cf5bd7,0x77b68c9697ef,0x77c1651ab06c,0x1909e0d5f600,0x190d51c70926,0x69f0116974e67,0x1955da196058,0x2286d8e2498a91,0x1909e160c427,0x18f88a14ab82,0x22869fc66e6d64,0x27ed183a781f,0x22ef612a2d3a43,0xa4947b34c949,0x22f07ea84203a7,0x1a2788dfa94a,0x4a78264f40fa2,0x1955d9907a19,0x1955d99078b7,0x1955d98e91f4,0x1955cc72a154,0x1909e0d5f66a,0x22ef6100385016,0x90ae52045ad1,0x190be01986f9,0x1a52eaf00b56,0x13171c274e,0x59cd7d9492bc,0xe2f071f85a858e,0x1909e1039936,0x22869f45f63719,0x18f8099c7531,0x27ec97c241ce,0x59cd7d6a3865,0x7bd45a1785ec78,0x59d872c40153,0x190aec450afc,0x59cd7d68d76e,0x59cd7d68d60c,0x59cd7d66ef49,0x59cd704afea9,0x59d848cf1726,0x1909e0d5f619,0x24425dc030ae07,0x1a4bafed5054,0x23bbc4c0dc7c4c,0x19ea134873b9,0xe2f0722221cc47,0xa49f39810082,0xa49460fce7ff,0x2286d8e1bebc30,0x190a0acadfef,0x190a0acade8d,0x2286d8e1bebc2d,0x190a0ac8f7ca,0x1909e0d5f60f,0x2286d8e1bebc32,0x1931a564fa4a,0x2826338ac6e7,0xa4944425d69d,0xa4944425d53b,0xa4944423ee78,0xa4943707fdd8,0xa49f0f8c1655,0x1909e0d5f66b,0x122886576a,0x1909e0d5f642,0x1909e0d5f5f2,0x1909de34eb41,0x18f7caae17c1,0x27ec58d3e45e,0x1228865773,0x1909e0d602bf,0x1909e0d602ab,0x1909e0d6025b,0x12288616a3,0x1909e0d60223,0x1228842fe0,0x1909e0d60228,0x121b683f40,0x1909e0d60222,0x1cf3ec57bd,0x1228860a5b,0x1228860a5c,0x12288247be,0x1909e0d41a00,0x1cf3ea6f9b,0x1228863d37,0x1909e0d5f604,0x1909e0d5f5ce,0x18f7caae139e,0x22869f0707d580,0x27ec58d3e03b,0x1909de34e757,0x1228c8969b,0x1909de34e768,0x1909de34e732,0x1909de34e723,0x1218c7243b,0x1909de34e71d,0x1cf14b3cb8,0x1909e0d67f98]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_1 : LevelNA s17_T 7 s17_d_7_1 := levelStepA_fast (nl := 747) (nx := s17_x_6) (decHints s17_P 3910 [0x9e6f6b798a95b79cb31e4f6f79777977,0x2224d22219159127a26b7979a9419393,0xa1917f69191bbb59207f27bb92691592,0x9961f9907f99997a127f61f99db10dd7,0xb96a116f222296a1e2999961f37f996b,0x6662e1661e2666226ad9da0c37f2196a,0xad696b225e19742c4bb9b9661128b9b9,0xd8e144696b22842c4b1919696b3e244d,0x961f61f11842c991919961f3e10e9900,0x2cd9b9b91122fb6b9b92e13e27e647f9,0x7742c3939b0f3985b793e477f6f3e7a4,0xd993003991e03939a42c7947fa9448b,0x6a2229999fa0c71f0599b0d99842c990,0xb0c71f256afb3b5a5dd6a226a6a2c42c,0x66b99191940d0917f9946f191196ad90,0xcbedd42c006b9956fbed2e0509f97b9b,0x37e42c394b2d1b8d7a1d42c94d6a8e42,0x9999e0f0b69198052c090919a9993c8d,0xa6b140d040d0927f040d40d140d10db1,0x452c99352cbed252c00052c5e009bedc,0xc2b0c7a1867f80d57f8b6b151f7a180d,0xc30881f2b0c71f202b0c70d6ad5a1252,0x920d9947f99a9f2d3352c4b0c3099a52,0xca87f80ddb13990999994b0c81f0b709,0xb0c952c991900e9944d5b0c990995b0c,0x27626f0f51d2228d951d56d954d6b995,0xd7da451d7292d908d21997f6b0c2452c,0xd927a6a292d964d97f4b9b669bd97966,0x29d52c6a6ad97b0c7a219496a8296a3b,0xc57f2251d01f2651d22251d2296a296a,0xbb66fd9262d51d6a251d6a26ae52c6b0,0x6a24926a26e296ad9ced67fbb194986a,0xed496b1bc42c24bab49cedd98b76f498,0x8d72d79f52cd96bd9279d92d9f52cd9c,0x6a6a666a3bd98b0c81fd972d9fad9a9d,0xb192fadd979f4de52c6a27949b9062c1,0x6f7797dd51d551d551d43d99b0c952cb,0x728d1911d091911d73b251da52c4779f,0x69062c0052c1952b697b9b6796f6911f,0x8b771e2b7721f696929292e4b290e8b7,0xf93b92620091e077696929298b152c19,0x91fb96180eb9661091202162cf9b9200,0xf9a7fb9b912d590eb96b9cb5b39f9049,0x3e25e688b7f59220009859940c1e2ce0,0x1eb94a1eb98e7fb9b91122096b9b92e1,0xb7f59bb0eb98acbb95b59dedb95b59cb,0x333960f3f97b363095908f7fb9b98a8a,0x93a3330d35b333790be7f30ba7f391f3,0x3a3d7f7909303d7960d3a33a3162c0e7,0x12bbb9b91fb11222666a62c30d862c79,0x91e030d5b793a7909da3a79cb6d9d9b9,0x493b114903b1118f0e490049308f3b14,0x110a0e3b11494900a128f493b110a493,0x9072c33b1330970f08ff62c0349a1f3b,0xf3493b14949012d338f3b1f3172c3494,0x901b172c1ecb8e049572c494912d48,0x9149b1f110a0adb0a9e1888672c0acb0,0x2c33b188f8a49d72c08868f3b110a0a0,0x8aa8f4998f7b8a672c4938f0e6b88ae7,0x96b88a8a9adba6b80e8ab8f0e7b8a88f,0x3e8f313093086b68f7b8a8a772c0b094,0x3cb333c95bd1f31b572c3a1f33398d33,0x8fc909328fa918f0bc0dc93a3a33582c,0x479c7f682c0a1fda91f2b1b78fa93a35,0x8fcb0cc98c9d7fcb0c79797b4f8f4c1f,0x982c79d1fd979e7f09f6cb0c8c95b305,0x9530d5b795b3678f30da9862c30d5e79,0x9682ce9e93309abf97b9b6709d5f195e,0x39779734a82ce92a5b3e9e9db0c09f30,0x8981e24e05e5db0c982c3e9f8fe933e9,0xb779f5f7e919f295e95819f898220055,0x2a2a5c988c929faadb393a4c9439f2a6,0x493b1139393b111a394a3b11db0188c9,0x9b9498e1f9a9a0091a9a59e0d9a9a3e0,0x4de1f094910d10d7b8a59eacb8a492b4,0xa93a31ac9c93a3db3db33313f1f4949a,0xb73337429a20f1fa9a93a8dd09c1d60d,0xb372939dd1c0c9a29a6429a020339b62,0xe98e159abf9592e12c0ccb339dd63335,0x959a54b29492ce9392c7b1e1292c59f9,0x9292c599a8950d029a9a205193c0c591,0x93a73374e9a9292b29e949f4c0c0eab2,0x990db115c0ce9cb349f29492c5c0ce93,0x554b294b29692c99996c0c1990b99ca1,0x200250d2b50d02f42ac97b4c9cb2919,0x220012f7c0c9a9a090999a7c0c9a9a1e,0x9add8c0c50d9a60d98b50d9a9a2250d0,0xab2909a9a0b5a5a450d596b05a200d51,0xc9bdd422f42b9dd50d450d59f9c0c50d,0x3313ac0c8812f3a0ac0c90d8dd8c97b4,0x3a09a50ca999c9c93a793a35b3993993,0x5b5b3c96bd93d9cb3fb16a50ca9a912f,0x2bfb129bc0ca9a9add3a6daa9a9d95b3,0x959f3a292ea9db35b79a942ada6b7a97,0x2ac969f5b7da2b9b660191609cc0ca9a,0x339ff92c3c9a9736b7a979f74a9a93a3,0xa2ce92a76ddc0cda3322f2b73a733a3,0x59590090093e0ec0c8da3bdd29e9db34,0x959391ab0090092e089f59594900db31,0x9ff92b4900f9f900039bb592a2c00bb5,0xd110a0a3b1491e5903859bcdab03919,0xb598a9f5a0acb090fdb0a5a0a2a2c0ad,0x590ba2e59ea59ea598a8a597b5969f9e,0x41d341d4b339ccddb3385900ba9fea59,0x598b9f0e1b0c999f1affdc941d89fc98,0xb49c9f597a2cf90107b149f90ebd4959,0x6908f590fbd1af97b1691f935d32ff92,0x3309369db031a1a88d9f1a392b49491a,0xb590db0069db0338da2c31af903493b1,0x896b06b0cb01aeb5952f00fb1a1a8d,0x11e4980af74d62f004dd3d9f58d1c9f0,0x89f9f9082f4949852f0490b42fdb0a0a,0xaf2b4974d590f9f9f2b0e4959f902b49,0x2b49f969cb1b39db069cb5b89890e691,0xf18f99f1a0cd83cb1a1a2b490afdb01a,0xb493093883db33f91a8872f1a01aa932,0x959e0d2af1acb3e034af33af32af392,0x92f0949d0d3af1192d0a1e11a1a892f0,0xf9db2c39e8df9ca4affbf93939886af1,0x982b6af8a5af094910d0e8a59cb8aca,0xdb0391ba2f31a5bdb3db33db335b0e39,0xb391bb2f31a093db3335b39f94a31339,0x1a59691169693859101692b690915911,0x139393b111a39493b2e1091091db0391,0xe0d0cb0080a1e3b137aff97b11597b11,0xb4949b94988af0a0a9a159eb1a0a9a0a,0x910d8af14910d0e7b8a7b8a59bbba492,0xea960d3acb31ac9cb339db3331aaf494,0xc3f97b149f95959f9aaf0ea99af17af0,0x2c1cd3f97b1f9caf2b49baf5917b14c2,0xc31b4c2c37b1313493b13309359db07a,0xe5939392b49daf592bcbdb80b3388c2,0x10a0bf59598eaf1597c2c59590acb0eb,0x4d1eaf1daf3baf1158d0c9f1b9b91b91,0xf1498c2c49db0a3b13b113b1498ec2ca,0xf90e591d2c1f97b1b9f9591bf493b1fa,0xf9b9b9f9db02bf2b49a4d591f99c2c49,0x49ec2c591f92b4949f95959397b12b49,0x32f1fd05d3395d2cdb3caff93983bf2b,0x359169116980b80b0bf17afa928f1ac9,0x11a596911db03eb59101691692b69091,0x3e16d2cf97b1159db3f932e1db0f9591,0x15bf38d2c7b1e1ddd59f936e10b3f959,0xa0a9a0cb08fb3f93939ad2c111a1110a,0xdd2c1b986bf0a0a9a11a0addd590a0a9,0xb9b59bbbafd2c10ded2cf9b90bdf910d,0x37bf10d10d0bd6bf1ad2c4910d9b10d8,0x3917bfcb33c2f11b6d2c3e3bb8333db3,0x59491a53d339393b111a39493b111ab0,0xecdcbdb015d49493e2c4988bf7b10e49,0x6e2c0e4984e2c3913493b14a098b0949,0x88d2f1591b8bf1aeb1a01a0cb0fb1a0a,0x1b9bf1168d0a8d098ae2c1b911eb1a1a,0xb1e1db0acad1311318f2fd1d1d2f1daf,0xafcd25d492b49b94949dbf3b1e2f10e3,0x903f49d1dbbf1ad2c497b8a7b8a4959e,0x1396e2c393adb3a1fcb1a1a10e3911a4,0xa139f9db3398ebf392bdb03980bf2f1a,0xd3eb88333394949cbf1a1fb3949fbcb1,0xfdb03881a691692b6909f62c3592fdc6,0xc49326fdb04945f4bd493331aeb598fb,0x2c0e4984f2c133b1493498b098b09072,0xdb3f9f98f2c491cf592b4949f9f9596f,0x3d81a0692cf39db39f2c383fb39db339,0xf2c0a2afe0d0172c81a0693cf81adb06,0xd9ffbf03db309388888813f31a598bf4,0x13403c32d0c35b13f331cf9bf0cf136f,0xad42f3f2c0a73d3b149503c493b1b1f3,0x14a2bdb0881b4b4cf39f2c493afd0d1e,0x3c35cf338f2c3e2c332dde9f3f93db33,0x3d39f939acf392d0c1af9f939db31b60,0x2d0c6cf3494910d4afca8a38f5959ea8,0x3c36f2c1e31a833f939f93335980b7cf,0xcfcb1a5959db5948f0eb59bcf38cf300,0xf4dd081df03c12d3912d8d03c81a598c,0x49d10e498ecfe8d3bccfdb31cfdaf1ba,0xbfb392b49fcf492bc03c399f2c49db0a,0xe39f90df49e8d59392b4949f959591e2,0xdb03980becf1a398a9caf572ccb1a1a1,0x93939f92b49593939f9393b191d91d39,0xadb59cb0004a0018e0090392b49213c5,0x9090691df1a513c590a0a09008592cf0,0xa59069db0db003969713ccb69694a4a6,0xf969cb692df069090fb1a59813c00fb1,0xc0e0a10e0a1493593df00eb81a0db000,0x9823f5a05dd0a52f0a5a1e0a3df49813,0xd6dea59ea594959513cea59597b1e59f,0xf3b831a83390b23fb0d0ba59ea59ea59,0x1b03b1a3b1a3b1a93d3b1a3b1a3b1a1d,0xcb000e0d00cb005df00e13c00cb0833f,0xdb043f1a6df590acb1e8593cf0adb59,0xdb01a59cb00db2e0cb001aeb59697df,0xfb1a592e0e13c001a698323c6969e0d,0x5df085969723c699df0db01a598df0,0xaf9a5e06b000cb1e01a59adf00eb81a0,0x98fddb0db0dedd9a09000db13fd2f9ae,0x2f0afaf0a9a4e0ad23c59c23c0ecb006,0xa5a0a63f0acdf0a0a5a0a0a8bdf9a1e,0xdd5a1cb00adb4cf92f5a0aadf0a8df0a,0x672c0e81a59633c59897b590698887be,0x89b0db0d59593bddfb0df9596cf598af,0x72ceaea59ea596dfea59933c59833c59,0x3bbdfb0db0dca59859cb6bf5afeae1f7,0xf1ac9c1f0e1a81ad33c0ac33c006985b,0x33c1ae33c0e1a4b8bfddcb1a003c1ac2,0xaf8dd58fc93b1a3b1a43f3b1a043c1af,0x9e04a1e02b0b4b2b0edc960d1a01a9b9,0x1008143cf8df8d0a11e0ab103c0a10a1,0xd11cb011ab203c3e1cb0cb01001114a1,0xb8d5a62f5a11b91110a7e18343c09d09,0x300938543c70d70dedd5a11091bb303c,0x39ecf3f2f3c8d333db30b143c3743c31,0x3a3243c3a3843c3cb34b3320d543cfdd,0xd3093fc2ca972fc95adc9393a3a3443c,0xa0adb0a1e10120d20d643ca90edc960,0x8943c3b110910a0a49403c6e14a10911,0x3b1113b1db31494a4a8b09c43c694908,0x13f43c1309e43c6930d43c3b11c23c0e,0x9b94949f933b11d23c333111f0f11f93,0x910d4910d9b10d49943c10d4949590e4,0xa43c3b1139053c70dbdf14910d4968f4,0x43ca9cb31ac9153ccb339dbfa9d1fdb3,0x3ca953f11bfa9a978fa9a96cd0ea90bb,0x493b13b10a1e1353c0e49253c13b105,0xb0a10a11653c11553c110a1453c3b1cb,0x753c3b110a0a1149503c111d0d10a0ad,0x11553c11c53c49d0d13b18a53c494988,0x63c13b18e53c4949d53c3b1cdf10e3b1,0x163c3b163f1494901f111653c110e490,0x9a9fa3d0e49363c49b9b949263c3b149,0x970d70d563c0e4983f70dddf2b497cf4,0x45d10d10d49753c10d4910d49663c49b,0xd70dedf23fca3b1496af10d86f7addb,0xda97b853c498a63c1963c0a1498763c7,0x93b763cfbfdf399b8cfa2fa9d8d8ad55,0x6da9a92b953c0ea9453c88a3fa9893fa,0xb83f643ca973f33f60da91facbb9fcbe,0xb1a59d72c6930696911694a092b4e692,0x1a59263c570c0f]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_2 : List (List Nat) := decSt W_tab 353 [0x190ab7d54868,0x1909e0d5f653,0x1cca797658e32c2,0x14e128f279076,0x22869f0707dc65,0x27ec58d3e720,0x18f7caae1b69,0x18f7cb6c2ebc,0x18f7caae1b6b,0x1a2040bf158c,0x18f7caae1b17,0x14e128209b7ba,0x18f7caae1a7d,0xaddc47018,0x1909e0d63aa6,0x1909e101b26c,0x190a1547a06a,0x1909e0d5f5f4,0x1ab825164572,0x27ec58d3df1b,0x27ec5932e9a7,0x27ec952311ad,0x27ec58d3df42,0x2834a9903ceb,0x27ec58d3df15,0x279387581ccf3,0x18fe0a00a0b6,0x18fcb28ce7f8,0x227472344bd095,0x15bf8617db50,0x1dbe4296b4f4,0x1c633213a494,0x59cdf0c51d11,0x129be25148,0x129be06923,0x19a8f3120833,0x121b68331f,0x19a8f31207e5,0xbc06285d80,0x77b68fa22904,0x18fb689dbcf7,0x13fb9bba7094,0x2272ab417073d4,0x13f8933c7e8f,0x77b6e5bce468,0x77b874417800,0x14031312e8,0x13fd9fce0c97,0x77b68f37bb37,0xa512bb7bc9f237,0x77b68f35d474,0x77b68f37aee4,0x77b68f33ec52,0x77b2ef135eaf,0x18fb6acea443,0xa50dbbac458acf,0x2272ae49801a43,0xa512bb7928d76b,0xa512bb7928d746,0xa512bb7928d881,0x77b2ec742bcc,0x18fb682f7160,0x18fd6a140f9c,0x18fcdc7fea08,0x15f95e2db360,0x59cdc99d0679,0xb87df5da514b,0x1c66a8413026,0x1a5336f87f13,0x59cdc9714b22,0x12748e7f59,0x12748e7df7,0x12748c9734,0x121b683323,0x1972b87d8d56,0x85cb93e2f1,0x59cd7317d0df,0x59cd72ea2f4f,0x18fb6afe2e39,0x13fbda3a92b3,0x13fbda38aa91,0x13fb9b4ce301,0x227301701f8093,0x144ec1eb8b4e,0x59d0ebb8d294,0x7bd44b778b98b3,0x59cd72ec21f1,0x59cd72ea3b2e,0x7bd44b778b8c60,0x7bd44b778b8c89,0x18fb6ad07ff7,0x7bcf4ba807340b,0x2272ae49801d1e,0x7bd44b7789b0b2,0x7bd44b7789b0a7,0x7bd44b7789b0d0,0x18fb6acea43e,0x59cd72e8530c,0x59c9d2c7c569,0x18fb6acea45c,0x59c9d0289286,0x18fb6bb8790b,0x18fb6cbb0f93,0x13fc2b815a49,0x18fe0f40e914,0x1641ac490174,0x18fb6b689d61,0x18fb6aceee75,0x18fb682fbe52,0x18fb65a16084,0x13fb98be1421,0x13f7fb3cb3de,0x18fe11e0193e,0x121ff5c05b,0x149b23fa6b,0x18fb6841eee3,0x18fb6b3914c6,0x18fb6cbb0f9c,0x13fc2b8166b2,0x18fb6c950888,0x18fb6ae09522,0x18fe0f40e91d,0x1641ac490ddd,0x18fb6b689d6a,0x18fd4a9dcf72,0x18fb6ae00b3e,0x18fb6840db1b,0x18fb6ad08c37,0x18fb684090a5,0x2272ae49913987,0x13fb9b5d4442,0x18fb6adfc0ea,0x18fb6adfc0de,0x18fb6adfc0c6,0x121e16a403,0x18fb6adfc0c5,0xe7df61660,0x18fb6ad08c33,0x2272ae499136c5,0x13fb9b5d4180,0x18fb68408e14,0x18fb68408df7,0x18fb68408de2,0xe7b56e37d,0x18fb6afc3c71,0x18fb9f422a6f,0x13fbd79b6292,0x1443ec088dd0,0x2272ae49804a3f,0x13fb9b4c54fa,0x2272ae49804ba0,0x13fb9b4c565b,0x2272ae49dd3cc0,0x18fb6ad0c35f,0x121e094b40,0x227434beb49b1d,0x18fb682f9232,0x13fb9b4c45cf,0x2272aaa96ec262,0x13f7fb3acd1d,0x18fb6afc3b0f,0x13fbd7997a70,0x18fd28885c63,0x4d46004e8b3ae,0x18fb659fa744,0x2272ae46f05026,0x13fb98bc5ae1,0x18fb6be8008b,0x6b2f1c9a2480e,0x2272ae46f05187,0x13fb98bc5c42,0x2272aec7592307,0x18fb6b2bcf06,0x18fb6b2bc3e8,0x121e098d47,0x227434beb2bf64,0x18fc85fab465,0x18fb659f9819,0x13fb98bc4bb6,0x18fb6acea411,0x2272ae46f01fe3,0x13fb98bc2a9e,0x18fb659f773a,0x18fb659f7715,0x18fb659f7700,0xe78b5cc9b,0x18fb6b2daaa9,0x18fb9f42290d,0x13fb98bc2984,0x13fb98bc297e,0x13fc1bc45dca,0x13fb98bc29a5,0x1443ec06a5ae,0x2272ae49806895,0x13fb9b4c7350,0x18fb6c39c44f,0x2272aea7e4bd1b,0x13fbf9b0c7d6,0x121e094b58,0x18fb6b6a8422,0x13fb9b4c404b,0x2272ae49df2369,0x2272ae85cf4b6f,0x2272f6979b6810,0x1b8df1a70a9faa,0x1b8e444d31cff0,0x13f7fb36fea2,0x1443e96772cb,0x18fcc2462099,0x3a448ba90e14e,0x2272aaa96b4379,0x13f7fb374e34,0x18fb6abd7c2c,0x13f9a148dbd6,0x18fb68e223b2,0x121e07e491,0x132c13c03a,0x6bcea28643f0d,0x2272aaa96b3871,0x13f7fb37432c,0x18fbc694144d,0x18fd5a570813,0x22732cd22fe29f,0x147a23fbed5a,0x18fb68ba35dd,0x121e07c79c,0x18fc3c8f8a06,0x3369ca8265a0c,0x2272aaa96b1074,0x13f7fb371b2f,0x336990564bdb9,0x2272aaaa7158ea,0x18fb688e7a86,0x2272fdd29e2312,0x18fba47ea28c,0x13f7fb36fe9a,0x13f7fc3d63a5,0x13f7fb36fe7b,0x13f87e42fd87,0x13f7fb36ff3c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_2 : LevelNA s17_T 7 s17_d_7_2 := levelStepA_fast (nl := 747) (nx := s17_x_6) (decHints s17_P 4027 [0xbdb31492b494a098b090ecbdb04905bd,0x3939f9373c69f90273c3b14988f633cf,0xcf9f9db32b493590ef93f959392b3b1,0xb30e391391d2c4a5b39e72cdb0cb1a2d,0xbcfdb339f9473c30e39acf363cacf1ad,0xdd65d273ca9393920d1ac98573c3398b,0x974d74df983f20d733cf9dbaaf98fcbc,0xd5902b49495989f959f98773cf92b49f,0x59598a8a3e59a73ceb5959f9973c49f8,0xc563c570c595969a8f59c73c59b73c9b,0xf98f73cf9f9a4da4df9e73c59f9f9d73,0x49a73c183c4909d5912b49595949f9b9,0x7b8a494959383c49ea75d283c49f988f,0x9f9f9583c494988f833c4949483c7b8a,0x59783cf981df95949f9e8de8df9683c5,0x783cf9283c39acf883c4981d59f92b49,0x33c394910d49ca8adb2cb8f59ea5985d,0xda83c8a59ea9cff9473c983c663cacf9,0xb2c01dc8f6dd9cdb3d8883c3920d4910,0x83c01d888b83c763c20da33c39db7bfe,0xd7b82d01d2b183c3920d20d2b973c88f,0xdb33c4df60d20dca20dbbd8f01d78d5f,0x69eb5969169092b2e69863c053c20d20,0x3f94a31db33db0303359963c30eb8830,0x37dddb0302cd33a83ca63c093c33c309,0xbdb033b1493d33c3132bfbdb33093093,0x743c1a1e394bf39e8fcb1a39393b14a2,0x30b3f939f97b13db0f90f959397bb63c,0x1a1a398393c3939293c7bc9db3f92b49,0xa1e3831a39d83c93f3b1a07b0ec9c3d3,0x3693c339e83c1ed331a6933593c3cb33,0x39f83ca3f33e33c3360d3cb33793c34b,0x3093ca9bb1a18bb1aa939893c8a9cb1a,0xc33b93c33a2e3a93c3c97fd3993ca9db,0x3c1ac93c3960dcb1a39193c3153c3f33,0x3c843c1a39395d2c582c1ad93c391b69,0xc3043cf93cb33e93c33b83d93c393b07,0xc6a16aab25b49b9121ab16fb133b173,0xd0c50d50d0ab29a59899a1e05190d98d,0x393a3a7342ac96b76b7e92b9b629b3f9,0xe91a7b1f90091e0ad0ca9a93ab3f09da,0x5939ab7b111091f907b11af92b490039,0xb111a39493b111091ab0390a3cf97b11,0x1a3c9a0009859c3f1a9a599ace039393,0x492ed2e131f5a495a7e13a3c1a2a3c59,0x92b3b13909590884a3c3b111a3c5a091,0x9f97a3c7b8a59f9dd0c2b49bb8af9593,0xb8a59ea59ea598add0c2b49f94a8af95,0x2b4a3c7b8a8a2a3c59092b4910d8a8a7,0x9e939e939e93939abf939e91e909e908,0xac93a3e939e939e939e9391b5a3c31a3,0xa33a3c1a5b390a3ca960d3a33a31a3b1,0x5a26a25ad9d9ed0c1fb0910b86a3ca93,0xc943edfd0c5a5a10d95a5a1a3cfd0c5a,0xedc9c970c93a3c0e0cc9c9b3f7944c94,0xa9d97979a9a9d9a919dd95a3c180e0c3,0x1113b212e0ca9a93ed71a96a3c2e0ca9,0x4bb9161113b213939ba3c11a0d4bb916,0x9b91e62e1661e2666223939ca3c11a0d,0xcdb3db1e3444777da3c4bb9b9661128b,0x9099b0d9900d0099009906b5b3346da3,0xdd95a92f26a25bd9222b99993e0cd3f0,0x3e95e0c4ed0b77bd9d94e0cd3f10d9f0,0xe0cd3f1096e0c70db2d5a4ed114ed111,0xc0b709993993993e93309309e980b3c6,0xe0ce3f0b7093330933ca31303c50c0b3,0x1d9ab114b6d93bd9299b663bd9797337,0x63bd98e0c0b3cd971d9faa2fd97979da,0xe0ce3fd971d9a9b2f15b49b919dd96a2,0xe0cdb199190399ca1011131110911d99,0xa29a609addd599a6b029a9a25192299a,0xfce0c3393a73343cb36b7e92b3cbe0c9,0x9e9394bb961211626ce0c3cb32b3c65b,0x8b92230d79e93796333e97979e9e939e,0x9110bf9b923b3c239e9b9262627b1f92,0x64b3cf9b9115939abf9b9162e1f92f9b,0xdd599a8e2394bb96180eb96661116222,0xd6b3c59225b3c9a6259f3f1e2a0d9ad,0xc00d610bd31e1c6f33b3c00d9e17b3ca,0x9b92e13e24e6269b3c38b3cee0c115b3,0xded0e5b59ded6eb98ab3cb9b9112266b,0xb98b3c10d6b3c5960eb9ba3c2bb95b59,0x939e93398b0bf9b9db6e91e928cb3cb9,0x939e939e939e9390bab3c3a0d39e939e,0xed795bf4b3c3cb3a0d79798fd79a0d3e,0x1db11db3c30d04f799b3c37b3c796395,0xe9b9126112eb3c4b69b669930f0c17b6,0x9900d5b3c1f0c0e00d0999a00d000dd9,0xdd2b3c7944479479414f1f0c00d00d12,0x6e32f0c797914f727b3c2f0c7979c2f9,0x2ae9e93f0ccb314f719b3c3f0c33a999,0x98b30d5b379763379e939396b7e9e934,0xd7979a95b0e7970e79291b2b7ab3c72,0x39493b111091ab03930d795b797604f3,0xc3c5f0c990d2f00c3c4f0c39393b111a,0xd999995f0c6ed1299b0d9900d0999901,0xd9d96f0c6ed62d9f0dd95ae2f222d922,0xeed117b609f97b29090b9919599ae2c4,0xf2f73c3c393c3ceed110c3cfb199be2c,0x9990199099099cbf394c3c09090b993,0x31135c3ceed11c3c14c3c4e109eedca1,0x80d7ed7f0c6ed6180d70d80d5a51f111,0x7ed0b719920d999935c3c8f0c199315b,0x9999f0c1999f0cca3999900999998f0c,0xd9798cb6794b64b999f0c80d99fb199a,0xbf291954d9af0c7edd976d9fad9a9dbf,0x9739fb14c3c4765b397b290971f2c39e,0x447b474482e90582897b9b60019fb550,0x95558793ac945db392a791df0bc92a7b,0x7b447b4744892b2905897b29fb600092,0x692c190919aa2a8c945db39dac92a3c9,0x904697c3c3019fb5697b9b602dfdb0,0xa26293bf0c8c3c0359930bf0c36b1030,0x9cf0c8c3c26a53df6a26a49b97c3c126,0x61d5a5a8c3c5a70d0e5a15a0b5a100dd,0x9c999c9994b30e993998ed61d2071f5a,0x91e79d97979d971d8ed4099c999c9c99,0x50e1902d8ed4233fd979d97979d979d,0xb4e05e1946950d208445b89426b20050,0x6e19446969ac3c50d00091969694469d,0x2446969bc3ccb00091969694469db4e0,0xf0c5a26a55a222d96abc3cdf0c6a6a1e,0x22001905554825019255df6b0199bd9d,0x2a90d2a7943f0bc94e482cc3c0582898,0x445b6b0547dfdb0019519198792ac945,0xd09951e09999ef0c991e046b29a019,0x93e489dc3c20589821921e055599ef0c,0x2f51919aa2a8c9452a90d0bc92ac9c,0x519194698ec3c019055b8950d209dfdb,0x46950d20d3c19255b8269723c50d050d,0x9bf0c1d3c09959900bf0c990d3c991e0,0xc1d3c26a5adf222cf0c6afc3c6a2229,0xc2d3c0849908598950d20995509bd9cf,0x2d3c5af0df0d5a21b0b5a250d3d3cb40,0xd3c0044d3c61d10d3f5aedd61d1e5ad9,0xc9797b46d3c99c9499c9fdd43d3c90d5,0xc300ed71dc9c912fc9c999c990d90dc9,0x9000d00d2e09900dff0c00d0071d4d3,0xc000b40cb0d8d3c00d1e07d3cff0c00d,0x944f00db0d09909a34fb40c24f0905d3,0xa54f61d126ed00d61d0b5a2b9a5a00d9,0x5a61d61d5a5a00ddd3c00d61d5a0b0b9,0x15a25a000d61d61d5a1d3c5a61d5a24f,0xf71d71d990e3c990990998ed3c61d61d,0xe99c99971ded3c349971d9914f0e9934,0xc999c971d71dc97d3cc99971d991e3c0,0x971d71d1b54f3a9941b09971d71dc999,0x44f64d92d23c50d225982d92e3c05521,0xe3c79794d97943e3c50d2243e3c001c2,0xd54f79202d7953fadd1e7990d8c97b44,0xc5a605a5a22d95a5e3c101c5a5a1e202,0x50d63f2e2001c50d7e3c5a1e26e3c101,0xc02dd99e3cd926a2d98e3c001cdd3c62,0x2ded3cd94d902dd93edfdf79d9798e3,0x2d796e3c797902dd9ae3cd979d979d9,0xd3cfa794792d973f02d02d79d979d979,0x2b598950d24c9c33c51941902d02d9b4,0xc50d050d451941944201c9e3c05d3c70,0x3c4e4301c250d0e3c2923b5989479d33,0x201cae3c3d3c6d3c74201c90dbdd79e3,0x3c1b1e3c74301c90df33cbddc922f5e4,0xa6b797b42a36b7143c37e93e95301c3e,0xc7e93db68793a7b409243caa3a2a2a3a,0x3c30d3a5b37930d393a7942a36b73343,0x3c5969be3ce94e91030d793a79790944,0xdb040d06e0be9d7dee3c3de3c4e903ce,0x969fe3c7a40d0191969694469694040d,0x1149b914edfe3c6aee3c26fb1be3c446,0xe9e909e909e99edc40c12d3c19d094ed,0x1d915f9ed33d3c709315f39da6b7e944,0x92f3ca9a9d90b3ca9543cd99edfa74f1,0xc21da9a9a5da9a9fafaa9d979a95b79a,0x3c70933ca3130307337321d4d3c31643,0x320d3cb33f3c34b373373d50c74f095d,0xdca0090090000900d50c2f3c36d3c73,0x9009000091e04f3c401c00d1059938,0x1119999501c5f3c0599ca3bddb1db199,0x6f3c601c5a25a095a1e15f3c5a601c5a,0xebc90e3a3550cc94f3c4b33993993330,0x9ca009090991e00900550c6f3cc93ac9,0x910911990990911199701c19906b9939,0x39939933319999801c17b699caee0c10,0xca97d3c3aa9ebc90e3a3650ca9994b3,0x3d7d89f3ce938f3c303d7d37f3c31065,0x1900999cadb119940d0990990009000,0xf3c7a03040d40d040d0fb99d7dbf3c99,0xdf3c99190993993d7d7a40d399d7d99c,0xd9901091117f3cff3c3d7dd7def3c7a,0xc5a11004c901c6b18d3cfb10980dca18,0x4cc40c24f174f09111c40c70d1b8af3,0x4fe9309315f3004c3ff3c99330930931,0x52c111a01c313204c993009115f104c3,0xb3997eda99936b11993a01c144f63314,0x54f79121da98cd2ea920d994b3a984fc,0x1c5a605a16b1e1404c5ab01c5a1121d,0x7f1116b1a01c70d8604c80d5a11504cb,0x904c5a1e3f180d804ca01cdd3c6180d5,0x1d21d81facda9104c21da9804c21d70d,0xd21d8c04ca9b04ca9a04c21ded3cd932,0xda921d21da96f3ca921da9504ca9a921,0x333093321d21d64f8edfaa93aa910e21,0xbfd309333c01c904c0996b99033ca31,0x3993d01c180d0e3cfb133ca33a52c303,0x9999e04c99399e01cb04c0b73e399399,0x93f01cc04c0b7099c94b3993f04cf01c,0xc0e99399c01cd04c30b73320d3cb2e39,0xc9cfd1e3cb33011ca90b7199a9cb3011,0x72b29e95d01c384f1e3c73320d3014c3,0x97b45dac9c92a2aaa3942a4b3da6b779,0x9b96e918b96b94a6091129ab2619588c,0xd5b0e7942a114c6b7797e9a43c9b67e,0x29296eeb30d793a5b79679db379b43c3,0x92929204c3191969691e2944e43c6969,0x3c096f97b29091f43c3b1fb119544696,0x97e93e944e9db6e9db6e93111c29312e,0x9b6e94b29211cda33e3c76333cd211c3,0x6bd9794da314c779214c7299b6263bd9,0xb797679a9e97930d795b1e798da79798,0xa9d9414cda798d9114cda314c79730d5,0xb60e29311cda84f4e3c729dafa153cda,0x14c411c5a125d95a49b91253c3b12629,0xd9511c404c2549b9ab1353c26263e295,0xc79514c7979714c796bd9796614c3bd9,0x926662611c504c792a796453c1e79611,0x79d979d9b91d92191b9b911d9213bd92,0x60e8b30d5b7979465b79fa79a9d9d90e,0xbd9711c16a20916a5b49b9266a249212,0x814c6a09ab49711c2e16a5b495a115e3,0xe1d52c0adb0a116e29914cd9711c3b11,0x6292988b14c3b115e3c0a09ab49a14c2,0xd9e14c3bd9d9811c1fb0949b916116a2,0x911ca9a9914cd95b79f14cd9d9a9c14c,0x91220e29911ca96e3c3a96a95b79d14c,0xeb911fb12226662024cb96129b6653cb,0x79224c853c024c64b6224cb9124c1260,0x7979679fa953c30d5b79795b0e79d979,0x3c2849b96a16a24926a263e8b30d795b,0x5b49a11c6a86e3bd9a11c604c6a219e5,0x7a324cbb4bab49a11cd97af53c497a6a,0x1063c3b16a260e29424cd9a11c49704c,0x9b61229624c111c524c17e3cfb1849b9,0x4cd9da79724c64b679d9d99b66d9b912,0x8e3c8cb6163c024cda211cda624ca942,0x7679fa79a95b79793bd97929211c804c,0xa16a796a724c629dafa79d97930d5b79,0x24cd9d9b11c904c2bb19963c27949b96,0x71a949b9d9a9a63c6a2924c2629a9d98,0x9d9c11cd9a24cd9d97919d19d16b9e3c,0x795b2e79d9c11ca04cd973bd9c63cd97,0x79b24c0e7930d5b7979db65b79fafa79,0x11cc04c79727993f0e79d9c24cd11c79,0xcd9d976a1edd9fad9a9d979da79d9d9d,0xcd9d9e24cd9d979d24c79d9d9b11cd04,0xe11ca9d971d9a9a9d9f24ce11]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7_3 : List (List Nat) := decSt W_tab 353 [0x144b246a2dcd,0x132eb4d877,0x18fb6ad0b6dd,0x2272ae4ab9cc1b,0x2272ae85cf4b91,0x18fb6afc3c90,0x121e094b37,0x2272ae85d02eee,0x18fb6ad0c1e5,0x121e094b3f,0x13fe2584a32a,0x16987069c58c,0x1867a74d1b8,0x1443ec08c654,0x13fb9b4df98b,0xe7de82e0a,0x17aed052e559,0x112cd21716,0x38f13396a48,0x1b8e444d31fed2,0x13fb9b4c5399,0x13fbd79b8d51,0xe7de70c78,0x1b8e444e6b820f,0x13fb9c85d6d6,0x13ff26750fcc,0x1443ec0881cf,0x1bf1a877baaa58,0x13fb9b4c5ea1,0x1443ec08c397,0xe7de71780]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7_3 : LevelNA s17_T 7 s17_d_7_3 := levelStepA_fast (nl := 747) (nx := s17_x_6) (decHints s17_P 538 [0xe3c719d19dfaa3fd98034c7979daa9d9,0x78982200551e722772e06e519d9ed6ba,0xc4e94e94e934e9234ce989e92e90e957,0x4e93534c4434c6b70edb61bd824c3334,0x24e06e5e91bd924c03634c0e9e989e92,0x89292e90e95e921bd48982200558981e,0x94f214c3834c4e94e94e9334e9734ce9,0xf489892929005589891e292e00e297e5,0x493c7bc939da8c98c941bdc94341e794,0xcda3da494f794794777439b24cc9c945,0x944495f4445e76b7979e04c453939293,0xc24c79f04cc944573939493c393969f7,0x21ce9314c3443384de94794e94443939,0xeb30da9a94430d8cb374794484d79471,0x9739393a39393a33e45e730d79a9479,0xe393a3a33a31e41e73939e24ca93a344,0x9739393a39393a33e45e78a9a93a45b1,0x60d39393a33e45e73939934ca93a3440,0x71e474a34c3939f24ca93a3440973939,0x88c942a5c947b47b43b34caadb6b792a,0x41bd034ce93d34ce9e9aae95b3c34c34,0xd379f3e34caa2a792a4b3e94e94e94e9,0xaa134c793f3c3f34c2a541bd79793c1b,0x79630da9a930d397342ae96b7e9791bd,0xea94639393a795b79441e730d795b79,0xb4743ad044c4e9e939679a94295b7948,0xc947b47b43144caadb39744b344484d7,0x9e96b3e933244c3ad794e988c942a5c9,0x2a4b3e94e94e945cde9494f8da3344c2,0xa54da79a93c94f3f92cda3444caa2a79,0x94faa414c79014c3544c2]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_d_7 : List (List Nat) := ((s17_d_7_0 ++ s17_d_7_1) ++ (s17_d_7_2 ++ s17_d_7_3))
theorem s17_l_7 : LevelNA s17_T 7 s17_d_7 := (LevelNA_append (LevelNA_append s17_l_7_0 s17_l_7_1) (LevelNA_append s17_l_7_2 s17_l_7_3))
def s17_x_7 := toC16 s17_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_7 : 751 = s17_d_7.length := by decide +kernel
def s17_d_8_0 : List (List Nat) := decSt W_tab 353 [0x18fc446f0285,0x12d2f143f4,0x4ed4cf1d25f6c,0x18fb6af2b951,0x4bb61e1d42ce8a,0x36e8273e8ec9,0x1228860a41,0x7bd44b778b8c51,0x18fb6ad09468,0x18fb682f7d83,0x2272ae49802665,0x13fb9b4c3120,0x18fb6af2baaf,0x18fb6af2bac4,0x2272d610d26811,0x1909e0f830a7,0x18fb6cafa70d,0x18fc9d9366e7,0x18fb6c3d91d1,0x1bbbe97155748,0x2272ae8890b67d,0x18fb6af2baac,0x18fb6af2b94a,0x18fb6ad08041,0x2272ae78b35aca,0x18fb9762b1e7,0x13fbca7f6584,0x18fb6b833bef,0x19522ef143d4,0x125cf5ce27,0x18fb6ad08072,0x14a0c7b8cc34bec,0xef5760439f87,0xef5b0066153f,0xad92c3ffba,0x18fb9ca1122f,0x18fb9ca2fa51,0x4bb61e1d42ce87,0x36e8273e8ec6,0x18fb87a79127,0x1909e0d5f5c0,0xa512bb7bc9e5d4,0x18fba71dd2b3,0x7bd44b778b8c4e,0x18fb6ad08013,0x18fb6ad09045,0x18fb6acea983,0x18fb682f7960,0x2272ae49802242,0x13fb9b4c2cfd,0x190a12a87049,0x2272f2fcbb6920,0x18fd03d3bbee,0x2b9fc0797ee1b,0x18fb9ca2fa4e,0x2272f2fcbb192e,0x18fb9ca2f8ec,0x18fb9ca11229,0x18fb6ad0803c,0x14404e8723e6,0x18fb6cb18dce,0x18fd64d5b0b3,0x36e4871c1917,0x36e8273e8edb,0x2272d610b02d3f,0x1909e0d5f5d5,0x18fb6ad0810c,0x18fb6ad0ad3a,0x18fb6acec678,0x18fb682f9655,0x13fb9b4c49f2,0x4bb61e1d42e48b,0x4bb61e3a1bc808,0x36e831bb4f3e,0x4bb61e1d431e75,0x4bb61e1d4376b5,0x4bb61e1d7071f4,0x59e323f447e7,0x4bb61e1d780cf8,0x18fb6b05be2d,0x36e82771e515,0x121e3ca16a,0x36e8273e8ec3,0x4bb61e1d42ce83,0x36e8273e8d61,0x4bb61e1d42ce81,0x36e8273ca69e,0x36e4871c18fb,0x18fb6ad07fd3,0x18fb6c48fa57,0x12ab9d7205,0x5013daf5a1af0,0x18fb87a98dec,0x1228862042,0x7bd44b778ba252,0x18fb6ad095c9,0x18fb684dd4e4,0x2272ae499e7dc6,0x13fb9b6a8881,0x18fb6ad07ffd,0x1909fdaeef41,0xa512bb98a2df55]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_0 : LevelNA s17_T 8 s17_d_8_0 := levelStepA_fast (nl := 751) (nx := s17_x_7) (decHints s17_P 4048 [0xb292920e299eab25254b295529550909,0x2d221c891e2909ab254989292920e297,0x2d2d4d209094a1e09c4d54b525090983,0x52509098823d89a1d2090913d5b6d894,0x577bb7772b761e73b29e098b7557554b,0x8981e24e193e54e091e72b89e4d20984,0x519575c4d4b55254489822191955099b,0x2055198919219221909e1d6b05519519,0xc40d40d040d0440d540d4b5240d51948,0x4891972d262d42321c27b19040f1d321,0x905d1943d4321c89f4d240d040d51989,0x3d009098825d115d18e1d053d0cb02e0,0x9292ab209772242d49229b6888873d16,0x1c2122482240925d421c119562d42422,0xe20063d6b2e0455513d4b1e52ee54442,0xda4f9e262292a3d4898220055fb58981,0xfa4f1173da4f111f4d1e2122e4d222a1,0x54e6d3409097845da4fa4f111e2ab2a4,0x47743a4352d41d33932d339b32309195,0xbd37441d45d343434343d6d41d343d2e,0xd41d3a41ddb3b4d3a3a3343434465d45,0xd41d93d41d3a41d33a3441d42a3a4433,0x50fb541d41d55d793a3a3d43a38441,0x412621c1275d190621c1902919199e05,0xe050050fb585d4621c89120190005489,0x9b3d2019000548942721c27190190196,0x9000290600e0901900500009844721c8,0xc3d821c110090415989182d04904b291,0x1e3d000921c04a0d3d0002e096e00e09,0xf3d1a92d5907d10009090859f6d1a159,0xa63e0660609619019019fb6091956190,0x691e600019469666b966766695db9664,0x1e2940d3ddb029292e4b291e1904d4b9,0x94b2929a2d019196969191940e191b4b,0xe0090191901901900919501904469691,0x698b2d2e01946944a21c69404a029068,0xddb082d08b71e1975d19197b1944a21c,0x1e191b8b77191959dfb68b77696977e3,0x111ab21221902522198b77696988b5d0,0x224124269d5922744b99b662192fb660,0xe051919519519190919195509194b21c,0xfb55b89426b2191900e1900e190194,0xa2d8e04efb51efb58445b89c5d21919,0x11e0090974d74ddb174d1b5d00074d00,0xb290e195191909191927d9974d74d17d,0xb4e01901e19019190198b70e190191b4,0x925446969879d001919091969694469d,0x21122212e237d28919fb629029209191,0x86d79d12d9286d22bb2d49b929296a66,0xb3d26a21222a9d286d62295a2112299d,0xd2d6aa5dd986d6ab986dab107d86d16a,0x5dd986d86d89d6a17d1c5d2ab286d86d,0x4f3dd21c3ac3d3a44485d43a5e473e4d,0x99d4427d3a4484d21cd21c443944404d,0x663e06605050509055055d21cd21c0b,0xe05e21c89116167000e5de21c004a009,0x556550558f5d1e50555847de21c89162,0x8966001e5898966689663e06667d554b,0x9687d0e5d77d01636d54b52505816d89,0xfb588c9d890fd6b9d07bd5fed896bd6b,0x9891e63e06614d3e5055e9d4b554a505,0x9650555f5d4b5505a7d4898966001e58,0x48960551e895e66b3e0aed4558bd4558,0xe0668bd554b5565505506d4b1e505554,0x5250525f4898966001e5898966689663,0x6b967709777079bdab0168b75577554b,0xd6abd04577bb7778972b7031c7667776,0x9670b7d131c016754b525051e72b89bb,0x50ad7131c8946d6f9d0e7d57897c7d6b,0x1e589891921e192e00e19551955197e,0x110294b299b1e656656544898919190,0x29fb661065489294b29294b9b669b664,0x55195195195775536d4b55051ad4b989,0x40d5194820551989fb6fb6228919000,0x19040e2daed024d7a08bd414d567d4b5,0x989489291934d256d4f7d2aedaed275d,0x9666d1908d4aed8954d244d0f2d5aed1,0xfb12e024d00231c00294b294e0600600,0x864d231cb91292e06231cb9fb11231c,0xcbd0013e01b9bd1e0e5d35f3e009090,0x988838d113e08dbd11128d113e0e2d0,0x75d419544400770505770087d331c000,0x1e616644331c10004899b6464331c1e0,0x642e166f7d28b9226fb6612273e6031c,0xb966161cd4b9b9661122664b90cdb966,0x662929010e2919556d424629477666bd,0x1e54a4a55191e5fb1e5294b961262989,0x6689663e066f2d554b55655501e581fd,0xd4b1e5001fe582fd898966001e589896,0x489822001e58982228225e0e7d41e57b,0x8d001003babd1e0b9d48dce00900055f,0x8d48d111e05048d48d11148d1144d004,0xfdb91e611e65fd4e6fb666fb6683fd4,0x26656b9b92e154d28b9221223bbbd1e6,0x29469fd01955487fd455782cdb9b9112,0x774a7d42ad9d31d16d3947d331d89afd,0xd42fd431d41cd47931d4c97b0b08d4e4,0x1d48dfd475f443cd488865f7431d1b3f,0x85d42a97d31d26d31d392a57dc93a2a3,0x31d79fbd31d31d18d5b7931d42a1ad44,0xb031d31d6fd794fdc955f445f2a5431d,0xa0d3d693b0a0901cb0db0694cd01000c,0xf85983ad6995f0a5cd6985f593b15911,0xb6001954ad1a68d5920f6958d110f000,0x744394000095ad590019190090099,0x22921919219219195219221924431c41,0x4a229292292299b624495f531c6942ab,0xb290e1944531c6b222296cd321946942,0x8b771e291919098b773ad696929292e4,0x955191950e8b7769692929878d1e191b,0x192191e24000fdb019190192051951e1,0x95445b8919192230f01955b89191920e,0x900913e0b5f05b6b00919ab2209b61,0x2d8cd1078d322dca99010f22d00a2d99,0x10006ad022d22d09040f00d010088d2,0x7cd996cd9922d99ca22ddb122d199099,0xc5f9922d22d8ad997ad130f01909922d,0x3b129292293e269b6295299b69b66529,0x97ad122fb849b9292920e2923bab158d,0x1b1951919219091e199cdd9631cb9292,0x94420f696929292e4b291e8b70e19219,0xd5e476e4696929293b8cd1e1969691e2,0x444394da794ada5fa5f443a4da79441a,0x509055055a5fa5f449cd793b88d4419,0x548942731c209000404a029067e0505,0x9225254b295529550544731c89acd22e,0xe297b292920e294060f4902929090e2,0xe521e544831c891e2970f02548929292,0x40d5191989822001e52e192219192e05,0xb1e73b278b7779adab080f04b5214d50,0x906000978b772b89aad298d0458b7778,0xe9931c8200080f019500490292905052,0xe0f5f00060f2e0090e5f931cd5f20007,0xe5bad388bcdcb3e0838306fcb2e09ad7,0x981e24e044e5055191e54a5556555fb1,0x1e24e04b55525550ee54489822001e58,0x50f00070fae0090004489822001e5898,0x50fdcd00d1e05099399350f00d98d3e0,0xe2b3d22a31c222acd8e262292ecd350f,0xcd5a1e252d9a31cd95abcda31c5aaad1,0x3a4474747194771944a8dd9a31ca31cd,0x31c39badb31c39e5f36e439444a7d444,0x93e01940d05b31c39a8d79ecd31e457b,0x2009fcdc31c02019190090097700cad5,0x24d7a040d80ddc31c2000c31cb99b626,0xb0f651d1dd82d09dad2080f019a0f7a5,0x888ead49b9194bfb136f1726f5989fb1,0x695dd069e2d00f1d40de1d08d0fd31c,0xd5956fe3d690946f090ab02bfcd09ad0,0xd6986f5939866f3ad698f0f18c8d39b8,0x40d0531f6921f3996f59886dd0fad0d8,0x393971717709770b6fab00a6f0700019,0xb00c6f071901901940d05773941f0007,0x19196919119170e8b746fdb07751fd,0xbb1dde6f072f7d221914d2528b769d6f,0x2d2773b2207f27b99b67677f6f3b2271,0x673b21e7c8d393951d2775742256d246,0x9aed2521e7393937f2817f427131c6e7,0x2c6b22191cbb0f2742c07191934d2191,0x28b76b2247f1919690e8b1e76b21e784,0x16916661609619219219fb6619195619,0x971e6b9666131c71e6a42cb9664a6711,0x1934d191972d1971f7b9691e61128b76,0x7d42c6b2191918b77f0f6969c42c272e,0x92198b776969052c28e42c1e19698b2e,0x76152cb967101f031c6916192192fb61,0x57f7031c69452c6352c1252c8b769c7d,0xaddb0ead00e195519195195191951919,0xb891919252c192194426b2191901940f,0x51919445b8977f267f0195191989195,0xd000919098952c0781f05b6b0021919,0x17fb5d990090099906ddb1d002dd2e04,0x2c40d00897fb1d87f0b1dca78d1e42c1,0x9909944d00908062c0f52c0b1db1d0e5,0xcd992bf42c12b27f9907fb1db1d98d00,0xb1db1d8ab67f0190b1d99cab1d99b1d7,0x862c2b78d7f22820191925c7f99b7f99,0x2294d2c2d17dd3dd1e254d22219fb629,0xf228f7f94d91f249b9296a9b62637fd9,0x6af4d2628072c29f62c2828f294d2808,0x4dd2d6a1d6fd94b11f94d94daad226a2,0xd994d94d6b2b77f219294d6ab994dd99,0x44408d4443d451e748f3e75738f6ab1f,0x77757f771f73939773a721f3939ab0dd,0x19091e8b7739397b3b6b97f448b77739,0x5d195191969191b19672c291e19572c,0x69697731f6969ab16f8b72e1966d1919,0xfb6190e097769697b3b6bd52c1e8b2e7,0xb2626191900e191b0efb6198e091901e,0x72c02609844696b26191909091919696,0x968f058fb9c1f6b9609094a1e09cad07,0xe098b751e7402609098878fb9d1f6090,0x4bb998f60984077bb7772b766766b969,0xb9b93e9b1e62eab2020299b6609091e7,0xc8f0cb00e098a8fb9b9299b6609ab20,0x88809f10909f8f088e8f1d8f10909fcd,0x92909e8fb919b62b76c1fb9662902268,0x68fb4f9e0501902939fb9616229b9662,0xe0090b4fb4f1e200f8fb4f0002004000,0x8f666d1fb91e64e2de68e1fb4fb4f221,0x8f1fb9b9116622096b9b91109fb91119,0x3390dd3433b99b6309292c3e90909730,0x39f33319f03d3a8f37733ae93d72c03d,0x3d35b33392c37337903df1f33e1f03d3,0xe72c03d3a3adb303d0e793a343a3a330,0x38dd7909303d7929f03d3a3a3b8f3a3a,0xb554a5fb55505fb503d03d9dd793a33a,0x22e0290a0f554b5529550557555492c4,0x1000e09849f898229001e58989292229,0x2f11129d14a4e12e09dad0490d3d100,0x982d0400098859f3b1e10909add0498,0x69f49b92b7fb1117111041c1fb11613e,0x879f041c1109]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_1 : List (List Nat) := decSt W_tab 353 [0x18fb87d53494,0x18fcad4e87ad,0x3d62294661e34,0x2272d610b02d27,0x18fb87a97946,0x18fb87a977e4,0x18fb87a79121,0x18fb6ad07fd7,0x2272d610b02d23,0x1423627c37de,0x1909e0d5f5ea,0x1960b2149293,0x77b699b470ab,0x1909e160c41e,0x1955d9907a10,0x1909e103992d,0x59cd7d68d765,0x190a0acadfe6,0xa4944425d694,0x1909e0d5f5bd,0x1228860b9c,0x1228860a3a,0x1909e0d5f5ba,0x1228842377,0x1909e0d5f5bf,0x121b6832d7,0x1909e0d5f5b9,0x1cf3ec4b54,0x18fb6cb928d2,0x18fcb28ce7ef,0x129be2513f,0x77b68f37fec0,0x7bd44b778bdc3c,0x18fb6ad0cfb3,0x18fb689db08e,0x2272ae49ee5970,0x13fb9bba642b,0x18fb6ad0810d,0xa512bb7bf78941,0xa512bb7d4079ae,0x18fb6c471396,0x77b68f37b030,0x77b68f37aece,0xa512bb7bc9e5ce,0x77b68f35c80b,0x77b2ef153a68,0x18fb6ad07ffc,0x18fd6a1410f5,0x18fcdc7fe9ff,0x1972b8ab30ca,0x12748e7f50,0x7bd44b77b92fbb,0x59c9d2f74496,0x59cd7317d238,0x18fb6afe2332,0x18fb6afe21d0,0x18fb6ad08040,0x18fba71dd2ad,0x2272ae886e7b8f,0x13fbda3a864a,0x18fb6ad0810e,0x7bd44b778ceea3,0x59cd72ec16ea,0x7bd44b778b8c4a,0x59cd72ec1588,0x59cd72ea2ec5,0x59c9d2c9a122,0x18fb6ad08015,0x18fb6b391488,0x18fb6ad08052,0x18fd10efac93,0x18fb6ad07fee,0x52e1b59cb80d9,0x18fb6acea560,0x18fb682f753d,0x13fb9b4c28da,0x18fb6ad08d1f,0x18fb6b391491,0x18fb6ad08cbb,0x18fd10efac9c,0x18fb6ad08c57,0x52e1b59cb80e2,0x18fb6ad08c21,0x121e09561f,0x18fb6ad08c1f,0x121e076f5c,0x18fb6ad08c1e,0xe7de6e1b9,0x18fb6ad07fd9,0x18fb6ad07fda,0x18fb6ad07fce,0x18fb682f73dc,0x2272ae49801cbe,0x13fb9b4c2779,0x18fb6acea420,0x18fb6acea421,0x18fb6acea415,0x18fb6acea3fd,0x121e05873a,0x18fb6acea3fc,0xe7de4f997,0x18fb6ad07fef]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_1 : LevelNA s17_T 8 s17_d_8_1 := levelStepA_fast (nl := 751) (nx := s17_x_7) (decHints s17_P 4115 [0xb1fb11163e10961dd2141c2292220612,0xe189f3141cb91fb16110a2c2141cb97f,0x99b66e1091fb126fe9c4fc4f19151fb1,0x11899fc4fe92a2cc4f114a129fb1fb10,0xb2952b7744292944b9fe9c4fc4f111fb,0x4429297b2b772b70e2b7702f39129294,0x1914b292906009292b7739392929cdd1,0xad096d02b50d1950523e07a2c02b5295,0x199a0020032f96dc9f20499f5982000e,0xa2c250d269f0add96d02000d9f096d50,0x9096d96d450da9f9a96d50d8996d50d0,0x960e098f9f96d96dda2c50de9f242f00,0x1a4d5e12dd0a4d0a2d1001002e0961e0,0x862fa4da4d1e142f00909a4da4dcdd11,0x292fb126299b62909299b66099b62929,0x209849b929fb10efb1fb2e13dd249229,0xb629294b29529872f441cb929fb11e9f,0x5f49541cfb1fb1170efb1297b2909299,0xf09ab49541cfb10efb2e129fb129c0fd,0x9364af093af081af541c4929fb113bc9,0x8f3d0fe5f449f64d49b929296b717292,0x7dab9fe9a9c1d39da89f3a979f3a22fa,0xdaa96af3a892fc1d0b0b0bf9fc1dc1d7,0xca9da18da9c3d3ac1dc1db2f5b7a9a2f,0x9daa9bddc1d3ab8f3a3ac1dc1d4da692,0x2afa982fa90af3a4b32f09c1dc1dda8a,0x3e0eb2c000db2c0004a0090900c1dc1d,0x3e85987afdb59cb2e05dd00fb2c004cd,0xdb0fb2c0069cbd0053d088aaf599afcb,0x2c497c2c5cd69149caf2b491a049c8f0,0x2cf90bf49faf0eaf0d8d69daf1af988c,0x3dab00ab01a01a00e091bf1afc2c69ec,0xc394a3392bf302f39113911d2c13e09e,0x1e18d2c39ddd39884bf109093bf0641,0x1ad2c6e14a109109156f0adb0a115bf1,0x15d188ed2c3b3e1dd2c0a49c2f116bf1,0xd8f15906f5cdf9859caff9595928d159,0xc59abff9889bff98bf3b16bf111d2c11,0xcbf101e188ae2cf9bbff9e2f1d2f16e2,0x2c3ebf1e18dbf9e1091b8d37c2c0a111,0x97af3b11a25d10cf383f2c3e1fbf0a1f,0x96f2c0913911e8f13adab01ac8dcb1a4,0x1aabf399f2cfb3985bebf113b102f390,0x6dc6d36cf395cf394cf4913f13cf12cf,0x2f582c3866f385b8af8003c03ffddbdf,0x8ab81cf33bc2f8203c132bf334a30931,0x76d594bd12df03c388c03c3889cf3888,0x3912d49682c12dd8dab859cb1af95959,0x2ddcf5988403cabf391fb39db9bf2bfb,0x90513c390df39fcff9213c49ecf1,0xf2e063d2e0813c000713c000101df,0xfcb08597cf1adb59cb2e0fad000eaf00,0xf8f005df0e13c0833f0023f1a3df592d,0x8888886df04a06bcb6bab7b8b3bf0add,0xfaf010f009094a0e09adf0909723c09,0xdcacaedd16df04a096bcb3cf1d2f16dd,0xd5e1bdf111d23c1c23c11109111018fd,0x9cb13f111e2f4e109f1117dd0adb0a58,0x73d1173f18edf11188853f3b1143f0a4,0x17b2df4a15bccf4bf111fbcd9b9af07d,0x3c3b1f94a4acacaa33c590f9888bbedd,0xc2cf9aaf595938d5983d8a88c33cf9b3,0xbbbff9ed2c495d2c8a49982c8a5990fe,0x87b633c49caca323c59fcff98d03c498,0xccd68d2ad92d49d8a888343c4acaca88,0x8b3df4aca7b4f2c6d2c8aeba82c8a96f,0x139a43c35b39943c30398eb6b53fcaca,0xa4c2c1aebd1ad6d3d43c3c43c39b43c3,0xcf3ab6bddd393a3eb19f321f39bad31,0x6b5b6b4bfdd38df1a0df39f03c35cf39,0xa9bbaf4adfbdfb93d3a8888053c3a85b,0x5b6b4b0ed3a9b23f4a60dab7bfeb29f3,0xe191b0efb6198e091901e190190e096b,0x53c11919090919196969446969191900,0xe09a6f04904b29529290290984469695,0x653c049741c29fb10e297b29fb10e299,0x953c05ad009098753c741c491e290909,0xc039d39db53c1a53c109094a1e09b6f0,0x12e091e7404009098888d53c10909c53,0x119b6707421e73939263c1098405e739,0x50190773911147393971709771b53c39,0xc3f49ac3f9a44e0c53cc3f1e0653c8e0,0xe161fb11183f4c3fc3f363c9a1e00904,0x2e1d53c2ed1e141f5a2ed5a11553c124,0x563c2ed2ed1e1363c5a0912ed2ed263c,0x753c6b74443976b7e90909791d6b7478,0x4739563c3e9473976b7773063c39e939,0x394c943443ae93976b73a6b773a91de9,0x393a3163c941c3a3a3939853c3a3ae94,0x39663ca93a33ae983f4097941c393a3a,0x73e5055fb5554b54a52955505fb5941c,0xe109724404789822001e5789722273e0,0x2440773911147b9779b677763c391171,0x773911147b91e7097863c391171e1097,0xb9664a672e166160967222666fb65622,0xa63c7b9b91e611227b971e609666963c,0xa41c4003bfa41c069f05019404040400,0x41ca41c88b63c009044892e42444a41c,0x5d99009909909901ed1e091ed5e81e4a,0xc00909e8d99ca3993cdddb11db1e8d1b,0x731391840173c3073c3e8de8da3f1b63,0xbd99b616ab1a6d3e1c2d2ab16762932b,0xc1573c1a6d11188273ca6d1c63c49b93,0x114bfa6d1d2dd921ed9a6dab16129673,0xda3f193ffb091a6dd9b9a6dd9a6d263c,0x473e4095e709777873cd9773cd9a6da6,0x977739777a63c73939ddd393979f377,0x2b76791d778b7577739393b0b073c344,0x73a78d2c3939f92c3773e40977397bb7,0x1928b7739393b0b173c344092e739397,0x61944cbf696919190919261921efb60e,0x6969191920e191b19226261919031cfb,0x19152216122446969191926973c11919,0xc41c114a11616091664e166e6f2c41c2,0x3c41cb9111611a73c2c41cb90911103f,0xc73c1e63e16616661e2666266622b73c,0xc220cd669d2d73ce9b9b91e61128b9b9,0xb9083c6b96763c103ff73c116f6f2e73,0x29b62688483cb9383c6283c1183c2d4f,0x9b97b99b6083cb966fb17119b6162927,0x9fb1111e629292266266222b7b966122,0x7774226422929b9b91e61122299b2e62,0x1422b777c73cb9672b777ebf39116292,0x3c205e2521922272b774bb9883c6783c,0x1e2183cf3f1e249afbff3f9a0a2c22a7,0x92e1a83c4f3ff3f1e2983c9a624f3f4,0x283c0bd1e107f30bd00d111973c106e1,0x3c30bd0bd1e1983c00d610bd3783c1e1,0x661e2666229b1e64a4a4e6096fb656b8,0xc83ce9b9b966112266b9b9883c2e63e1,0xb9b9383cb91e63e16662e266622ae626,0x9b667292b76b7478d83cb9b966112266,0x4739777583c39e9397e93336b71e4397,0x43397296b7729e4fe96b74739d83ce93,0x989fcb3b73c33ae943941cd7944a7de9,0x675ed39683c5edd73c5ed39390cf5ed3,0x5fb55ed39e83c79c83ce9b83c3a83c4,0x554b552955055131c71e54b54a529555,0x47898229001e5789292229271e029075,0x2b76f2c3912b77f83c39119b62907442,0x2521942442422242b739fb114293971e,0x4891e42250d24404442cf4f0c4f0c50d,0x919b6421e44f0c4f0c293c28093c2924,0x178d017fdb10929098493c17393c14bb,0x93cd1dca11cdddb109109db13cfd1d1e,0x18a93c1993c1d1dd1d11188693cd1d10,0x83c11d1d17cd9909927f0e99d1ddb109,0x1dc93c1193c99fb1d1d99cad1d99d1d7,0xb66299b69b69b629e93c99d93c99d1dd,0xbab113f3b1292922937fd92492d920e9,0x9c93c1293c29b62929b9ab49b929fb13,0x77473e463e767774772929b3fd9f41cb,0xc442b7773973939773a75cf3939da39f,0xa3c2909294b2952b773939b3fda5b693,0x9292b777442929446292939297b1e290,0x9295b793c44292b772b71e2b776cf393,0x4a55565001df6b2e06e5fb2e57739392,0x2a3c489822fb500558981e2551a3c555,0x919551919570e1969191b19119091e19,0x9519195b891e6401db06619195191951,0x921e292e055fb50e29ae5445b8966101,0x4894b5529290055894b553a3c5554a52,0x9569191b4b290e195a3c19091e194a3c,0x6b240813cdb07a2c0191955195195191,0xe5445b897a3c26a3c019519195b89442,0x1e54a54a5775565772255fb5772e0c,0xe06a3c000ca00019e009000557789822,0x99b0d9900db0d00d67f000b0d00030f2,0x2218e2622929a3c99b0db0d8a3c00d50,0xd5a77f222f0d222c5d2e27a3c228b92,0x3edd9f0df0d8a3c5a52d9f0dd95a2dff,0x55f444a3d490d4444a3c4442a3cce474,0xa3c85490d7923f90dc932f794490d444,0x9da3c691e198ba3c1e1990d90d3ed799,0x19195b89426b25e051951951905540e1,0x6b2e054ed1e525055445b89d3f200fb5,0x500558981e2550b3c5554b555250033f,0x51940e19690e192b3c0e19e3f4898225,0x19195b81e2404dfdb020251925192552,0x2e055050001e521e5445b8223b3c0195,0x4b55220055894b554b3c5554b5222822,0x519690e197b3c0e196b3c0e195b3c489,0x894426b2405dfdb0d9f04555195194ed,0xe525505445b899b3c28b3c019519195b,0x1e5e0d54b5894b55251e255054e042,0xab3c000e0d6b1e02050190554489822,0x93c9ab0d9ab63c0006dfb0d1e042fce,0xeb3c008cb3cb0db0d04f9a090b0db0d,0xcb0db0d08b3c0b0d03b3c014f0b0db0d,0x6edb0db0d80c3c090e0d0b0db0d6b983,0x3ff0d9ae9fce24c3c222822202521928,0x3c9a62f0df0d293c222f0d222c63c9a4,0xd3f28c3c2f0d27c3c2285c3cf0df0d0c,0x2f0df0d8b363c7dff0df0d29b3c2f0d2,0x3c4045419488edf0df0d4b04fd0d2e0d,0xf90d90df9fe1f7e490d4894cc3c424bc,0xb3c744490d444a83c490d90d4483f48d,0x3f490d4ec3c4dc3c44490d90d2b1b4bc,0x490d90d9df90d90d52f8dd90d45b3c4e,0x9555fb50990d90d2b1b4bdb3c60d4e0d,0x909723c892efb6e50e0975554b54a52,0x9609fb6568fc3c8982209fb1e58981e2,0x90e0960eab202066609097666b964a60,0xd3cb9b96609ab2066b9b92e60909adfb,0x2b296d3c61091ed095d3c1983d3c5081,0x11ed5e0981f081d0b5f0090981d81d3b,0x7d3c10909ab3c091de981de9393c181d,0x111d0db91e128e161fb18d3ce981d81d,0x111edd70d1e187f5a70d5a17d2e17d3c,0x6b737824f70d70d04f5a09170d70da3f,0x331d3c4fc3c3ca3144f3309093300909,0xd20d3362f397f39937738d3ce93339db,0x320d24fcb3c20d3693c3073c333a33fd,0xc3a430d3c3a320d3a954f33a33c93a37,0xdc988dc927d3a3a33a360d390e3a32d3,0x3cc909320da90ed4b0e3a30af3a3a320,0xd3c000f8d000dd3c00020d20d34fa9db,0x100090900f8df8d893c1f8d15e08e09e,0x3c11109d1112e3c10080e3cf8df8d64f,0x9091109d09d2e1e52c009d01008e093e,0x3c118886e3c0084e3c09d09d11eb3c00,0x1d1f52c081d06ad07e0981d81dca38ae,0x1d81dce3c114f0090944f381d3993c18,0xd7adde1ee3c111ca1110109111de3c38,0x6170d70dc93c11170d11191f00d70d00,0x2f3c170d174f118fe3c70d70d0c3c00d,0x70da7fdcd70d70d1ce3c170d70d164f1,0x3c383f3c70d70d1c3c8a3cd0d109170d,0xe3c20d3ca996f3c31995f3c309909317,0x9920d993fd3a3de3c3320d20d34e3c30,0x9920d3d93c99b83c320d20db7f99ecd3,0x8f3c3a7f3c20d20d2bfe3c6ed0b7320d,0xf4fd3a20d4b3a5e3c3a1e3c20d20d888,0xd20d2b9ed3c3c9a3c60d3a092e20dc5,0x62e0299b67e575554b54a5195505fb52,0x8cf3c89899b6001e589892926299b]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8_2 : List (List Nat) := decSt W_tab 353 [0x18fb6ad15db1,0x18fb6b14f435,0x18fb6ad07fca,0x3369ca8284214,0x2272ae498019fc,0x13fb9b4c24b7,0x18fb682f7153,0x18fb69618835,0x18fb682f714b,0x18fbc6941439,0x18fb682f712e,0x3369ca82659f8,0x18fb682f7119,0xe7b45c6b4,0x18fb6ad07ff6,0x18fb6ad0c4a2,0x2272ae85cf4b6e,0x18fb6afc3c68,0x18fb6ad0801d,0x2272f69a3c76ac,0x18fb9f422a66,0x13fb9b4c2397,0x13fb9bab2e23,0x13fb9b4c2458,0x13fbd79b5629,0x13fb9b4c23be,0x1443ec088167]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8_2 : LevelNA s17_T 8 s17_d_8_2 := levelStepA_fast (nl := 751) (nx := s17_x_7) (decHints s17_P 1155 [0x41696966191940e191b1951e1909be19,0x666fb6562244696966111e1969691e64,0x6ef3c6664a6096611c23cb91111e61e2,0xb29295298ff3cb9b9660961128b9b94e,0x637d2051c297b1e29204c290929104c4,0xb669b631bdf3b1299b68d7f2492295fd,0xe9051cb99b6ee3c14c3c229ab49b9299,0x6778e60967711166fb6567722662284f,0x404c2662b292b76677b9b9661122664a,0x9ff3c34cf3c49b92929604c66d9504c1,0xcdf72ff1ff7f79d92cd777984f8dafa3,0x5c3cfafab3fd9da8d83c79fafa273ca9,0x4c79804ca9704c79c83c797dafafe3c,0xda004c793aa9479df3c79fafaa04cda9,0xa99dd79fa799cd796fd7999d79fa7939,0xa9eda97ed796fafadafa7963ffaa982f,0x29266c04c0e29151c0e29b04c0e29faf,0x9ab49b9473c1ddf3b13e262929262926,0x9221223e62668d04c151cb974f122562,0xfb6b9b92e166f04c666b96661608f28b,0x51c1e298114c1e29014cd9b9b9116622,0xf24921269b6fb166629414c0e29314c2,0x14c251cb9117c3c209629ab49b92e118,0xdfb91111e26626226714c66616662685,0xcb9b966112266b9b966814c666b9611e,0x929051c0e29d14c0e298b14c1e298914,0xb1828f2492a9d2e14c66629714c69b62,0xb92f3c18c3c29b629ab49b9573c173f3,0xb966162e166263e2e14c5e68f14c051c,0x224c3b4b66124cd9b9b911221e6b96b9,0xd9d04cfafab9d98424c1d9324cd924b6,0xd9d9fad945d124cd98f14cfafa2b514c,0x9fafa773cd98563c833cfafab1fd9a8d,0xfa88888624cfafa3f3ceb8edd97fafad,0xfa933c1efad5d55dfafa2b4b0be04cfa,0x5505fb5fafa4f3cebac3c3ed60dfad0d,0x51e722772e09e51955c24c4b554a5295,0x1e191b0efb60e19099e8b7789822001e,0x3c31e8b769474696974943c69693af35,0x4d24ce943976b1e747476969324cdb5f,0x9347397e93a7e93939e9e24c777e9374,0x37443949fd1948034c5f24c4339424ce,0x94a3929db6234c773ae9a43c91d394af,0xe944f3bc3c47397e991d39093ae991de,0x4a616096fb65691d791d39524c504c09,0x12266773e67711166772266229b66b96,0x33744334ce944391e76b74777b9b9661,0xe9604c347395ed7e939397776b7e93e9,0x48f744394b29434c2952929afd294339,0x61e297b4e2b7e9b43cfb392929091e29,0x34c777e4f7e4f391e296f3c3cc3c4739,0x3cd4465d43e7477734c391e7634c7775,0x8f3cc94457773939e43c393992f79444,0x4c4443a6e47834c47474773939824c79,0x8b7351c39f43c351c395af3443944493,0xc1e7a34c41e7351c39924ccb9f3c31e4,0xa39393a33e41e73a1e7d34c391e78b34,0x73a77473939a24ca93a3440977739393,0x91d396af3439475f44888e34c433976b,0x91d791d3991de93939b2fe98244c053c,0x477791d39b24c804c8d3ce954f3dc3c4,0xc3985b793e477544c3e739777444c777,0xc473939904c79af3ca94467773939153,0x944888644c48dfd43397544c776b7834,0x939da39253ce4f39b2fe93a3a2fda343,0x3984fe9a04cdabf3c3ec3c42b7e4fe93,0xe4f]) s17_cfg s17_l_7 s17_n_7 rfl (by decide +kernel)
def s17_d_8 : List (List Nat) := (s17_d_8_0 ++ (s17_d_8_1 ++ s17_d_8_2))
theorem s17_l_8 : LevelNA s17_T 8 s17_d_8 := (LevelNA_append s17_l_8_0 (LevelNA_append s17_l_8_1 s17_l_8_2))
def s17_x_8 := toC16 s17_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_8 : 231 = s17_d_8.length := by decide +kernel
def s17_d_9 : List (List Nat) := decSt W_tab 353 [0x18fb6ad07fbf,0x18fb6af2baa3,0x18fb6ad07fbc,0x18fb9ca2fa45,0x18fb6ad07fd1,0x36e8273e8eba,0x18fb6ad095c0,0x18fb87a9793d,0x1228860b93,0x18fb6ad0cfaa,0x77b68f37b027,0x18fb6afe2329,0x59cd72ec16e1,0x18fb6ad07fb9,0x121e094b18,0x18fb6ad07fb8,0x121e0949b6,0x18fb6ad07fb6,0x121e0762f3,0x18fb6ad07fb5,0xe7de6d550]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_9 : LevelNA s17_T 9 s17_d_9 := levelStepA_fast (nl := 231) (nx := s17_x_8) (decHints s17_P 924 [0x4d09c4d0e096b451c09094a0932d0e09,0x451c20909bb451c2e09842d54b52509d,0x451c8952d2090923d50909451c89a1d2,0x962d0919f1d019019e1d009d4d098fb,0x5d0921c194a043d19f4d040972d921c,0xbd19c6d0925d19469415d921c6953d19,0xdf4fd6d894a549d0fb583d4921c69884,0x6885d5f4f4b5865d2e1d058888a3d593,0x5f4f898e3d6f4fb96d3d0c3df4f082d1,0x865d2192804df4f8995d6f3d092d507d,0x229248b2d651c6943d19ab2292192192,0x2988c2d19469b5d1959d2651c194a229,0x9d2a3d579d0fb527d4651c6917d19c5d,0x1c0a9d0837d44b525f1d05751c894a58,0x5d257d047d5e5d548942751c240d5d75,0x837d4196919885d19842d06d4751c89f,0x7d851c6953d190977d7826d851c6986b,0xc9d19851c194a69769b5d1988886bd78,0x26090925f0e098bd19a7d7851c698888,0x9abd0e099bd951c09094a0967d0951c0,0x1cb9c7d6b960909b7d951c0e09bbd090,0x2d162d09846d951cb9f9d61e09e7d095,0x9bbd09096ba9d29d29d43d291ad1298,0x56d129d294a129f7d1fb1e2d0924d29d,0x9d66d2908d2954d098f2d29d29d34d29,0xd096bd5d835f8bc3d7b13d09864d29d2,0xe098888881fd098888888828d095bb7,0x94a092cd0e0936d039d0a5d009095fd,0xfd039d39d8fd139d17fd4e096fd39d09,0x4744394d3d409865f39d39dafd11e099,0xc397fd090928d641c09e2d0953d76e1c,0x9dfd4641c74a3973934d783cd7cfd641,0x3ad2a3d615d295f75cd7641c3988efd0,0x38dd4f1f7d16ffd109687d2d4f22e3d6,0x2d4fb98858db9610fd4f00fb94a6cfd1,0x9f6d4a1d87cdd4fb978d66cd65ad14ad,0x2ada51c3929c7db5d29b5f46bd744392,0xc294a397398858d293934d29098cd7eb,0x919c5f298ad7a51c397ad298888d4a51,0x580f570f19e0d51b1960f5acd199cd50,0x1947d5e0d19e0d5c2d1992d525d1923d,0x8d29ad048942e0d2400cde0d0f2d0c9d,0xe0d9be7d8bcde0de0d8888aad4e0d899,0x8ccd4a0ee0d6b4ade0de0d6bbb1cde0d,0x4a4a1e090dd0e09fcd098a8de0de0d88,0x54d0e09d9d0ca0d2d0c6d2e0916f0e09,0x1ccd0caca40f1ca1efd0e091fdca1e09,0x3d0936f09caca0926f0988dadcacaa0f,0x9ad4a09caca7b5adcacaeb57dcaca8bf,0x295dd609294dd6d0f2983ddcaca8cb8b,0xd0d2c5d2995d663d256f646f29d0d67b,0xd29d0d64cd17d1cd0d108d29f9d6e9d2,0xb8dd0db9ead1dcd2d0db97ad2978d6d0,0xdfbf5dd0dd0deb52d876fd0dd0d88888,0xdd0d5b4b9b98d4a0ed0d8b9b2fdd0dd0,0x39bb78821f7811f0977dd46dd78d8dd0,0xd60d39bb8ba7d706d4439404d433d60d,0x460d760d398ad787cd60d395cd787b3f,0x4d60d60d88888b6f60d396b5b5b4ba8d,0xe60d4fd60d60dbb0ad60d60d8ba2ddbe,0x60d60d6b5b5b4babaad4a0]) s17_cfg s17_l_8 s17_n_8 rfl (by decide +kernel)
def s17_x_9 := toC16 s17_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_9 : 21 = s17_d_9.length := by decide +kernel
def s17_d_10 : List (List Nat) := decSt W_tab 353 [0x121e094b0f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_10 : LevelNA s17_T 10 s17_d_10 := levelStepA_fast (nl := 21) (nx := s17_x_9) (decHints s17_P 31 [0xe4d4a4a8823d4a4a88842d4a4a88832d,0x853d4a4a88888f1d4a4a8]) s17_cfg s17_l_9 s17_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowNA s17_R s17_T 11 := lowSearchA s17_B s17_l_10 (by decide +kernel)

def s18_T : Nat := 13889368372107280126
def s18_R : List Nat := [0,1,2,3,4,5]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,17,25),(4,0,16),(5,2,34)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOKA s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SlicePropA s18_R s18_T (18374966859414961920,11,[1,2,5,0,4]) := mkSliceA (w := 8) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceDA := [(18374966859414961920,11,[1,2,5,0,4])]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SlicePropA s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : TabsA := (s18_C.map (mkCutA s18_Z),[],[1,2,4,15,16,17,20,23,26,33,38,45,63],[0,25,27,28,31,32,34,48,59,61])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsPA s18_R s18_T s18_t := mkTabsPA (cutsGoodA s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,16,32768,65536,131072,1048576,8388608,67108864,8589934592,274877906944,35184372088832,9223372036854775808]
def s18_QM : List Nat := [1,33554432,134217728,268435456,2147483648,4294967296,17179869184,281474976710656,576460752303423488,2305843009213693952]
def s18_C16 := toC16 s18_t.cuts
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfgA s18_R s18_T s18_E s18_t 1 1023 13 10 1024 (ofL [1127000493261825,1127000493261825,1]) (ofL [1152921504606846975,1152921504606846975,1023]) s18_PM s18_QM s18_C16 := mkDagCfgA s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_11 : List (List Nat) := decSt W_tab 353 [0x6dad344b1c06f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_11 : LevelNA s18_T 11 s18_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x1bfe0]) s18_cfg (LevelNA_nil s18_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowNA s18_R s18_T 12 := lowSearchA s18_B s18_l_11 (by decide +kernel)

def T_raw : Nat := 13889368372107280126
def wit : Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [12]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s18_B (by change LowNA s18_R s18_T 12; exact s18_L) h hlt

end PEqualNP.Outside.V_meta_128492__k12

theorem PEqualNP.Outside.V_meta_128492__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889368372107280126 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889368372107280126 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128492__k12.upper, PEqualNP.Outside.V_meta_128492__k12.lower⟩
