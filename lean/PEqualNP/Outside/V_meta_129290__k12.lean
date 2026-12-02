import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129290__k12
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
def W_tab : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0xffffffff,0xff00ff00ff00ff,0xffff0000ffff,0xfcfcfcfcfcfcfcfc,0x3333333333333333,0xffaaffaaffaaffaa,0xffff0000ffffffff,0xffff000000000000,0x5555555555555555,0xffff00000000],[0xffaaffaa00000000,0xccccccccffffffff,0xeeeeeeeeeeeeeeee,0xffffffffff00ff00,0xffccffccffccffcc,0xaaaaaaaaffffffff,0xffffffffaaaaaaaa,0xffffaaaaffffaaaa,0xffffffffcccccccc,0xccccffffcccccccc,0xccccffffccccffff,0x55005500550055,0xf0f0f0f0f0f0f0f,0xffffffffffff0000,0xfffafffaf0f0f0f0,0xfafafafafafafafa],[0xff000000ff000000,0xf0f0fffff0f0f0f0,0xfff0fff0fff0fff0,0xffffccccffffcccc,0xffffff00ffffff00,0x33003300330033,0x303030303030303,0xf0f00000f0f00000,0xeeeeeeee00000000,0xfefefefef0f0f0f0,0xf000f000f000f000,0x3333000033330000,0xfefefefefefefefe,0xff00ff00aa00aa,0xcccc0000cccc0000,0xfffff0f0fffff0f0],[0xcccc0000cccccccc,0xfff0f0f0fff0f0f0,0x3333000033333333,0xffffaaaa00000000,0xffeeffeeffeeffee,0xffffffffffaaffaa,0xffff0000aaaa,0xfff00000fff00000,0xff000000ff,0xfcfcfffffcfcfcfc,0xfffcfffcfffcfffc,0x550055ffffffff,0xffffffaaffffffaa,0x3300330033003300,0xeeeeeeeeffffffff,0xff00ff],[0xffffffffffff,0xffffaaaaffffffff,0xcc00cc00cc00cc00,0xf0f0f000f0f0f000,0xfefefefefef0fef0,0xeeeeeeeeee00ee00,0xffff0000cccc0000,0xffff0000aaaa0000,0xffaaffaaffffffff,0xff00ff00ffffffff,0xffffaaaaaaaaaaaa,0xffffff00ffffff,0xfffffffffcfcfcfc,0xffffffffeeeeeeee,0xccddccddccddccdd,0xf000f000f000f],[0xffff0000ff000000,0xaaaaffffaaaaaaaa,0xaaaaaaaaaa00aa00,0xaaaaffffaaaaffff,0xfff0ff00fff0ff00,0xfffff000fffff000,0xffaa0000ffaa0000,0x33333333,0xffff,0xf0f00000f0f0,0xffeeffee00000000,0xffff0000cccc,0xffaaffaacc88cc88,0xffeeffeecccccccc,0xffffeeeeffffeeee,0xffffff00ff00ff00],[0xf0f0fffff0f0ffff,0x8888aaaa8888aaaa,0xfcfc0000fcfcfcfc,0xfefefefe00000000,0xffaaffaaffaa0000,0x330033ffffffff,0xffffccccffffffff,0x3000300030003,0xfffefffefcfcfcfc,0xff00ff00ff55ff55,0xf0f00000f0f0f0f,0xffffffaa00000000,0xffffffffff,0x505050505050505,0xfafa0000fafa0000,0xccccccffccccccff],[0xff000000ff0000,0xfffefffef0f0f0f0,0x300030f0f0f0f,0xfffafffafcf8fcf8,0x500050f0f0f0f,0xff00ff00ff,0xffffaaaaff00aa00,0xbbaabbaabbaabbaa,0xf3f0f3f0f3f0f3f0,0xfcfcfffffcfcffff,0xf00ff000f00ff,0xaaaaaaffaaaaaaff,0x303000003030303,0xccccccccccffccff,0x55005500000000,0xfcfcfcfcffffffff],[0xff000000ff00,0xff00f000ff00f000,0xfcfc0000fcfc0000,0xfff0f000fff0f000,0xfaaafaaafaaafaaa,0xbbbbaaaabbbbaaaa,0xf000f000f000f0,0xcc88cc88ffaaffaa,0xffffffaaaaaaaaaa,0xffffff0000000000,0x33003300000000,0xaabbaabbaabbaabb,0xffffffaaffaaffaa,0xffffffffffffaaaa,0x3333303033333030,0xffff0000ffff3333],[0xff00ff00aa00aa00,0xffff0000ffff00ff,0xffff00ffffff,0xfffcfffcf0f0f0f0,0xffccffcc00000000,0xeeeeeeeeeeee0000,0xfffefffefffefffe,0xffffffffffffcccc,0xffffffaaffff0000,0xffffaaaacccc8888,0xffffeeeecccccccc,0xaaaaaaaaaaffaaff,0xaaaaaaaaaaaaffff,0xffccccccffcccccc,0xcccfcccfcccfcccf,0xfafaaaaafafaaaaa],[0xff00f000ff00f0,0xccdd0000ccdd0000,0xfffafffafff0fff0,0xffff0000ffaa0000,0xcccc8888ffffaaaa,0xccccccccccccffff,0xffeeffeeff00ff00,0xffffffffffccffcc,0x11001100110011,0xffffeeee00000000,0xffeeffeeaaaaaaaa,0xeeeeee00eeeeee00,0xeeeeffffeeeeeeee,0xeeee0000eeeeeeee,0xeeeeeeee,0xffaa0000ffaaffaa],[0xffaaffaa,0xfffffffffefefefe,0xffff0000,0x3ffff0003ffff,0xfffc0000fffc0000,0xff00ff0fff00ff0f,0x4444555544445555,0xccccfcfcccccfcfc,0xccccddddccccdddd,0xfffffff0fffffff0,0xfcfcccccfcfccccc,0xff00ff00ee00ee,0xfffffffffffcfffc,0xff00ffffff00ff00,0xff00ff00ff00aa,0xffff0000ffff5555],[0xffffeeeeffff0000,0xffaa000000000000,0x3030303,0xaaaaaaaabbbbbbbb,0xfafafffffafafafa,0xaaaa0000ffff0000,0x8888cccc8888cccc,0xfffafafafffafafa,0x33ff33ff33ff33ff,0xf0f0f000f0f0f,0xfa00fa00fa00fa00,0xfffffafafffffafa,0xffaaaaaaffaaaaaa,0x8888888888888888,0xfffcf0f0fffcf0f0,0xfffaaaaafffaaaaa],[0xf030f000f030f000,0xfafafa00fafafa00,0xffcc0000ffcc0000,0xfffcff00fffcff00,0x555055505550555,0xfffcccccfffccccc,0xfffff000fffff,0xf3f3f0f0f3f3f0f0,0xaaaafafaaaaafafa,0xfffafffafffafffa,0xfcccfcccfcccfccc,0xccccc0c0ccccc0c0,0xeeeeffffeeeeffff,0x3000305070507,0x33003355775577,0xfefefefefe00fe00],[0xccddccddffffffff,0xccddccdd00000000,0xccddccddcccccccc,0xfffafffafafafafa,0xffff0000ffaa,0xccccccffffffffff,0xccccccff00000000,0x3333222233333333,0xccccccccdddddddd,0xffff0000ffff0303,0xfffffcfcffffffff,0xccccffff00000000,0xffffff00ffffffff,0xffff0000ffffeeee,0xaa88aa88ffccffcc,0xffffffffffaa0000],[0xffff005500550055,0xffaaffffffaaffaa,0xffff0000ffffffaa,0xaaaaaa00ffffff00,0xfefefefeffffffff,0xaaaaaaaaffffaaaa,0xff000000ff00ff,0xffff0055ffff0055,0xffffffff00550055,0xffaa0000ffaa,0xffffffaaff00ff00,0xffffaaaa,0xaafafafaaafafafa,0xfff0faf0fff0faf0,0xfcf0f0f0fcf0f0f0,0xf0f0f000f0f0f0],[0xff00aa00ff00aa00,0xffffcc00ffffcc00,0xff00cc00ff00cc00,0xcc000000cc000000,0xecececececececec,0xa8a8a8a8a8a8a8a8,0xa0a0a0a0a0a0a0a0,0xfffcf000fffcf000,0xf0fff000f0fff,0xfaf0fa00faf0fa00,0x3333300033333000,0x3333333033333330,0x3333330033333300,0xbabaaaaababaaaaa,0xff30ff00ff30ff00,0x3333003333330033],[0xfffa0000fffa0000,0x55ffff0055ffff,0xff00ffffff00ffff,0xfafafffffafaffff,0xfff0aaa0fff0aaa0,0xfff0ccc0fff0ccc0,0xfaaa0000faaa0000,0xaaafaaafaaafaaaf,0xfff0fffffff0ffff,0x55555500555555,0x3030000030300000,0xaafaaafaaafaaafa,0xccfcccfcccfcccfc,0xf0a0f0a0f0a0f0a0,0x555500005555,0xfffffcfcfffffcfc],[0x333300003333,0x100010f0f0f0f,0x330033ffccffcc,0xfefefef0f0f0f0f0,0x1000103030303,0x5000503070307,0x550055ffaaffaa,0xcccdcccdcfcfcfcf,0xfafafafff0f0f0f0,0xfcfcfcfff0f0f0f0,0xff00ff00fe00fe,0x5555555555005500,0xccff0000ccee0000,0xfcfcfffff0f0f0f0,0xcfcfcccccfcfcfcf,0xffccffccaa88aa88],[0xffffff00aaaaaa00,0x110011ffffffff,0xffeeffeeffee0000,0xffeeffeeffffffff,0xffffeeeeff00ee00,0x33ffffffff,0xfffefffefff0fff0,0xfffffefefffff0f0,0xeeeeee0000000000,0xffff0000eeee,0xffffaaaaffccaa88,0x33557700335577,0xeeeeeeeeeeeeee00,0x3300330033ffff,0xaabbaabb00000000,0xfffefffe00000000],[0x1000100010001,0xffaaffaafca8fca8,0xfcfdfcfdfcfdfcfd,0xffaaffaaffaacc88,0xffffffaacccccc88,0x55005533773377,0xffffffeecccccccc,0x55ffffffff,0x11001133333333,0xfffa0000f0f00000,0xfffffffafffff0f0,0xfffaf0f0f0f0f0f0,0x5500550055,0xffeeffeeffeecccc,0x5500550055ffff,0xffff000000550000],[0xffaaffaaffffffaa,0xff333333ff,0xffffeeeeffcceecc,0xff555555ff,0x3333333333,0xaaaaaaff00000000,0xfcfcfcfcfcfffcff,0xccffccffcceeccee,0xffff00ffffff00aa,0xaaaa0000aaff0000,0xfffefffeaaaaaaaa,0x30003ffffffff,0xaaabaaabaaabaaab,0x3000300000000,0xaaaaaaaaabababab,0xf0f0fffff0f0fcfc],[0xaaaaaaffaaffaaff,0xff00ff000000ff,0xffffffffffffff00,0xffff1111ffff1111,0xffffffff11111111,0xffff0033ffff0033,0xffffffff00330033,0xffffaaaaffaaaaaa,0xffffff00ffaaff00]]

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
def s0_d_3 : List (List Nat) := decSt W_tab 362 [0x60281]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 4 := lowSearchA s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 795741901218843403
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[],[0,1,3],[2,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [1,2,8]
def s1_QM : List Nat := [4,16,32,64,128]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := decSt W_tab 362 [0x60281]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 4 := lowSearchA s1_B s1_l_3 (by decide +kernel)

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
def s2_d_3 : List (List Nat) := decSt W_tab 362 [0x60281]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 4 := lowSearchA s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 9870633622228928763
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SlicePropA s3_R s3_T (6148914691236517205,4,[2,1,3]) := mkSliceA (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SlicePropA s3_R s3_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceDA := [(6148914691236517205,4,[2,1,3]),(1085102592571150095,4,[0,1,3])]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[]],[0,1,3,4,5,6,7,11,15],[2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [1,2,8,16,32,64,128,2048,32768]
def s3_QM : List Nat := [4,256,512,1024,4096,8192,16384]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 2 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3,4]]
def s3_d_4 : List (List Nat) := decSt W_tab 362 [0x62fe989d,0xb5562c1,0x87f8a72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 3 = s3_d_4.length := by decide +kernel
def s3_d_5 : List (List Nat) := decSt W_tab 362 [0xb556421]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelNA s3_T 5 s3_d_5 := levelStepA_fast (nl := 3) (nx := s3_x_4) (decHints s3_P 8 [0x41308800]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 6 := lowSearchA s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 772942080207620794
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SlicePropA s4_R s4_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SlicePropA s4_R s4_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceDA := [(3689348814741910323,4,[0,2,3]),(17361641481138401520,4,[0,1,3])]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[]],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16,32,128,512,2048]
def s4_QM : List Nat := [1,4,64,256,1024,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 2 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4,5]]
def s4_d_4 : List (List Nat) := decSt W_tab 362 [0xb557c2b,0x3b68c457,0xb55642f,0x87f8a72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 4 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := decSt W_tab 362 [0xb556421]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelNA s4_T 5 s4_d_5 := levelStepA_fast (nl := 4) (nx := s4_x_4) (decHints s4_P 8 [0x58041302]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 6 := lowSearchA s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 9996454856698268346
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SlicePropA s5_R s5_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SlicePropA s5_R s5_T (17361641481138401520,4,[0,1,3]) := mkSliceA (w := 4) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceDA := [(3689348814741910323,4,[0,2,3]),(17361641481138401520,4,[0,1,3])]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[[]],[1,3,4,5,7,9,11,15],[0,2,6,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16,32,128,512,2048,32768]
def s5_QM : List Nat := [1,4,64,256,1024,4096,8192,16384]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 2 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_4 : List (List Nat) := decSt W_tab 362 [0xb55642f,0x87f8a72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelNA s5_T 4 s5_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 3) rfl rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 2 = s5_d_4.length := by decide +kernel
def s5_d_5 : List (List Nat) := decSt W_tab 362 [0xb556421]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelNA s5_T 5 s5_d_5 := levelStepA_fast (nl := 2) (nx := s5_x_4) (decHints s5_P 8 [0x38088000]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 6 := lowSearchA s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 1080317444951510782
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SlicePropA s6_R s6_T (6148914691236517205,4,[1,2,3]) := mkSliceA (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceDA := [(6148914691236517205,4,[1,2,3])]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s6_QM : List Nat := [1,256,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 1 63 10 6 64 18300341342965825 1152921504606846975 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4 : List (List Nat) := decSt W_tab 362 [0xb556421]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelNA s6_T 4 s6_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 1 [0]) s6_cfg (LevelNA_nil s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 5 := lowSearchA s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 9870352142957185274
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceDA := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s7_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := decSt W_tab 362 [0x87f8a72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelNA s7_T 3 s7_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 1 = s7_d_3.length := by decide +kernel
def s7_d_4 : List (List Nat) := decSt W_tab 362 [0xb556421]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 1) (nx := s7_x_3) (decHints s7_P 1 [0]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 5 := lowSearchA s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 9870478586794408954
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (1229782938247303441,4,[2,3,4]) := mkSliceA (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SlicePropA s8_R s8_T (18374966859414961920,6,[0,1,2,4]) := mkSliceA (w := 8) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SlicePropA s8_R s8_T (217020518514230019,4,[0,3,4]) := mkSliceA (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SlicePropA s8_R s8_T (6148914691236517205,6,[2,1,3,4]) := mkSliceA (w := 0) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SlicePropA s8_R s8_T (6124988953138320640,4,[2,1,4]) := mkSliceA (w := 8) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SlicePropA s8_R s8_T (1085102592571150095,6,[0,1,3,4]) := mkSliceA (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_6 : SlicePropA s8_R s8_T (3689348814741910323,5,[0,2,3,4]) := mkSliceA (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_7 : SlicePropA s8_R s8_T (1080880403494997760,4,[0,1,4]) := mkSliceA (w := 8) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_8 : SlicePropA s8_R s8_T (18446462603027742720,5,[0,1,2,3]) := mkSliceA (w := 16) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceDA := [(1229782938247303441,4,[2,3,4]),(18374966859414961920,6,[0,1,2,4]),(217020518514230019,4,[0,3,4]),(6148914691236517205,6,[2,1,3,4]),(6124988953138320640,4,[2,1,4]),(1085102592571150095,6,[0,1,3,4]),(3689348814741910323,5,[0,2,3,4]),(1080880403494997760,4,[0,1,4]),(18446462603027742720,5,[0,1,2,3])]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_8
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(3,[(1,1,0)]),(3,[(1,1,3)]),(5,[]),(5,[(2,0,0)]),(3,[(2,0,0)]),(3,[(2,3,0)]),(6,[]),(1,[(2,1,0)]),(7,[]),(1,[(2,3,0)]),(1,[(1,2,3)]),(8,[]),(5,[(2,3,0)])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[]],[1,3,4,6,8,9,11,13,14,17,20,21,22,27,31],[0,2,10,16,18,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,64,256,512,2048,8192,16384,131072,1048576,2097152,4194304,134217728,2147483648]
def s8_QM : List Nat := [1,4,1024,65536,262144,16777216,33554432,67108864,268435456,536870912,1073741824]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 18 2047 15 11 2048 (ofL [36046397799139329,1126449931223104,17188261890]) (ofL [1152921504606846975,1152921504606846975,35184372088831]) s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,3,0,4,7,11,16,2,13,12,14,15,18,19,10,21],[20,22,28,29,9,23,24,25,27,31,26,30,32,34,36,39],[50,51,57,63,64,65,66,67,68,78,79,17,8,33,35,37],[40,41,44,46,47,48,52,53,54,55,56,58,69,77,80,82],[38,43,45,59,60,61,62,71,72,73,74,75,76,81,83,6],[42,49,70,84,85,86,87,89,95,96,97,98,101,102,103,104],[105,108,109,113,114,115,116,117,118,119,120,121,5,88,90,91],[92,93,94,99,100,106,107,110,111,112,122,123,124,125,126,127],[128]]
def s8_d_3 : List (List Nat) := decSt W_tab 362 [0x88032fc,0x156254aa6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelNA s8_T 3 s8_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 2 = s8_d_3.length := by decide +kernel
def s8_d_4 : List (List Nat) := decSt W_tab 362 [0x5d8ee390,0xb90778f,0x8da2425c,0x5d54fa88,0x5d54e860,0x5e40db01,0xc045a11dc,0x5d558ecf,0x5e40d9a1,0x5d558f02,0x5e40d9d4,0x5d513d15,0x87de114,0xb54c776]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 4 [0x849849]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 14 = s8_d_4.length := by decide +kernel
def s8_d_5 : List (List Nat) := decSt W_tab 362 [0x1409a56b74,0x105941135f,0x16335922f5,0x31fb413c559,0x105bceef9d,0x105b92f348,0x1058bf1abe,0x14095f6f18,0x14092180d0,0x14584d2bca,0x1058bd28bb,0x14037a5b98,0x1003ea5889,0x7ff7aa1e0d,0x14095f7098,0x1058bf8fd9,0x1058bf1af3,0x16cc08c8e5,0x1409a57eef,0x100741a363,0x1006beb19f,0x10bbb3d867,0x148b385613,0x148b3854a5,0x14092372ec,0xc7f573fbfb,0x145b24f60c,0x105d8cd899,0xc7f5b1fa07,0xc7f5b1f899,0xc7f573fc3e,0x105b92f3a4,0x105b950695,0x105b9306c3,0x1006bfaac2,0x83fa0fefb8,0x16a98aeb1c3e,0x83fa0dfdf8,0x5d54e6bc,0x105b910137,0x1006bda536,0x1003e9e642,0x1003ea296c,0xc045a25dd,0x1409258610,0x14093d7ef7,0x140669a67a,0x1006d9a36b,0x140395e786,0x100405e477,0xc0475c3b5,0x1006bfaaf7,0x14092573e8,0x140a116689,0x1409261a57,0x140a116529,0x1409261a8a,0x140a11655c,0x140921c89d,0x1006bded11,0x1400ba0f8e,0x10012a0c7f,0xc0199ebbd,0x1006bda56b,0x8022de6b5,0x1003e9e677,0x1006beaecb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelNA s8_T 5 s8_d_5 := levelStepA_fast (nl := 14) (nx := s8_x_4) (decHints s8_P 32 [0x88b986b7900b498888e9888885924949,0x5988880b8879]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 67 = s8_d_5.length := by decide +kernel
def s8_d_6 : List (List Nat) := decSt W_tab 362 [0x1c5565b8c029,0x172180c34189,0x1c551c32c467,0x1c511ca2c142,0x16a9bafe6ca3,0x1c5502fc26c5,0x1c5540f71ecb,0x10f76582f4e45,0x1c5724785059,0x1c5620568af9,0x1721d2a2c711,0x1c5540f6c181,0x1c54eef53e38,0x1cc4e2b59392,0x171d81113ef3,0x1c5565f2bcfd,0x14095fcc2f,0xcb9dc47b56c5,0x1c554286ad01,0x1c5541ceb711,0x48175d852dfc5,0x1c554404981d,0x105bcef0fd,0x14095f6ee5,0x1c5540f4c200,0x1409237290,0x14584f1d8a,0x1c5540f4c19b,0x1058bf1a7b,0x87c5308dbe5b,0x87c182fce329,0x1c57bd27f649,0x87c5308d6111,0x87c5308b613f,0x87c52db788c2,0x1721946e2e21,0x1c5502c229ff,0x1c6cec555032,0x16c58ab0fb93,0xcb9dc441b5db,0x16a98b6f069f,0x5b2c470c3189b,0x10f7657f5ad5b,0x140925cf69,0x14092572cf,0x1409a56b23,0x1c54ef7736b7,0x1007418f97,0x172180a18307,0x1c50eceb5d6e,0x16a98b4708cf,0xcb9a16b0daa9,0x1c57c2cfa719,0xcb9dc44159ff,0xcb9dc4415891,0xcb9dc43f58bf,0xcb9dc16b8042,0x10f72aa64d229,0x1c56560f9ab1,0x10f7657f5517f,0x10f7657f55011,0x10f76551f77c2,0x1f7899dd7f11,0x1ebcae6cef21,0x1d0cddaba461,0x1d0cdde7a119,0x148b385605,0x1c5543ca9b57,0x1c5543ca99e9,0x1c5543c89a17,0x1c54eef53e16,0x172180a14203,0x487198c2cb849,0x172180a2b039,0x37d5e9f012ee9,0x11ac16dad7b69,0xc7f5b1f9f9,0x105b94f437,0x172180a14205,0x105b94f2c9,0x105b92f2f7,0x172180a14246,0x1006bf96f6,0x14092585dd,0x140923860b,0x14064fad8e,0x1c54eef5519f,0x1006bfaa7f,0x1c54eef53e08,0x1c54eef53df6,0x1c50ec8f709a,0x16a98aeb1bfb,0x1c54eef34c48,0x1409257244,0x1c54eef34c36,0x140921807f,0x14064da802,0x1c54eef34c13,0x1006bda4f3,0x140379e90e,0x1c54ec1f8d1f,0x1003e9e5ff,0x1c50ec8f6c5d,0xc0459c53d,0x1c54eef5b329,0x1c54ef273c79,0x1c55f8c0b549,0x16a98b9104c3,0x16a9d19d2fe3,0x182164a20603,0x1006bf972b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelNA s8_T 6 s8_d_6 := levelStepA_fast (nl := 67) (nx := s8_x_5) (decHints s8_P 299 [0x3e3eb81e172ddb3492232222b083e880,0xb7b0e0b484882a219922f923889933fb,0xb6969850d6980b0b0a812e381bfb4b13,0xb720ab28570d36a2032002b80ba95b17,0xcb1e0298870d03b297a9b76a09b781d8,0x90d2b80d882d39880d0e398900089039,0xd3988b0d0e394bcb0cb0a1d07991d644,0x99921d19801d19f0d3888a03b0d1e392,0xd0d609090b4b9a03e81985b8a019c0d1,0x8ba518a2e1d2982b0be0d01e296b68ab,0x170d6980b0bca0133381bba41db6ac98,0xd8b719f9822d11d802df0d580b80bda6,0x19198dbba45aa42d751d19cbe1d0aba0,0xbea040e098cbda65a951d80bcbca05db,0xbab00d60fb29291babfa647a30d82ba,0x290bab41d0295ab2d50d54a]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_6 : 111 = s8_d_6.length := by decide +kernel
def s8_d_7 : List (List Nat) := decSt W_tab 362 [0x1c54ef173d59,0x1c5540f6c2e1,0x14095f7045,0x87c5308d6271,0x1c5502c229f1,0x1c54eef59b1f,0x140925cf5b,0x1c54eef57ed7,0xcb9dc44159f1,0x10f7657f55171,0x1c5543ca9b49,0x105b94f429,0x140925737f,0x1c54eef53dd5,0x1409257211,0x140923723f,0x14064f99c2,0x1c54eef53dd3,0x1006bf96b3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_7 : LevelNA s8_T 7 s8_d_7 := levelStepA_fast (nl := 111) (nx := s8_x_6) (decHints s8_P 458 [0x4b5b5eb42e188892211b62829b422111,0x235a250d26e1883a4b91ab60a08f9434,0xc0d11188a0d38890d211388870d3860d,0xd68077744db1d9766888a108d0d64656,0x75520aa50075657422521811d7478f0,0x2000c1d800b1d575c0d2008be922531d,0x552ea6558057422218ca00ba7e1d5d1d,0x6888f1d0841d64765aa61660d72d8fa7,0x17a6620d4851d0832d443965c1d617b6,0x32dab08871d41bea0052d5d0d3061d,0x4df0dab00064d3aba93db3f2d0888c2d,0x6e1008833d098803d3000894dab1e087,0x3d21138b6b51d2b340df1d23d1d201d2,0x85752255e4d0d4d54518863d353d40d4,0x2abb92515d58f4d5752893d7213d02d5,0x3d19b3d743d215199b6b10d78b78a2ab,0x99bcb12d709ba79ac92bc98976e488c,0xd3bb1a3fb37e088f3d09b3d753d4b14,0x1bf3d094b3b63d81020d095bab11d09e,0x6f2d6862bca669a1d0645d435d525d18,0x9ab692985d675d665d655d60b1b9b73d,0xb83d5b16291b295b0b21d1b2b69cb4a6,0x34d2914d30d5b2]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_x_7 := toC16 s8_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_7 : 19 = s8_d_7.length := by decide +kernel
def s8_d_8 : List (List Nat) := decSt W_tab 362 [0x1409257371]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelNA s8_T 8 s8_d_8 := levelStepA_fast (nl := 19) (nx := s8_x_7) (decHints s8_P 33 [0x3a10880a4048f9088db4791018eb1db1,0x885a050d488]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 9 := lowSearchA s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 1736164148113840152
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceDA := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [8,16]
def s9_QM : List Nat := [1,2,4,32,64,128]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 0 63 2 6 64 65 4095 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,3,5,1,4,11,8,2,10,12,13,6,7]]
def s9_d_3 : List (List Nat) := decSt W_tab 362 [0x61b58,0x770bf,0x60386,0x60281,0x614ed,0x20f8f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelNA s9_T 3 s9_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 6 = s9_d_3.length := by decide +kernel
def s9_d_4 : List (List Nat) := decSt W_tab 362 [0x87f8b38,0x8a189f9,0x87f8b71,0x5a810f81,0x87f8a75,0x60121,0x87f8a87,0x4014f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 6) (nx := s9_x_3) (decHints s9_P 10 [0x2518816800]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 8 = s9_d_4.length := by decide +kernel
def s9_d_5 : List (List Nat) := decSt W_tab 362 [0x60281]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelNA s9_T 5 s9_d_5 := levelStepA_fast (nl := 8) (nx := s9_x_4) (decHints s9_P 12 [0x88848885b8880]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 6 := lowSearchA s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 110339874523447688
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (1085102592571150095,6,[0,1,3]) := mkSliceA (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceDA := [(1085102592571150095,6,[0,1,3])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,128,256]
def s10_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 1 8191 3 13 8192 67117057 549755813887 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_6 : List (List Nat) := decSt W_tab 362 [0xb556421]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x5fe0]) s10_cfg (LevelNA_nil s10_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 7 := lowSearchA s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 282042230286975978
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (6148914691236517205,6,[1,2,3]) := mkSliceA (w := 0) s11_B s9_B s9_L (by decide +kernel)
def s11_Z : List SliceDA := [(6148914691236517205,6,[1,2,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,64,128,256,512]
def s11_QM : List Nat := [1,4,16,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_6 : List (List Nat) := decSt W_tab 362 [0xb556421]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelNA s11_T 6 s11_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x3fe0]) s11_cfg (LevelNA_nil s11_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 7 := lowSearchA s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 209983536720642794
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceDA := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[],[1]],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,512]
def s12_QM : List Nat := [1,4,16,256,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 0 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,4,1,2]]
def s12_d_4 : List (List Nat) := decSt W_tab 362 [0xb55642f,0xb5362ef,0x87f8a72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 3 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := decSt W_tab 362 [0xb556421]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := levelStepA_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 4 [0x8210]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 6 := lowSearchA s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 3096271989178379
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceDA := [(1085102592571150095,4,[0,1,3])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[0,1,3],[2,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [1,2,8]
def s13_QM : List Nat := [4,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 1 8191 3 13 8192 67117057 549755813887 s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := decSt W_tab 362 [0xb556421]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelNA s13_T 4 s13_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelNA_nil s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 5 := lowSearchA s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 3371832795986602
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (6148914691236517205,7,[2,3,1,4]) := mkSliceA (w := 0) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SlicePropA s14_R s14_T (3689348814741910323,7,[0,2,3,4]) := mkSliceA (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SlicePropA s14_R s14_T (217020518514230019,4,[0,4,3]) := mkSliceA (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SlicePropA s14_R s14_T (1085086035472220160,4,[0,1,3]) := mkSliceA (w := 16) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SlicePropA s14_R s14_T (71777214294589695,6,[0,1,4,2]) := mkSliceA (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SlicePropA s14_R s14_T (1085102592571150095,6,[0,1,4,3]) := mkSliceA (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SlicePropA s14_R s14_T (14757395258967641292,6,[0,2,3,4]) := mkSliceA (w := 2) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SlicePropA s14_R s14_T (71776119077928960,4,[0,1,2]) := mkSliceA (w := 16) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SlicePropA s14_R s14_T (18446462603027742720,5,[0,1,2,3]) := mkSliceA (w := 16) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SlicePropA s14_R s14_T (1229782938247303441,6,[2,3,4]) := mkSliceA (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SlicePropA s14_R s14_T (14355442858917939,4,[0,4,2]) := mkSliceA (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceDA := [(6148914691236517205,7,[2,3,1,4]),(3689348814741910323,7,[0,2,3,4]),(217020518514230019,4,[0,4,3]),(1085086035472220160,4,[0,1,3]),(71777214294589695,6,[0,1,4,2]),(1085102592571150095,6,[0,1,4,3]),(14757395258967641292,6,[0,2,3,4]),(71776119077928960,4,[0,1,2]),(18446462603027742720,5,[0,1,2,3]),(1229782938247303441,6,[2,3,4]),(14355442858917939,4,[0,4,2])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_10
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,2,0),(0,4,3)]),(1,[]),(2,[]),(3,[]),(4,[(1,1,3)]),(0,[(1,2,0),(2,1,0)]),(5,[(2,3,0)]),(6,[(2,2,0)]),(0,[(1,2,0),(2,3,0)]),(6,[(2,3,0)]),(6,[]),(4,[]),(5,[]),(1,[(2,2,0),(2,1,0)]),(0,[(2,1,0),(2,0,0)]),(7,[]),(0,[(2,1,0),(2,3,0)]),(8,[]),(1,[(2,2,0),(2,3,0)]),(0,[(2,3,0),(1,4,2)]),(1,[(2,3,0)]),(9,[]),(0,[(1,0,1)]),(0,[]),(1,[(1,1,2)]),(0,[(1,0,3)]),(1,[(1,1,3)]),(10,[]),(0,[(2,1,0)]),(1,[(2,2,0)]),(0,[(2,3,0)])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[[2],[]],[1,5,7,11,12,14,16,19],[0,4,6,8,10,18,20,21,23,24,25,27,30])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,32,128,2048,4096,16384,65536,524288]
def s14_QM : List Nat := [1,16,64,256,1024,262144,1048576,2097152,8388608,16777216,33554432,134217728,1073741824]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 31 8191 8 13 8192 (ofL [4504149450301441,2147745824]) (ofL [1152921504606846975,17592186044415]) s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[12,11,15,17,3,1,23,10,30,21,20,28,6,9,22,4],[38,27,2,37,39,13,40,42,29,0,31,5,8,14,16,41],[43,24,47,25,49,33,7,18,19,44,45,46,26,48,50,34]]
def s14_d_5 : List (List Nat) := decSt W_tab 362 [0x1647240f37,0x15703dcda6,0x28041db315,0x1649f7e7a0,0x8022de6b5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelNA s14_T 5 s14_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelNA_nil s14_T 4) rfl rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 5 = s14_d_5.length := by decide +kernel
def s14_d_6 : List (List Nat) := decSt W_tab 362 [0x140a2566db,0x141a1c847e,0x101a8c816f,0x1d313164f5d7,0x1d24db0bb6c1,0x1c54eef53e1a,0xc5f260372893,0x140379e90e,0xc0459c53d,0x1006f193f7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelNA s14_T 6 s14_d_6 := levelStepA_fast (nl := 5) (nx := s14_x_5) (decHints s14_P 62 [0xb583b489882b5b9884b9a90b1a2a881a,0x1b10d96b498b41b3b58147c979894b45,0x2487b7245959e90b6a3189822e9d9]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 10 = s14_d_6.length := by decide +kernel
def s14_d_7 : List (List Nat) := decSt W_tab 362 [0x1409337417,0x1cd0e43b7671,0x10f7657f55171,0x14064f99c2,0x1c54eef53dd3,0x1006bf96b3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelNA s14_T 7 s14_d_7 := levelStepA_fast (nl := 10) (nx := s14_x_6) (decHints s14_P 151 [0x98a4f9797700191947977a1e71e06e19,0xd100b3b320d42000cb710d75106980e6,0xb6e1332086b3131002753532036ba830,0xd490b99393b6124920b99bb0bab22e8e,0x23431b33b24309db214077355b6ca250,0xb4db20940edb234360d1b3bb32429bb3,0xca2c942929095b63aa4bb3b28af]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_x_7 := toC16 s14_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_7 : 6 = s14_d_7.length := by decide +kernel
def s14_d_8 : List (List Nat) := decSt W_tab 362 [0x1409257371]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8 : LevelNA s14_T 8 s14_d_8 := levelStepA_fast (nl := 6) (nx := s14_x_7) (decHints s14_P 27 [0x170d05566da1c908905552a55b9556e6,0x88e9]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 9 := lowSearchA s14_B s14_l_8 (by decide +kernel)

def s15_T : Nat := 9839107943793657995
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s15_B s2_B s2_L (by decide +kernel)
def s15_Z : List SliceDA := [(1085102592571150095,4,[0,1,3])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[],[0,1,3,7,11,15],[2,4,5,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [1,2,8,128,2048,32768]
def s15_QM : List Nat := [4,16,32,64,256,512,1024,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 1 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := decSt W_tab 362 [0xb556421]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelNA s15_T 4 s15_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelNA_nil s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 5 := lowSearchA s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 9839233421263239850
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (1085086035472220160,4,[0,1,3]) := mkSliceA (w := 16) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SlicePropA s16_R s16_T (14355442858917939,4,[0,4,2]) := mkSliceA (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SlicePropA s16_R s16_T (71776119077928960,4,[0,1,2]) := mkSliceA (w := 16) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SlicePropA s16_R s16_T (1085102592571150095,6,[0,1,4,3]) := mkSliceA (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SlicePropA s16_R s16_T (71777214294589695,6,[0,1,4,2]) := mkSliceA (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SlicePropA s16_R s16_T (1229782938247303441,6,[2,3,4]) := mkSliceA (w := 0) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SlicePropA s16_R s16_T (18446462603027742720,5,[0,1,2,3]) := mkSliceA (w := 16) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SlicePropA s16_R s16_T (3689348814741910323,7,[0,2,3,4]) := mkSliceA (w := 0) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SlicePropA s16_R s16_T (18374966859414961920,5,[0,1,2,4]) := mkSliceA (w := 8) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SlicePropA s16_R s16_T (217020518514230019,4,[0,4,3]) := mkSliceA (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SlicePropA s16_R s16_T (17361641481138401520,5,[0,1,3,4]) := mkSliceA (w := 4) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SlicePropA s16_R s16_T (6148914691236517205,7,[2,3,1,4]) := mkSliceA (w := 0) s16_B s10_B s10_L (by decide +kernel)
def s16_Z : List SliceDA := [(1085086035472220160,4,[0,1,3]),(14355442858917939,4,[0,4,2]),(71776119077928960,4,[0,1,2]),(1085102592571150095,6,[0,1,4,3]),(71777214294589695,6,[0,1,4,2]),(1229782938247303441,6,[2,3,4]),(18446462603027742720,5,[0,1,2,3]),(3689348814741910323,7,[0,2,3,4]),(18374966859414961920,5,[0,1,2,4]),(217020518514230019,4,[0,4,3]),(17361641481138401520,5,[0,1,3,4]),(6148914691236517205,7,[2,3,1,4])]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_11
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(0,0,2),(1,3,1)]),(6,[]),(7,[(2,2,0),(2,1,0)]),(5,[(2,2,0)]),(5,[]),(7,[]),(8,[]),(9,[]),(5,[(0,0,1),(1,0,1)]),(10,[]),(5,[(1,1,2),(0,0,3)]),(11,[(2,3,0)]),(5,[(2,1,0),(2,0,0)]),(7,[(2,2,0),(2,3,0)]),(5,[(2,1,0),(2,2,0)]),(3,[(2,0,0)]),(4,[(2,0,0)]),(3,[(2,3,0)]),(5,[(0,0,2)]),(5,[(1,0,2),(0,1,3)]),(5,[(2,1,0)]),(5,[(1,0,2)]),(7,[(1,2,3)]),(11,[(2,1,0),(2,3,0)]),(11,[(1,0,1)]),(11,[]),(5,[(1,0,1)]),(11,[(1,0,3)]),(5,[(0,0,1)]),(11,[(1,2,1),(1,1,3)]),(5,[(1,1,2)]),(11,[(0,1,3),(1,4,0)]),(11,[(1,1,3),(0,0,4)]),(4,[(2,3,0)]),(11,[(2,1,0),(2,0,0)])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[[],[2]],[1,5,7,9,12,13,14,16,17,19,23,27,31],[0,4,6,8,10,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,32,128,512,4096,8192,16384,65536,131072,524288,8388608,134217728,2147483648]
def s16_QM : List Nat := [1,16,64,256,1024,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 40 32767 13 15 32768 (ofL [35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,32767]) s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[6,3,0,8,2,4,11,12,10,14,9,25,1,30,16,23],[22,31,20,33,26,13,21,5,43,44,40,41,46,48,18,29],[47,7,63,66,80,106,45,15,51,55,57,73,77,97,122,123],[56,49,54,62,74,82,95,100,105,108,111,124,126,128,138,139],[42,50,61,67,68,69,75,76,78,79,83,88,93,94,96,101],[110,112,117,119,125,129,137,140,141,142,28,143,145,147,32,153],[52,58,17,59,19,64,70,71,72,81,84,85,89,90,91,92],[98,99,102,103,104,109,118,116,120,127,130,134,136,144,146,148],[149,173,38,39,53,163,87,202,199,210,211,113,221,107,227,231],[121,234,237,235,131,132,133,246,217,252,176,179,180,228,229,236],[60,65,86,201,218,220,114,226,27,115,212,213,242,248,255,253],[257,259,254,135,152,155,160,161,162,169,172,174,175,177,178,181],[183,37,189,192,193,195,200,205,214,215,225,230,232,233,240,251],[263,264,203,223,261,299,277,312,308,363,364,150,151,154,157,158],[393,166,401,168,171,182,184,187,188,190,191,198,194,208,209,216],[219,222,238,239,241,245,247,249,250,256,258,265,266,24,274,276],[278,280,286,287,291,293,292,294,34,35,311,310,318,320,319,321],[329,332,335,336,339,306,275,367,370,375,379,383,390,36,164,165],[170,396,398,399,400,418,185,186,406,419,421,425,428,196,197,420],[422,432,435,436,424,204,206,441,443,452,410,427,448,454,455,444],[449,224,457,458,411,412,429,460,461,465,472,414,434,470,473,474],[466,471,475,476,243,244,480,484,323,416,485,260,297,262,496,417],[486,300,488,499,324,326,489,500,267,268,298,269,503,270,490,271],[272,273,159,167]]
def s16_d_3 : List (List Nat) := decSt W_tab 362 [0xf32eb4d6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelNA s16_T 3 s16_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelNA_nil s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_3 : 1 = s16_d_3.length := by decide +kernel
def s16_d_4 : List (List Nat) := decSt W_tab 362 [0xf494a1f9,0x10331ffd,0x1477696aae,0xf2b2e7b,0xf2b2d0d,0xe273c43,0x9ead53a2,0x5ef0d022,0xc43df36]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelNA s16_T 4 s16_d_4 := levelStepA_fast (nl := 1) (nx := s16_x_3) (decHints s16_P 2 [0x2a2a]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 9 = s16_d_4.length := by decide +kernel
def s16_d_5 : List (List Nat) := decSt W_tab 362 [0x14626a9165,0x14f03acf95,0x148b3454ee,0x14584f1dfd,0x1543550128b,0x10590b3b0f,0x1138210733,0x157e8fa3dc9,0x15fdee0ef9,0xec5fca0f63,0x1652f3686d,0x54b719bd2b,0x93ff919789,0x1c54eef53e7e,0x34fabc213b3,0x1170adef53,0x101abc7f20,0x1477c3655e,0x1406a99549,0xbbee7e7085,0x149d315a59,0x1460caa78f,0x1575e37eda,0x8d68c3da73,0x1583dc79a4d,0x1461ce99ed,0xf2b2e6d,0x157e8ca4077,0x157e8ca3f09,0x157e88842ea,0x1409257311,0x165b3cf461,0x15737ba1a5,0x149c7d643f,0x149c7d62d1,0x1477696ad1,0x1477697e16,0x8c6a49d9af,0x14611ca26a,0x147767788a,0x8c6a47d423,0x1478a35a39,0xabf2daa58d,0x14ee8ae735,0xdff2d60e62,0xdff2d632fb,0x1409257312,0x11c2ad731b,0x15bd179ae5,0x148c384805,0x93fe57a8c3,0x93fe57a755,0xbff927ceb5,0x14064fae01,0x153e350a28f,0x14ee2ceb1a,0x14064da875,0x153e34e9d03,0xc045a67db,0x156db3f2a3,0x156db3f135,0x10070bb755,0x10070c4ec0,0x12614ea136,0xc6fcc1794,0xc6fffd7ee,0x10070bb7a8,0x156d69f5c5,0x14be199ff6,0x10be899ce7,0x1409a76b16,0x14be179a6a,0x10be87975b,0x14064fae27,0x1409260f0b,0x160071ebcf,0x14064f14d6,0x14064e62aa,0x1006be5f9b,0x14064da89b,0x160071ea61,0x140379e9a7,0x829c3bc65,0x140681aad2,0xc4b25e5dd,0x1409259781,0x1006f1a814,0x1006f29553,0x10082b9697,0x1409259750,0x140926738e,0x140757c820,0x1007c7c511,0x140926ee94,0x16fc1826aa,0x140ac15baa,0x1400fc0bf2,0xc01dbe821,0x41ee457b5,0x144a2a0b36,0x6bf73e3345,0x1406822030,0xc4bafd46a,0xc4bcbdcc9,0x140a136838,0x1006f2c55f,0x1006f21d72,0x11576b2ca0,0x11573bb819,0x1006f25009,0x1006bf1605]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelNA s16_T 5 s16_d_5 := levelStepA_fast (nl := 9) (nx := s16_x_4) (decHints s16_P 32 [0x20b1a1b0a80a2880a283a3a0b2a3a82a,0xe88a849ab80a80a24a]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 111 = s16_d_5.length := by decide +kernel
def s16_d_6 : List (List Nat) := decSt W_tab 362 [0xd1457dc6dffd,0x1d24f1aa7a01,0x1cd13365208a,0xc6125cb74113,0x1d0cf44a67a1,0x14ee66e92d,0x1cc8e24596b6,0x1cc54b53da9a,0x171de9af85fb,0x20887c1e4f51,0x4d0992cafa6f3,0xd14254e11ef9,0x1da0caa63c02,0x1c54eef53edc,0x1e00c0268582,0x18595e8230e3,0x1c5738433b31,0x1cc4dfdfe2de,0x43e4980dbcbd,0x1c54ec1f8d32,0x16a98aeb3405,0x1cc4dfdfc5ab,0xb4f838e4593d,0x1c5540f6e63b,0x171d81433c37,0x482423e6cc23,0x1aed16542a33,0x88911a3dfea1,0x20987a5e5b91,0x87c52ae1d80e,0x6000d5d0fb,0x1409267637,0x1e64f066b4019,0x14a4f8ed69,0x76c77ac45503,0x1439b8cb3d,0xd1476f31aaa9,0x10f7668ea629a,0xd1851c1005e3,0x1f18a45d3591,0x14da3879f1793,0x16554547f1,0x1e50b766c2c2,0x18a955c26e23,0x1c6ce97f9f7e,0x76c706d4b65d,0x1c54ec1f8d3c,0x16a98aeb4229,0x3895d4c5137d,0x1c5502c24d4b,0x16c58ae2f8d7,0x16c587db2ee8,0x188559b25293,0x14611ce34b,0x1d24db0bf663,0x1cd0e1bf97d6,0x1c54ef4f392e,0xc5f2609123a7,0x1d0cddabe403,0x14ee2d2bfb,0x1c51585d7cde,0x1409a7abf7,0x1c516bcc9456,0x1c516bcc7723,0x1482b6f356,0xc8396cf85,0x14092596cb,0x1006f193f7,0xcc69adf1f621,0x209c79ee5ea1,0xcb962ae9c12a,0xcb9dbe95cf8e,0x1461d099d1,0x1c57fb5c8f39,0x1c54eef53e9f,0x18b154e27443,0x1a092f437ba3,0x157e8ca4069,0x1e64ed659e13f,0x1e64ed659dfd1,0x1cd177936731,0x149c7d6431,0x14611ca3b7,0x14611ca249,0x1477696a4a,0x8c6a49c5e3,0x16a9fedaca2f,0x1c54ef47397a,0x16a9fed8c4a3,0xd1457d8ce337,0xd1457d8ce1c9,0x1f84988d8841,0x1f9c95ed9aa1,0x1d99616404b1,0x1d24db0bb6cf,0x1d24db0bb561,0x1d24d835dd12,0x1c54eef53ea1,0x13cad62b219b3,0x41bb0fa8aefbf,0x41bb0fa8aee51,0x1cd0e165b08e,0x1c54eef551e6,0xc5f260373c5f,0x1cd0e43b7532,0x1cd0e163ab02,0x1c54eef34c5a,0xc5f2603536d3,0x1cd0de8fec0e,0xc5ee5dd1571d,0x1c54eef6c851,0x1c54f02f2e09,0x16a98aeb7d8d,0x1cd0e43b99cb,0xc5f2606925d7,0x634ca34207a53,0x1c54eef53ee4,0x1ec4aab71b92,0x191d4912c6f3,0xd146d955dd21,0x1f309ee76e42,0x19893d4319a3,0x1d0cddf5a055,0x1d24db0bb6c1,0x1d0cddaba46f,0x1d0cddaba301,0x11ac118d81df3,0x93fe57a8b5,0x14ee2cec67,0x14ee2ceaf9,0x14064f9a35,0x153e3508ec3,0x156db3f295,0x10f76583f4d73,0x10f76583f4c05,0x1c5158039596,0x16a9f65f40f7,0x1c54ef4139ce,0x10070b92ae,0x1c515801900a,0x16a9f65d3b6b,0x11961917346d,0x16a9f6912bd1,0x10070bb747,0x156d6b2ae5,0xd1452667a783,0xd1452667a615,0x1409a76c63,0x1409a76af5,0x14be198c2a,0x10be89891b,0xd145230fe8ae,0x10f76551f8b8e,0x10f72558f887f,0x1c54eef551cf,0x10f7657f55032,0x10f7657f55095,0x1409257295,0xd145230de322,0x10f76551d8602,0x10f72558d82f3,0x1c54eef34c43,0x10f765249c70e,0x14064f9a5b,0x1c54eef5ebb9,0x1c54efd1332d,0x1409260efd,0x160071ebc1,0x1c54eef55207,0x1c50ecab8886,0x16a98b071635,0x1c50ecab6b53,0x1c50ecab6b3d,0x140395e786,0x1c50ecab6ad5,0xc0475c3b5,0x1c54ef274ee3,0x14092596d9,0x1c55f8c0b557,0x1006f1a7c3,0x16a98b0717f0,0x182164a219cf,0x1409262e44,0x1c54eef37bcf,0x1c57493a4c62,0x1c54ef273b3a,0x1c54eef37abc,0x14064dd6ac,0x1c54eef37abd,0x1006bdd39d,0x1c54eef34c7b,0x1c50e9cfb08e,0x16a9882b3e3d,0x1c50e9cf935b,0x1c50e9cf9345,0x1400ba0f8e,0x1c50e9cf92dd,0xc0199ebbd,0x1c55f8c0b3e9,0x16a9882b3ff8,0x182164a01443,0x1c54ec1f8d87,0x10fe271ae495,0x1c50eec54382,0x1c540cc19d52,0x10fe26f19a77,0x1c4cea638e3d,0x1c4cea638e1c,0x1c4cea638dd5,0x8022de6b5,0x1c50ed355962,0x1c5133418482,0x1406819706,0x1dc8c6465aa2,0x10ff1192115d,0x11621ec70c9d,0xc4b09e765,0x22478039dd5dd,0x1c54ef27b06d,0x1c54ef27c441,0x140925972c,0x1c54f0ab4a9b,0x1c563f70facb,0x16a9d24126eb,0x1006f2094d,0x16a9d19d3034,0x1006f19448,0x1006f21d21,0x16abf6592bf7,0x188559e44fd7,0x16a9d19b6ccd,0x16a98c9af637,0x16ab8d88e7ab,0x10082b82cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelNA s16_T 6 s16_d_6 := levelStepA_fast (nl := 111) (nx := s16_x_5) (decHints s16_P 708 [0xb1a1b81d80a73df93b23a3b1e255212a,0x2830b304283428382b152200083b2a10,0xa91d67790d90d0b77d988a7874968a04,0x9790dc5d6195a0b300d4991d800d677f,0xd129a0d3010d49495a0d677f9d5d686f,0x220d782220d77bb2277d96980d030810,0x979a804777b07778293d773b2777f908,0x3420b303b3d6abb049eb4eb4b3d9aeb4,0xa1dd9d987d22e878224233030030420b,0xb1d7b22888ba297d2d3d228a20ba1d88,0xa04d222f3d287dd3d97d497c1de3d8a9,0xd78f1d5b8b14bb1d0ebb2e1d2830d22b,0xab20db0d196b198812d78b14bc1dd902,0x40dd0d21b40d190daa222d0d891bf1d1,0xd24da9e930d2abf3d77a9a9ca49702d7,0xb1812d4b88f1da7d7b2428be1d5749c0,0x949e9e9152022d8e5d2202434d2814d5,0xb1b7ddbf9a922aad854dba244d222024,0xd174ddb0a6862d70b1f5d7f98842ddb0,0xba42006d84d21b52d121a2284d891b42,0x95b852d72de9f0df5d94db7d042894d,0xda246b50dc4d49c4d777927777979b4d,0x49bb495dd06b01901d22772d2e2eae5d,0x26d782d7811d3bab116d3bfafac7d7b0,0xbd4d1200d004891b11d84644821d7ab1,0xb70956d46df7de7dd7d3393b11d39421,0x6d76d09bad8a2d6b21df4d8a2d66dab0,0x3b18d006208de7d86b40b4b36dab49a8,0xfb4693931dc3d860da3d893b1b9b0619,0x6d41d3370d96d1b028d72d833c2d360d,0x8d8d2d38da4d2941d2b31db6d30315da,0x4d39c6d0e49829d2d09f6db4d888c6d4,0xe2d58d3009d6d49730b309845d39409c,0xb361dfb43496ae2d4961da3d8949745d,0x49eb403d46a39eb60d4289f2db3d71dc,0x31d0433d413d423d13d471d3970d001d,0xd3303d17d8307dda8368d55d1e301bbb,0x4865d043d80d13d78d333423310d355,0x2b33da8d33398d75d3388d65d342741d,0x42cad51d1043d385d338]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 234 = s16_d_6.length := by decide +kernel
def s16_d_7 : List (List Nat) := decSt W_tab 362 [0x1cd0fada39b1,0x1c554140bed5,0x283d58f889c3c5,0x1fac942da6e1,0x28108f0e50df59,0x1c5620568af9,0x48175d818e2f1,0x283d58f69ddead,0x127ebc7e8ca5e21,0x1c74eb755652,0x1c54eef53de6,0x28108ddcef9232,0x1cc4e2b59392,0x28108ddcef9233,0x171d81113ef3,0xbffd529d336c71,0x87c52db788c2,0x87c12e2785b3,0x1c54eef53ee9,0x1c98e7d76ec9,0xd14555f70d79,0x1d30d9bbbff1,0x1c5658e37319,0x65c61e204a771,0x28703b6564d84d,0x127ebc7aa95c531,0x1c98e78571e2,0x1c54eef53df0,0x281035e68f4ed2,0x1c6cec555032,0x281035e68f4ed3,0x16c58ab0fb93,0x1c54ef477a5b,0x1cd0e43bb613,0x1c54ef417aaf,0x10f7657f59113,0x1c54ef4f38e6,0x1406a994d6,0x1c54ef4f38e7,0x10071991c7,0x11fed9379af6771,0xcb99c2277a6d,0xcb9dc16b8042,0xcb99c1db7d33,0x1c54eef53eeb,0x1c565e8b23e9,0x1c5751b5d6d9,0x1e64ed659e131,0x14611ca3a9,0x1c54ef473ac7,0x1c54ef473959,0x16a9fedab663,0xd1457d8ce329,0x28c032a82bf4c1,0x1d24db0bb6c1,0x41bb0fa8aefb1,0x1cd0e43b767f,0x1cd0e43b7511,0x1cd0e1659cc2,0x1c54eef53e1a,0x28bf62bc157bd3,0xc5f260372893,0x1c56aae2f6e1,0x1c56f73ac9d9,0x1d0cddaba461,0x14ee2cec59,0x10f76583f4d65,0x281091dccb927d,0x1c54ef413b1b,0x1c54ef4139ad,0x28101a523d806a,0x1c51580381ca,0x16a9f65f2d2b,0x10f7657f685b5,0xd1452667a775,0x1409a76c55,0x10f7657f5517f,0x10f7657f55011,0xd145230fd4e2,0x10f76551f77c2,0x10f72558f74b3,0x1c54eef53e03,0x1c54eef5519e,0x14064fad8e,0x1c54eef5519f,0x1006bfaa7f,0x1409257232,0x1c54eef34c12,0x14064da802,0x1c54eef34c13,0x1006bda4f3,0x1c54eef53e3b,0x281019e6c988ae,0x1c50ec8f8a0e,0x16a98aeb17bd,0x1c50ec8f6cdb,0x1c50ec8f6cc5,0x140379e90e,0x1c50ec8f6c5d,0xc0459c53d,0x281019e76f5803,0x1c54eef5b329,0x28101a2d7b8323,0x1c54ef273b17,0x1c54ef273c79,0x14092596cb,0x1c55f8c0b549,0x16a98b9104c3,0x16a9d19d2fe3,0x1006f193f7,0x16a98aeb1978,0x182164a20603,0x1c54eef53dd3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelNA s16_T 7 s16_d_7 := levelStepA_fast (nl := 234) (nx := s16_x_6) (decHints s16_P 2101 [0xa667dd0b7a3a6591596dd161996687a,0xb09665988a9dd179fb04ea8dd10e7959,0xbb09791eb9b191d1b6190bdb1990dfb2,0x92b2b0198a0d8add797900d65195910e,0x12a4b16166b0419c963d8b58b50192b0,0x93959683d689cb6496591e5eb193b00d,0x94a6cb6639065969b1db4b5693d6cdd3,0x9490e3956a1d6581d56187d6b3d39395,0x5a36b0198b0dddd20d39395945b8a393,0xdd3695991d4ead333269ba0dadd3d05b,0x39849444393956198b1d6cb299b0d0be,0x30369590e3d3005944d1d3939594894,0x69590659b1f3d30098b0042369590402,0x49730d61904d7709b970423695900069,0x809f1d6e1d686809eb60edc0d49757b9,0xd619fb195961999602d62ed08d1ed09,0x97097795b9b7ca1b61999fb1912d6193,0x98d0d7777914d6753ed0b70975b17710,0x8615b186166b0419c9ab8b58b56b0195,0xed49db09649649496494954b5654b50b,0x964949649649080969b156495934d64,0x939491e39564965495619e5d6a7d49db,0xdfad36b01832d5ed24d39db6b43b40d3,0xb6ed3309ca40bd2336b3374d0854d022,0x9249777b949742d49701e709b92932d0,0x8ed9999052d2442d49799090e9929999,0xd777fb07794d9ed2e70979cb2988e0d,0xb491b0042c9c90aed049074c9c907b2f,0x394bed4939849e0d1e49394908497497,0x94f0d39394941e394949849b4d390e49,0x34020da3032901d40ba4d394939db7b4,0x43323432334020356d33042330402330,0x9797b19811d201d4ced21e32b050d233,0xb48982d8494394568282d7777b0b7770,0x42332b040204b2b1e00b34421d39db6,0xb9817042336b420302b0659b1da30359,0x7d1b9b95036d598192d815910eb909b9,0x59f4d5717b9074b55b17811b59718d5e,0x818e4d3e83e1a2d8102b02b004dded0,0xa2d11242d730d0b7112d98d992d11870,0x92959b9c2d231d9b1170d760dd91981b,0x709741d8a9a9b918a960d8a9e4da91eb,0x251d4977b9149770d497b2d7b92915d7,0xa4220b41d1c2d42c0d0bdf4d218d1e20,0x1b618b505d62628d2d16126161262662,0xed8186d42cb52dd6d09b1dc6d593aeed,0x2b019598845d0fd835d261e6d1548b5f,0xd8a999992980edb6b0619871d2b092b,0x99955d09998803d1fd9913b3bd2d1bd6,0x8843d2fd9913b3b25d2bd70d49799299,0x61b2b03d1645d4e0d64963981d815815,0xd61962d66b09b18b5194bd093bd5985d,0x61d24250d6b0818c8d6192b13d161931,0x33d1c2d42ca391d690aeadd8d0245bd0,0x9795bab655910ebb0979171b85d3fd2b,0xbb098658bd15b171795b9b786bd4fd17,0x1e584d2b09bb4919591a195fd8e8d717,0xa11f979bd8b51986fd1d5d215551909d,0x7bbdf96e6dabd2e1294d867112f96f9e,0x18829d04abd41008bd0cbd28fd61119d,0xfda9a90ecb29795b79209d9fdd5d1004,0x29859d7097849da9a979195da9a9bbda,0x465481837d7779139d7719dbfd7779cb,0x2b49d84898bf0de8d498a6bd39458956,0xfd22f8d25a7bd26b0cb28dbd279d8989,0xbb490196b0193b2979d222b27d12cbdc,0xfd0666dfd6706699d6b0419c9ab19ebd,0x2e1072d7e1d6711099d64111b860628e,0xc95963d1cd0a9d6110cd7fbd99d600f4,0xfc9171d0b10fe995da91bdfb29fb29c9,0x9d72bdfb2909850fc9d9dc940f8b9d30,0xcb655655a0f806d90fc91f2d0b70f493,0xaad46464b0f5b2cd56a9d69b6cb64946,0x10010441b5bb9d8489439849440d4395,0x9d0f590425bc9d10c0f0440303fad0bb,0x90625b4cd5066065666f0f1b618f9d80,0x3952cde903de92e2be95cd8a9eb293b3,0xb39fb49d8e2be928de926d1e3916d01f,0x7da907d37cd29cb69882b6cd39395393,0x90ad41f30fb21ffb27d1e3696911fe9c,0x69cb69fb41d1e33e69851f888cd33696,0xd4e298a1f889cd29293b16d3b71f3369,0xf7d8f1f2929da2adfb8c1ffb859dfb15,0x3d493949f7d0e493ad49749297b49888,0x996d495ad493949494ad12f3953cd494,0x497b4906d37d1e394966d39493949394,0xd322f49acd7329090b33882b76d39395,0xbcd2e377d52f3042f32fe9d47d333857,0x3b4ad3b82f336b30b353d51d7e3862f8,0xb11ab459b3ad5cd665546569b846b459,0x920d894a2f89498939eb895675d9b659,0x42434cb1e409b76d6cd1f5d89a4d24d8,0x46d2f6c2f6b2f4ad16d585d434d493d4,0x65464646dcd895ad26d164b4da1d6555,0xf6da5d9aa5dfb89ecd4ab96d28d56455,0xbc4d9ad1db5da3dfb89e2fdb9a898a5d,0xd8490dd4568bbb6d9a38db5d5891a5d5,0xb77d0ad0479d401d4eb423d4478d487a,0x3d23d4dcd4eb423d88d4868d4a8d444a,0xd05b3ba6d6a1adabcb45432d6ab0d7bc,0xdf2f3cb6b33cb3b659b132b06b38b02d,0xcd04023030398d40202dd03038b0690d,0x3659b1033303f444d233593593342ab7,0x343f4aa2833f337ad23f0b3313fdbd0b,0xd3073f4089d273d20b3363f453f2e3d0,0xcb222b0919eb1956d017d483f2096b07,0x39ad38ad8b0278d119acdc7d1198b519,0x6b33b3f3dd303a8da3f30e6993f4ba23,0xad068de3f1e3d3f474d2c3f454d236b3,0x4f434f224f4d3d2804f34f3f024dd088,0x74f01dd464f267d54f8cd3da05bd24,0xad20242bcdd7d10464d2083dd040884f,0x9695988d226ad46d19d8d2274d2ba2d,0x4238b0402030303b659b1da30]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 113 = s16_d_7.length := by decide +kernel
def s16_d_8 : List (List Nat) := decSt W_tab 362 [0x1c5540f6c2e1,0x87c5308d6271,0x1c5502c229f1,0x140925b313,0xcb9dc44159f1,0x1c54ef473ab9,0x1cd0e43b7671,0x1c54ef413b0d,0x10f7657f55171,0x140925737f,0x1409257211,0x1c54eef53dd2,0x14064f99c2,0x1c54eef53dd3,0x1006bf96b3]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8 : LevelNA s16_T 8 s16_d_8 := levelStepA_fast (nl := 113) (nx := s16_x_7) (decHints s16_P 574 [0xa8b5d8d193a173d9b14e2981e296e59,0x800dd5d1909d1292959595ae8d4a1988,0x4044a0120210d2292982986e297e5988,0xe0993d020d080d419d229295959a4f05,0x1d8b5795d9b11929d15e83e29591e290,0xd47d1937d1098292997d59daa19b0d7a,0x9829298fbd88804d3e83e290909888c1,0x2ca24e82929595e290909888f1d8a9d0,0x4d9d2098292927d05404cd4aa012014d,0x15b12b9581134d1591b9724d022d0d0d,0x1132d811e5d111204d7b3d5529d11a7d,0x73d9b10b7a64d2581e154d744db95581,0x99a1d2b0999659b110d7a0a1987a2a65,0xd7ae0d198874d65f9d9b132d8115b30d,0xa4d15919b78894d1984d526d150d9962,0x14d2c0d7d3d711b4d15b12798a793a11,0x882d1e1d4d711d7928da2e101d07d1e1,0x9b14a195963d063df8d49b1c963d92d2,0xf9d9b1aa2b0936d09c90e1dc969d495d,0x76d1a2dc9f4d63de0d19866d5404da11,0x6d6bab5b44d4e295e5996d1905d0b2d4,0x290941d4e0988860d8b6d292959596b4,0x815d86ad292959096b9cd6bab5b54d3e,0x500d39394955c6d55815554b55559588,0xab84d5554f1d49ba555c1d4943990d55,0x53953935d4f6d3b15d4960d39e4d5554,0x3b40d39d1d3980d3983d0e39545d5b8d,0x8f2d590882b3b51d3970d395956b21d,0x99bd4c5d236998d45065d21088813d2b,0x2d2f0d222d0802d3389d4e3d220d0696,0x6961d47ad2d2d331d695ad02ad405d09,0x3f3d3b4f69a0d6b36988ad88875d353d,0x3b35d3becd25d3c2d6959c8d8b64debd]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_x_8 := toC16 s16_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_8 : 15 = s16_d_8.length := by decide +kernel
def s16_d_9 : List (List Nat) := decSt W_tab 362 [0x1409257371]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9 : LevelNA s16_T 9 s16_d_9 := levelStepA_fast (nl := 15) (nx := s16_x_8) (decHints s16_P 31 [0x80a0920d0981d099b5910d598b592959,0x88800d8eb91d0990d598cb8888]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 10 := lowSearchA s16_B s16_l_9 (by decide +kernel)

def s17_T : Nat := 9838263999899666683
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOKA s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SlicePropA s17_R s17_T (71777214294589695,6,[0,1,2,4]) := mkSliceA (w := 0) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceDA := [(71777214294589695,6,[0,1,2,4])]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SlicePropA s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : TabsA := (s17_C.map (mkCutA s17_Z),[],[0,3,5,6,15,23],[2,8,13,14,16,21,22])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsPA s17_R s17_T s17_t := mkTabsPA (cutsGoodA s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [1,8,32,64,32768,8388608]
def s17_QM : List Nat := [4,256,8192,16384,65536,2097152,4194304]
def s17_C16 := toC16 s17_t.cuts
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfgA s17_R s17_T s17_E s17_t 1 127 6 7 128 34630287489 4398046511103 s17_PM s17_QM s17_C16 := mkDagCfgA s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_6 : List (List Nat) := decSt W_tab 362 [0x1409257371]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelNA s17_T 6 s17_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s17_P 2 [0xae0]) s17_cfg (LevelNA_nil s17_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowNA s17_R s17_T 7 := lowSearchA s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 12299047933414670062
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOKA s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SlicePropA s18_R s18_T (6148914691236517205,6,[1,2,3,4]) := mkSliceA (w := 0) s18_B s12_B s12_L (by decide +kernel)
def s18_Z : List SliceDA := [(6148914691236517205,6,[1,2,3,4])]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SlicePropA s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : TabsA := (s18_C.map (mkCutA s18_Z),[],[6,9,10,12,18,23],[4,8,16,22,26,28])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsPA s18_R s18_T s18_t := mkTabsPA (cutsGoodA s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [64,512,1024,4096,262144,8388608]
def s18_QM : List Nat := [16,256,65536,4194304,67108864,268435456]
def s18_C16 := toC16 s18_t.cuts
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfgA s18_R s18_T s18_E s18_t 1 63 6 6 64 1090785345 68719476735 s18_PM s18_QM s18_C16 := mkDagCfgA s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_6 : List (List Nat) := decSt W_tab 362 [0x1409257371]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelNA s18_T 6 s18_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x6e0]) s18_cfg (LevelNA_nil s18_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowNA s18_R s18_T 7 := lowSearchA s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 4502422807379694
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOKA s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SlicePropA s19_R s19_T (6148914691236517205,7,[1,2,3,4]) := mkSliceA (w := 0) s19_B s11_B s11_L (by decide +kernel)
def s19_Z : List SliceDA := [(6148914691236517205,7,[1,2,3,4])]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SlicePropA s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : TabsA := (s19_C.map (mkCutA s19_Z),[],[1,2,5,6,9,10,12,15,16,19],[0,4,8,20,23,24,27,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsPA s19_R s19_T s19_t := mkTabsPA (cutsGoodA s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,32,64,512,1024,4096,32768,65536,524288]
def s19_QM : List Nat := [1,16,256,1048576,8388608,16777216,134217728,2147483648]
def s19_C16 := toC16 s19_t.cuts
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfgA s19_R s19_T s19_E s19_t 1 255 10 8 256 (ofL [72340172838076673,4112]) (ofL [1152921504606846975,1048575]) s19_PM s19_QM s19_C16 := mkDagCfgA s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_7 : List (List Nat) := decSt W_tab 362 [0x1409257371]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelNA s19_T 7 s19_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x11fe0]) s19_cfg (LevelNA_nil s19_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowNA s19_R s19_T 8 := lowSearchA s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 9838394837488435194
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOKA s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SlicePropA s20_R s20_T (1085102592571150095,5,[0,1,3,4]) := mkSliceA (w := 0) s20_B s7_B s7_L (by decide +kernel)
def s20_Z : List SliceDA := [(1085102592571150095,5,[0,1,3,4])]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SlicePropA s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : TabsA := (s20_C.map (mkCutA s20_Z),[],[1,4,8,19],[0,2,16,17,22,26])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsPA s20_R s20_T s20_t := mkTabsPA (cutsGoodA s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,16,256,524288]
def s20_QM : List Nat := [1,4,65536,131072,4194304,67108864]
def s20_C16 := toC16 s20_t.cuts
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfgA s20_R s20_T s20_E s20_t 1 63 4 6 64 266305 16777215 s20_PM s20_QM s20_C16 := mkDagCfgA s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_5 : List (List Nat) := decSt W_tab 362 [0x1409257371]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelNA s20_T 5 s20_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s20_P 2 [0]) s20_cfg (LevelNA_nil s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowNA s20_R s20_T 6 := lowSearchA s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 14761674047963856636
def s21_R : List Nat := [0,1,2,3,4,5]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,32,48),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOKA s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SlicePropA s21_R s21_T (6148914691236517205,9,[1,4,2,5,3]) := mkSliceA (w := 0) s21_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SlicePropA s21_R s21_T (3311419785987,6,[0,3,5]) := mkSliceA (w := 0) s21_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SlicePropA s21_R s21_T (3689348814741910323,9,[2,4,0,3,5]) := mkSliceA (w := 0) s21_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SlicePropA s21_R s21_T (1085102592571150095,10,[1,4,0,3,5]) := mkSliceA (w := 0) s21_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SlicePropA s21_R s21_T (56294136361779,7,[2,0,3,5]) := mkSliceA (w := 0) s21_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SlicePropA s21_R s21_T (18446744069414584320,7,[1,4,2,0,3]) := mkSliceA (w := 32) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SlicePropA s21_R s21_T (71777214294589695,9,[1,4,2,5,0]) := mkSliceA (w := 0) s21_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SlicePropA s21_R s21_T (18446462603027742720,7,[1,2,0,3,5]) := mkSliceA (w := 16) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SlicePropA s21_R s21_T (281470681808895,8,[1,2,0,3,5]) := mkSliceA (w := 0) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SlicePropA s21_R s21_T (16557098929935,7,[1,0,3,5]) := mkSliceA (w := 0) s21_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_10 : SlicePropA s21_R s21_T (217020518514230019,7,[0,3,4,5]) := mkSliceA (w := 0) s21_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_11 : SlicePropA s21_R s21_T (12297829382473034410,6,[1,4,2,3,5]) := mkSliceA (w := 1) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_12 : SlicePropA s21_R s21_T (18374966859414961920,6,[1,4,0,2,5]) := mkSliceA (w := 8) s21_B s20_B s20_L (by decide +kernel)
def s21_Z : List SliceDA := [(6148914691236517205,9,[1,4,2,5,3]),(3311419785987,6,[0,3,5]),(3689348814741910323,9,[2,4,0,3,5]),(1085102592571150095,10,[1,4,0,3,5]),(56294136361779,7,[2,0,3,5]),(18446744069414584320,7,[1,4,2,0,3]),(71777214294589695,9,[1,4,2,5,0]),(18446462603027742720,7,[1,2,0,3,5]),(281470681808895,8,[1,2,0,3,5]),(16557098929935,7,[1,0,3,5]),(217020518514230019,7,[0,3,4,5]),(12297829382473034410,6,[1,4,2,3,5]),(18374966859414961920,6,[1,4,0,2,5])]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SlicePropA s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_12
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,4,3),(2,5,0),(2,1,0),(0,7,3),(1,8,0)]),(0,[(0,4,3),(2,5,0),(2,1,0),(0,7,3),(1,8,2)]),(1,[(2,2,0)]),(0,[(1,4,3),(0,0,5),(1,6,2)]),(0,[(1,0,2)]),(2,[(1,2,3),(1,3,4),(0,2,6),(1,7,0)]),(0,[(0,4,3),(2,1,0),(0,6,3)]),(0,[(0,4,3),(2,3,0),(1,6,1)]),(0,[(1,0,2),(0,4,3)]),(0,[(1,0,2),(2,4,0)]),(0,[(1,0,2),(2,3,0)]),(3,[]),(4,[]),(0,[(1,0,2),(0,4,3),(2,1,0),(0,7,3)]),(0,[(1,0,2),(0,4,3),(2,3,0),(1,7,0)]),(0,[(1,0,2),(0,4,3),(2,3,0),(1,7,1)]),(1,[]),(0,[(1,0,2),(2,4,0),(1,6,0),(0,7,1)]),(4,[(2,3,0)]),(0,[(1,0,2),(2,3,0),(1,6,0),(1,6,1)]),(0,[(1,0,3),(0,4,3),(2,1,0),(0,7,5)]),(0,[(1,0,3),(0,4,3),(2,5,0),(1,7,1)]),(0,[(1,0,3),(0,4,5),(2,1,0),(0,7,3)]),(0,[(1,0,3),(0,4,5),(2,3,0),(1,7,1)]),(0,[(0,4,3),(1,2,5)]),(0,[(0,4,3),(1,2,5),(2,1,0),(0,7,3)]),(0,[(0,4,3),(1,2,5),(2,3,0),(1,7,1)]),(0,[(0,4,3),(2,0,0),(2,1,0),(0,7,3)]),(0,[(0,4,3),(2,0,0),(2,3,0),(1,7,1)]),(0,[(0,4,3),(2,5,0),(2,1,0),(0,7,3)]),(0,[(0,4,3),(2,5,0),(2,3,0),(1,7,1)]),(0,[(0,4,3),(2,1,0),(0,6,3),(1,7,0)]),(0,[(0,4,3),(2,1,0),(0,6,3),(1,7,2)]),(0,[(0,4,3),(2,3,0),(1,6,1),(0,0,7)]),(5,[(1,0,2)]),(2,[(2,3,0),(2,4,0),(1,6,1)]),(2,[(2,3,0),(2,4,0)]),(2,[(1,2,1),(2,4,0),(1,6,5)]),(1,[(2,1,0)]),(0,[(1,4,3),(0,0,5)]),(0,[]),(2,[(1,2,3),(1,3,4),(0,2,6)]),(3,[(1,2,0),(1,2,3),(1,3,4),(0,5,7)]),(6,[(0,4,3)]),(6,[]),(0,[(0,1,3)]),(0,[(1,4,3),(0,1,5)]),(6,[(2,0,0)]),(0,[(2,1,0)]),(0,[(2,3,0)]),(2,[(2,4,0)]),(6,[(0,4,3),(1,2,5)]),(6,[(0,1,3)]),(0,[(0,4,3),(0,1,3)]),(0,[(0,4,3),(1,1,3)]),(0,[(0,4,3),(2,5,0)]),(6,[(2,1,0)]),(0,[(0,4,3),(2,1,0)]),(6,[(2,3,0)]),(0,[(0,4,3),(2,3,0)]),(6,[(1,4,0),(0,5,3)]),(0,[(1,4,0),(0,5,3),(1,2,6)]),(0,[(0,1,3),(2,4,0)]),(0,[(0,1,3),(2,3,0)]),(0,[(1,1,3),(0,5,4)]),(0,[(2,4,0),(2,1,0)]),(0,[(2,4,0),(2,3,0)]),(0,[(2,1,0),(0,5,3)]),(0,[(2,1,0),(2,3,0)]),(0,[(2,3,0),(1,5,1)]),(0,[(2,3,0),(1,5,4)]),(2,[(1,3,1),(1,2,4),(0,3,6)]),(2,[(0,3,4),(1,0,5)]),(7,[(1,3,0)]),(8,[(2,4,0)]),(2,[(1,2,3),(0,5,4),(1,0,6)]),(6,[(1,4,0),(0,5,3),(1,6,2)]),(5,[]),(8,[]),(7,[]),(4,[(0,1,3),(1,4,0)]),(0,[(0,0,3),(1,5,2)]),(0,[(1,0,2),(0,1,3)]),(0,[(0,0,3),(1,5,2),(0,1,3)]),(2,[(0,3,4),(1,5,0),(2,6,0)]),(3,[(1,3,0),(0,5,4),(1,6,2)]),(6,[(0,0,3),(1,5,2),(2,6,0)]),(3,[(1,2,0),(0,5,4)]),(0,[(0,0,3),(1,5,2),(2,4,0)]),(2,[(0,2,4),(1,5,0),(2,3,0)]),(0,[(1,0,2),(2,1,0)]),(0,[(0,0,3),(1,5,2),(2,1,0)]),(0,[(0,0,3),(1,5,2),(2,3,0)]),(2,[(0,2,4),(1,5,0),(2,4,0)]),(2,[]),(9,[]),(3,[(2,3,0),(2,2,0)]),(3,[(2,4,0)]),(2,[(1,2,4),(2,3,0),(0,6,5)]),(5,[(2,4,0)]),(0,[(1,0,3),(2,4,0),(0,6,5)]),(3,[(1,2,0),(1,5,4),(2,3,0),(0,7,6)]),(7,[(2,3,0)]),(2,[(1,3,4),(0,2,5),(1,6,0)]),(2,[(2,3,0)]),(7,[(1,2,0)]),(2,[(2,4,0),(1,5,1),(1,3,6)]),(6,[(1,0,2)]),(0,[(1,4,3),(1,0,2),(0,1,5)]),(0,[(1,0,2),(2,5,0)]),(0,[(0,4,3),(2,0,0)]),(6,[(2,4,0),(0,5,3)]),(0,[(0,1,3),(2,0,0)]),(6,[(2,1,0),(0,5,3)]),(0,[(0,1,3),(2,5,0)]),(0,[(1,4,3),(0,1,5),(2,0,0)]),(0,[(1,4,3),(0,1,5),(2,6,0)]),(0,[(2,4,0),(2,0,0)]),(0,[(2,0,0),(2,1,0)]),(0,[(2,0,0),(2,3,0)]),(6,[(1,4,3),(2,1,0),(0,6,5)]),(10,[(1,0,1)]),(10,[]),(1,[(1,0,1)]),(3,[(1,2,3),(2,3,0),(1,6,0)]),(3,[(1,2,3),(2,5,0),(1,6,0)]),(0,[(1,0,2),(1,5,3),(0,4,3)]),(0,[(1,0,2),(1,5,3),(0,4,6)]),(2,[(1,2,3),(1,5,1),(0,6,4)]),(2,[(1,2,3),(1,5,1),(2,4,0)]),(0,[(1,0,2),(0,4,3),(1,5,6)]),(6,[(1,0,2),(0,4,3),(1,5,6)]),(0,[(1,0,2),(0,4,3),(0,1,3)]),(6,[(1,0,2),(0,1,3)]),(0,[(1,0,2),(0,4,3),(1,1,3)]),(0,[(1,0,2),(0,4,3),(2,5,0)]),(6,[(1,0,2),(2,5,0)]),(0,[(1,0,2),(0,4,3),(2,6,0)]),(0,[(1,0,2),(0,4,3),(2,1,0)]),(6,[(1,0,2),(2,1,0)]),(0,[(1,0,2),(0,4,3),(2,3,0)]),(6,[(1,0,2),(2,3,0)]),(7,[(1,0,1)]),(0,[(1,0,2),(0,1,3),(2,4,0)]),(0,[(1,0,2),(0,1,3),(2,3,0)]),(0,[(1,0,2),(1,1,3),(0,4,6)]),(0,[(1,0,2),(2,4,0),(2,5,0)]),(0,[(1,0,2),(2,5,0),(2,3,0)]),(0,[(1,0,2),(2,4,0),(1,6,0)]),(4,[(1,2,1)]),(2,[(1,2,3)]),(0,[(1,0,2),(2,4,0),(0,6,3)]),(0,[(1,0,2),(2,4,0),(2,1,0)]),(0,[(1,0,2),(2,4,0),(2,3,0)]),(0,[(1,0,2),(2,1,0),(0,6,3)]),(0,[(1,0,2),(2,1,0),(2,3,0)]),(0,[(1,0,2),(2,3,0),(1,6,0)]),(0,[(1,0,2),(2,3,0),(1,6,4)]),(0,[(1,0,2),(2,3,0),(1,6,1)]),(0,[(1,0,1),(0,4,3),(1,5,3)]),(0,[(1,0,1),(1,5,3),(0,4,6)]),(0,[(1,0,3),(0,4,3),(0,1,3)]),(0,[(1,0,3),(0,4,3),(0,1,5)]),(5,[(1,4,3)]),(0,[(1,0,3),(0,4,3),(1,2,6)]),(0,[(1,0,3),(0,4,3),(2,6,0)]),(0,[(1,0,3),(0,4,3),(2,1,0)]),(0,[(1,0,3),(0,4,3),(2,5,0)]),(0,[(1,0,3),(0,4,5),(1,2,6)]),(0,[(1,0,3),(0,4,5),(0,1,5)]),(6,[(1,0,3),(0,4,5),(1,2,6)]),(0,[(1,0,3),(0,4,5),(0,1,3)]),(0,[(1,0,3),(0,4,5),(1,1,3)]),(0,[(1,0,3),(0,4,5),(2,6,0)]),(0,[(1,0,3),(0,4,5),(2,1,0)]),(0,[(1,0,3),(0,4,5),(2,3,0)]),(0,[(1,0,3),(1,1,3),(0,4,6)]),(0,[(1,0,3),(0,1,5),(2,4,0)]),(0,[(1,0,3),(0,1,5),(2,3,0)]),(0,[(1,0,3),(2,1,0),(0,6,3)]),(0,[(1,0,3),(2,1,0),(0,6,5)]),(0,[(1,0,3),(2,3,0),(1,6,1)]),(0,[(1,0,3),(2,5,0),(1,6,1)]),(0,[(0,4,1),(1,5,3),(0,4,3)]),(0,[(0,4,3),(1,2,5),(0,1,3)]),(0,[(0,4,3),(1,2,5),(2,0,0)]),(0,[(0,4,3),(1,2,5),(2,4,0)]),(0,[(0,4,3),(1,2,5),(2,6,0)]),(0,[(0,4,3),(1,2,5),(2,1,0)]),(0,[(0,4,3),(1,2,5),(2,3,0)]),(0,[(0,4,3),(1,4,3),(0,1,6)]),(11,[]),(12,[]),(3,[(1,3,2),(0,5,4),(1,3,6)]),(6,[(0,4,3),(1,2,5),(0,1,3)]),(0,[(0,4,3),(1,2,5),(1,1,3)]),(6,[(0,4,3),(1,2,5),(2,0,0)]),(0,[(0,4,3),(1,2,5),(2,5,0)]),(6,[(0,4,3),(1,2,5),(2,6,0)]),(6,[(0,4,3),(1,2,5),(2,1,0)]),(6,[(0,4,3),(1,2,5),(2,3,0)]),(3,[(1,2,3),(0,5,4)]),(0,[(0,4,3),(0,5,1),(1,2,6)]),(6,[(0,4,3),(0,5,1),(1,2,6)]),(0,[(0,4,3)]),(0,[(0,4,3),(0,1,3),(2,0,0)]),(6,[(0,1,3),(2,0,0)]),(0,[(0,4,3),(0,1,3),(2,5,0)]),(0,[(0,4,3),(0,1,3),(2,6,0)]),(6,[(0,1,3),(2,5,0)]),(0,[(0,4,3),(0,1,3),(2,3,0)]),(0,[(0,4,3),(1,1,3),(2,0,0)]),(0,[(0,4,3),(1,1,3),(2,5,0)]),(0,[(0,4,3),(1,1,3),(2,1,0)]),(0,[(0,4,3),(1,1,3),(2,6,0)]),(0,[(0,4,3),(2,0,0),(2,5,0)]),(0,[(0,4,3),(2,0,0),(2,1,0)]),(6,[(2,0,0),(2,1,0)]),(0,[(0,4,3),(2,0,0),(2,3,0)]),(6,[(2,0,0),(2,3,0)]),(0,[(0,4,3),(2,5,0),(0,6,3)]),(0,[(0,4,3),(2,5,0),(2,1,0)]),(0,[(0,4,3),(2,5,0),(2,3,0)]),(3,[(1,2,3),(0,5,4),(2,1,0),(0,7,4)]),(6,[(0,4,3),(2,1,0),(0,6,3)]),(0,[(0,4,3),(2,1,0),(2,3,0)]),(6,[(2,1,0),(2,3,0)]),(0,[(0,4,3),(2,3,0),(1,6,0)]),(3,[(1,2,3),(0,5,4),(2,4,0),(1,7,1)]),(6,[(0,4,3),(2,3,0),(1,6,1)]),(6,[(1,4,3),(0,1,5),(2,3,0)]),(7,[(2,0,0)]),(0,[(0,1,3),(1,1,3),(0,4,6)]),(0,[(0,1,3),(2,3,0),(1,6,1)]),(0,[(0,1,3),(2,4,0),(2,0,0)]),(0,[(0,1,3),(2,0,0),(2,3,0)]),(0,[(0,1,3),(2,4,0),(0,6,3)]),(0,[(0,1,3),(2,4,0),(2,5,0)]),(0,[(0,1,3),(2,4,0),(2,3,0)]),(0,[(0,1,3),(2,5,0),(2,3,0)]),(0,[(0,1,3),(2,3,0),(1,6,4)]),(0,[(1,1,3),(0,4,5),(2,0,0)]),(0,[(1,1,3),(0,4,5),(2,6,0)]),(0,[(1,1,3),(0,4,5),(2,1,0)]),(0,[(1,1,3),(0,4,5),(2,3,0)]),(0,[(2,0,0),(2,4,0),(0,6,3)]),(0,[(2,4,0),(2,0,0),(2,1,0)]),(0,[(2,4,0),(2,0,0),(2,3,0)]),(0,[(2,0,0),(2,1,0),(0,6,3)]),(0,[(2,0,0),(2,1,0),(2,3,0)]),(0,[(2,0,0),(2,3,0),(1,6,4)]),(0,[(2,0,0),(2,3,0),(1,6,1)]),(5,[(2,0,0)]),(0,[(2,4,0),(1,5,0),(0,6,1)]),(0,[(2,4,0),(0,5,3),(2,1,0)]),(0,[(2,4,0),(0,5,3),(2,3,0)]),(0,[(2,4,0),(1,5,3),(0,1,6)]),(5,[(2,1,0)]),(0,[(2,4,0),(2,1,0),(0,6,3)]),(0,[(2,4,0),(2,1,0),(2,3,0)]),(0,[(2,4,0),(2,3,0),(1,6,1)]),(0,[(2,1,0),(0,5,3),(1,6,0)]),(0,[(2,1,0),(0,5,3),(1,6,2)]),(0,[(2,1,0),(0,5,3),(2,3,0)]),(0,[(2,1,0),(2,3,0),(1,6,4)]),(0,[(2,3,0),(0,5,4),(1,6,1)]),(0,[(2,3,0),(1,5,4),(1,5,1)]),(0,[(2,3,0),(1,5,1),(0,0,6)]),(0,[(2,3,0),(1,5,0),(1,5,1)]),(0,[(2,3,0),(0,5,4),(1,5,1)]),(0,[(2,3,0),(0,5,1),(1,6,4)]),(5,[(0,0,1)]),(7,[(2,4,0)]),(2,[(1,2,1),(1,3,4),(0,5,6)]),(2,[(1,3,1),(0,5,4),(1,2,6)]),(2,[(1,2,1),(0,5,4),(2,3,0)]),(4,[(2,2,0)]),(2,[(1,3,1),(0,5,4),(2,6,0)]),(2,[(1,2,1),(0,5,4),(2,4,0)]),(2,[(1,3,1),(2,2,0),(2,5,0)]),(2,[(1,2,1),(2,3,0),(2,4,0)]),(2,[(1,3,1),(2,5,0),(1,6,2)]),(2,[(1,3,1),(2,5,0),(2,4,0)]),(7,[(1,0,4)]),(0,[(2,0,0)]),(0,[(1,1,3),(2,4,0),(0,6,5)]),(3,[(1,2,1),(1,5,4),(2,3,0),(0,7,6)]),(3,[(2,3,0),(2,4,0)]),(4,[(1,2,3),(0,1,4)]),(1,[(1,1,2),(0,0,3)]),(6,[(1,0,2),(0,4,3),(0,1,3)]),(10,[(1,1,3),(0,0,4)]),(6,[(1,0,2),(2,5,0),(2,3,0)]),(4,[(2,2,0),(2,3,0)]),(6,[(1,0,2),(2,1,0),(0,6,3)]),(4,[(1,1,3)]),(1,[(1,0,2)]),(6,[(1,0,2),(2,1,0),(2,3,0)]),(2,[(1,2,4),(2,5,0),(1,6,3)]),(6,[(1,4,3),(1,0,2)]),(2,[(1,3,4)]),(6,[(1,0,2),(2,3,0),(1,6,0)]),(2,[(1,3,4),(2,5,0),(1,6,1)]),(6,[(1,0,2),(2,3,0),(1,6,1)]),(6,[(0,4,3),(0,1,3),(2,0,0)]),(6,[(0,4,3),(0,1,3),(2,6,0)]),(3,[(1,2,4),(0,3,5),(2,1,0),(0,7,5)]),(3,[(1,2,4),(0,1,4),(2,3,0),(0,7,5)]),(6,[(1,4,3),(0,1,3)]),(3,[(1,2,4),(0,1,5),(2,3,0),(0,7,5)]),(7,[(2,2,0)]),(1,[(2,1,0),(2,2,0)]),(8,[(2,3,0),(2,4,0)]),(3,[(1,2,4),(2,0,0),(2,3,0),(0,7,5)]),(6,[(2,0,0),(2,1,0),(0,6,3)]),(6,[(2,0,0),(2,1,0),(2,3,0)]),(3,[(1,2,4),(2,0,0),(2,5,0),(1,7,3)]),(6,[(1,4,3),(2,0,0)]),(3,[(1,3,4),(2,0,0),(2,5,0),(1,7,1)]),(6,[(2,0,0),(2,3,0),(1,6,1)]),(3,[(1,2,4),(2,3,0),(0,6,5),(2,1,0)]),(3,[(1,2,4),(2,3,0),(0,6,5),(2,4,0)]),(3,[(1,2,4),(2,3,0),(2,1,0),(0,7,5)]),(8,[(2,2,0)]),(3,[(1,2,4),(2,3,0),(2,5,0),(1,7,1)]),(6,[(2,1,0),(0,5,3),(1,6,0)]),(6,[(2,1,0),(0,5,3),(1,6,2)]),(3,[(1,2,4),(2,1,0),(0,6,5),(2,4,0)]),(3,[(1,2,4),(2,1,0),(2,5,0),(1,7,3)]),(6,[(1,4,3),(2,1,0)]),(3,[(0,3,4),(2,5,0),(1,6,0)]),(3,[(2,3,0),(0,5,4),(1,6,0)]),(3,[(2,2,0),(2,3,0),(1,6,0)]),(3,[(2,4,0),(2,3,0),(1,6,0)]),(3,[(1,2,0),(2,4,0)]),(1,[(2,1,0),(2,0,0)]),(3,[(2,3,0),(2,4,0),(1,6,0)]),(2,[(2,4,0),(1,5,1)]),(2,[(2,3,0),(2,2,0)]),(10,[(2,1,0),(2,0,0)]),(2,[(2,3,0),(2,2,0),(2,4,0)]),(10,[(2,1,0),(2,3,0)]),(3,[(2,3,0)]),(6,[(1,0,2),(0,1,3),(2,3,0)]),(6,[(1,0,2),(2,3,0),(1,6,0),(1,6,1)]),(2,[(0,2,4),(2,4,0)]),(3,[(2,4,0),(1,5,0),(1,5,1)]),(0,[(1,0,3),(0,1,5)]),(3,[(1,0,4),(2,3,0),(2,4,0),(1,7,1)]),(3,[(1,0,4),(2,3,0),(2,5,0),(1,7,1)]),(3,[(0,1,4),(2,3,0),(2,2,0),(2,4,0)]),(6,[(2,1,0),(0,5,3),(2,3,0)]),(3,[(2,3,0),(2,2,0),(2,0,0),(2,4,0)]),(3,[(2,3,0),(2,2,0),(2,1,0),(0,7,4)]),(3,[(2,3,0),(2,2,0),(2,1,0),(2,4,0)]),(3,[(2,3,0),(2,2,0),(2,4,0),(1,7,1)]),(3,[(2,3,0),(2,2,0),(2,4,0)]),(3,[(2,3,0),(2,0,0),(2,4,0),(1,7,1)]),(3,[(2,3,0),(2,4,0),(1,6,1)]),(3,[(2,3,0),(2,1,0),(0,6,4),(1,7,0)]),(3,[(2,3,0),(2,1,0),(0,6,4),(2,4,0)]),(6,[(2,3,0),(1,5,1),(0,0,6)]),(3,[(2,3,0),(2,4,0),(1,6,1),(0,0,7)]),(3,[(2,3,0),(2,4,0),(1,6,0),(1,6,1)]),(3,[(2,0,0),(2,4,0),(1,6,1),(0,5,7)]),(3,[(2,4,0),(1,5,1),(2,6,0)]),(3,[(2,1,0),(0,5,4),(1,6,0),(2,7,0)]),(3,[(2,1,0),(0,5,4),(1,6,0),(2,4,0)]),(7,[(2,1,0)]),(3,[(2,4,0),(1,5,1)]),(3,[(2,4,0),(1,5,1),(1,2,6),(0,0,6)]),(3,[(2,4,0),(1,5,1),(2,6,0),(1,7,0)]),(2,[(1,3,2),(1,3,4)]),(3,[(1,2,0),(1,2,3),(1,3,4)]),(0,[(1,4,3)]),(0,[(1,4,0),(1,4,1)]),(2,[(1,2,3),(0,5,4)]),(3,[(1,3,0),(1,3,2),(0,6,4)]),(0,[(1,4,0),(0,4,3)]),(0,[(1,4,0),(0,5,3)]),(3,[(1,3,0),(1,3,2),(1,5,4)]),(0,[(1,4,0),(1,5,3)]),(0,[(1,4,0),(0,1,3)]),(0,[(1,1,3)]),(2,[(1,2,3),(2,5,0)]),(3,[(1,3,0),(1,3,2),(2,6,0)]),(0,[(2,4,0)]),(6,[(2,4,0)]),(3,[(1,3,0),(1,3,2),(2,5,0)]),(2,[(1,3,2),(2,3,0)]),(0,[(1,4,0),(2,5,0)]),(0,[(1,4,0),(2,1,0)]),(0,[(1,4,0)]),(0,[(1,4,0),(2,3,0)]),(2,[(1,2,3),(2,4,0)]),(3,[(1,3,0),(1,3,2),(2,4,0)]),(2,[(1,2,4)]),(2,[(1,3,1),(0,3,4)]),(2,[(1,3,1),(0,5,4)]),(4,[(0,2,3)]),(3,[(1,3,0),(1,3,1),(0,6,4)]),(6,[(1,4,0),(1,4,1)]),(2,[(0,2,4)]),(6,[(1,4,0),(0,1,3)]),(6,[(1,4,0),(2,1,0)]),(6,[(1,4,0),(2,3,0)]),(3,[(1,2,0),(1,5,3),(0,6,4)]),(3,[(1,2,0),(1,5,3),(2,6,0)]),(3,[(1,2,0),(1,5,3),(2,4,0)]),(4,[(0,1,3)]),(0,[(1,0,1)]),(3,[(1,2,0),(1,5,1),(0,6,4)]),(0,[(1,0,1),(0,5,3)]),(0,[(1,0,1),(2,4,0)]),(0,[(1,0,1),(2,3,0)]),(2,[(0,2,4),(1,5,0)]),(2,[(0,2,4),(1,2,4)]),(3,[(1,2,0),(0,5,4),(1,5,4)]),(0,[(0,0,3)]),(2,[(0,3,4),(1,5,2)]),(6,[(0,0,3),(1,5,4)]),(0,[(0,0,3),(0,1,3)]),(3,[(1,2,0),(0,5,4),(0,1,4)]),(3,[(1,3,0),(0,5,4),(2,6,0)]),(2,[(0,3,4),(2,5,0)]),(6,[(0,0,3),(2,5,0)]),(0,[(0,0,3),(2,4,0)]),(2,[(0,2,4),(2,3,0)]),(3,[(1,2,0),(0,5,4),(2,3,0)]),(0,[(0,0,3),(2,1,0)]),(3,[(1,2,0),(0,5,4),(2,1,0)]),(2,[(2,4,0),(1,5,2)]),(3,[(1,2,0),(0,5,4),(2,4,0)]),(0,[(0,0,3),(2,3,0)]),(6,[(1,4,0),(1,5,3)]),(2,[(1,2,4),(2,3,0)]),(0,[(1,0,3),(2,4,0)]),(3,[(1,2,0),(1,5,4),(2,3,0)]),(0,[(1,0,3),(2,1,0)]),(2,[(1,3,1),(0,2,5)]),(6,[(1,4,0),(0,5,1)]),(0,[(1,4,1),(0,0,5)]),(3,[(1,2,0),(1,3,1),(0,5,6)]),(4,[(0,1,2)]),(2,[(1,3,4),(0,2,5)]),(3,[(1,2,0),(1,3,4),(0,5,6)]),(6,[(0,1,3),(2,3,0)]),(3,[(1,2,0),(1,1,4),(0,5,6)]),(0,[(1,1,3),(0,0,5)]),(2,[(2,3,0),(1,5,2)]),(3,[(1,3,0),(2,5,0),(1,6,2)]),(6,[(1,0,3)]),(3,[(1,3,0),(2,5,0),(0,6,4)]),(2,[(2,3,0),(0,5,4)]),(6,[(2,0,0),(2,4,0)]),(3,[(1,3,0),(2,5,0),(2,2,0)]),(5,[(2,3,0)]),(3,[(1,3,0),(2,5,0),(2,4,0)]),(6,[(1,4,0)]),(3,[(1,2,0),(2,3,0),(2,4,0)]),(2,[(2,4,0),(1,5,3)]),(3,[(1,3,0),(2,4,0),(1,6,3)]),(3,[(1,2,0),(2,4,0),(1,6,5)]),(3,[(1,2,0),(2,4,0),(1,6,1)]),(6,[(2,3,0),(1,5,1)]),(0,[(2,3,0),(1,5,0)]),(5,[(1,4,3),(1,0,2)]),(0,[(1,4,3),(1,0,2)]),(0,[(0,4,1)]),(3,[(1,3,2),(1,3,4),(0,5,4)]),(0,[(1,4,3),(0,4,3)]),(3,[(1,3,2),(1,3,4),(0,1,4)]),(0,[(1,4,3),(0,1,3)]),(3,[(1,3,2),(1,3,4),(0,1,6)]),(3,[(1,3,2),(1,3,4),(2,0,0)]),(5,[(1,4,3),(2,0,0)]),(0,[(1,4,3),(2,0,0)]),(3,[(1,3,2),(1,3,4),(2,5,0)]),(5,[(1,4,3),(2,5,0)]),(3,[(1,3,2),(1,3,4),(2,1,0)]),(5,[(1,4,3),(2,1,0)]),(0,[(1,4,3),(2,1,0)]),(3,[(1,3,2),(1,3,4),(2,4,0)]),(0,[(1,4,3),(2,3,0)]),(3,[(1,3,2),(1,3,4),(2,6,0)]),(0,[(1,4,3),(2,5,0)]),(0,[(1,0,2),(1,4,5)]),(6,[(1,0,2),(1,4,5)]),(0,[(1,0,2),(1,5,3)]),(6,[(1,4,1),(1,0,2)]),(2,[(1,2,3),(1,5,1)]),(0,[(1,0,2),(1,4,1)]),(6,[(1,0,2),(0,4,3)]),(2,[(1,2,3),(1,5,4)]),(0,[(1,0,2),(1,1,3)]),(3,[(1,2,3)]),(6,[(1,0,2),(2,4,0)]),(0,[(1,0,1),(0,4,3)]),(6,[(1,0,1)]),(0,[(1,0,1),(1,5,3)]),(0,[(1,0,3),(0,4,3)]),(0,[(1,0,3)]),(3,[(1,2,3),(1,0,4),(0,5,4)]),(6,[(1,0,3),(0,4,3)]),(0,[(1,0,3),(0,4,5)]),(3,[(1,2,3),(1,0,4),(0,5,6)]),(6,[(1,0,3),(0,4,5)]),(0,[(1,0,3),(0,1,3)]),(0,[(1,0,3),(1,1,3)]),(6,[(1,0,3),(0,1,5)]),(0,[(1,0,3),(2,3,0)]),(0,[(1,0,3),(2,5,0)]),(0,[(0,4,1),(1,5,3)]),(0,[(0,4,1),(0,4,3)]),(6,[(0,4,1)]),(0,[(0,4,1),(2,4,0)]),(0,[(0,4,1),(2,3,0)]),(0,[(1,4,1),(0,4,3)]),(6,[(1,4,1),(0,1,3)]),(6,[(1,4,1),(0,5,3)]),(6,[(1,4,1),(2,0,0)]),(6,[(1,4,1),(2,1,0)]),(6,[(1,4,1),(2,3,0)]),(0,[(1,4,1),(0,1,3)]),(3,[(1,2,3),(1,5,1),(0,6,4)]),(0,[(1,4,1),(0,5,3)]),(0,[(1,4,1),(2,0,0)]),(0,[(1,4,1),(2,3,0)]),(3,[(1,2,3),(1,5,1),(2,4,0)]),(0,[(0,4,3),(1,0,5)]),(0,[(0,4,3),(1,5,1)]),(3,[(1,2,3),(0,5,4),(1,5,4)]),(0,[(0,4,3),(2,4,0)]),(6,[(0,4,3),(1,0,5)]),(6,[(0,3,4),(1,0,4)]),(3,[(1,2,3),(0,5,4),(1,0,6)]),(0,[(0,4,3),(0,5,1)]),(6,[(0,4,3),(0,5,1)]),(6,[(0,4,3),(1,5,1)]),(3,[(1,2,3),(0,5,4),(0,1,4)]),(6,[(0,4,3),(0,1,3)]),(6,[(1,1,3)]),(3,[(1,2,3),(0,5,4),(1,1,4)]),(6,[(0,4,3),(1,1,3)]),(3,[(1,2,3),(0,5,4),(2,0,0)]),(6,[(0,4,3),(2,0,0)]),(6,[(0,4,3),(2,5,0)]),(3,[(1,2,3),(0,5,4),(2,6,0)]),(3,[(1,2,3),(0,5,4),(2,1,0)]),(6,[(0,4,3),(2,1,0)]),(3,[(1,2,3),(0,5,4),(2,4,0)]),(6,[(2,3,0),(1,5,4)]),(6,[(0,4,3),(2,3,0)]),(6,[(1,4,3),(0,1,5)]),(6,[(1,4,3),(2,3,0)]),(3,[(1,2,3),(1,5,4),(2,0,0)]),(3,[(1,2,3),(1,5,4),(2,1,0)]),(0,[(0,1,3),(1,4,5)]),(0,[(0,1,3),(1,1,3)]),(6,[(0,1,3),(1,4,5)]),(6,[(0,1,3),(2,4,0)]),(3,[(1,2,3),(0,1,4),(2,5,0)]),(3,[(1,2,3),(0,1,4),(2,4,0)]),(3,[(1,2,3),(1,1,4),(0,5,6)]),(6,[(1,1,3),(0,4,5)]),(0,[(1,1,3),(2,0,0)]),(0,[(1,1,3),(2,4,0)]),(0,[(1,1,3),(2,1,0)]),(0,[(1,1,3),(2,3,0)]),(0,[(1,1,3),(2,5,0)]),(3,[(1,2,3),(2,0,0),(2,5,0)]),(3,[(1,2,3),(2,0,0),(2,4,0)]),(0,[(2,4,0),(1,5,0)]),(0,[(2,4,0),(1,5,1)]),(0,[(2,4,0),(1,5,3)]),(3,[(1,2,3),(2,5,0),(0,6,4)]),(0,[(2,4,0),(0,5,3)]),(6,[(2,4,0),(2,1,0)]),(3,[(1,2,3),(2,5,0),(2,1,0)]),(6,[(2,4,0),(2,3,0)]),(3,[(1,2,3),(2,5,0),(2,4,0)]),(0,[(2,1,0),(0,5,4)]),(3,[(1,2,3),(2,1,0),(0,6,4)]),(3,[(1,2,3),(2,1,0),(2,4,0)]),(0,[(2,3,0),(0,5,4)]),(3,[(1,2,3),(2,4,0),(1,6,5)]),(3,[(1,2,3),(2,4,0),(1,6,1)]),(0,[(2,3,0),(0,5,1)]),(3,[(1,2,3),(2,4,0)]),(2,[(1,2,1),(1,3,4)]),(2,[(1,2,1),(0,5,4)]),(1,[(0,0,2)]),(2,[(1,2,1),(2,3,0)]),(2,[(1,3,1),(2,5,0)]),(2,[(1,2,1),(2,4,0)]),(3,[(1,2,1),(1,3,4),(0,5,6)]),(0,[(0,1,3),(1,0,5)]),(3,[(1,3,1),(0,5,4),(1,2,6)]),(3,[(1,2,1),(0,5,4),(2,3,0)]),(0,[(0,1,3),(2,1,0)]),(3,[(1,3,1),(0,5,4),(2,6,0)]),(3,[(1,2,1),(0,5,4),(2,4,0)]),(3,[(1,2,1),(1,5,4),(2,3,0)]),(6,[(1,4,1)]),(3,[(1,3,1),(2,2,0),(2,5,0)]),(3,[(1,2,1),(2,3,0),(2,4,0)]),(0,[(1,4,1),(2,5,0)]),(3,[(1,3,1),(2,5,0),(1,6,2)]),(6,[(2,1,0),(1,5,4)]),(3,[(1,3,1),(2,5,0),(2,4,0)]),(3,[(1,2,1),(2,4,0),(1,6,1)]),(3,[(1,2,1),(2,4,0),(1,6,5)]),(6,[(1,4,3),(1,0,2),(0,1,5)]),(3,[(1,2,4)]),(2,[(1,2,4),(2,4,0)]),(2,[(1,3,4),(2,5,0)]),(6,[(1,0,1),(2,3,0)]),(3,[(1,3,4),(0,2,5)]),(3,[(1,3,4),(0,2,5),(0,1,5)]),(3,[(1,3,4),(0,2,5),(2,0,0)]),(3,[(1,3,4),(0,2,5),(2,1,0)]),(3,[(1,2,4),(0,1,4),(2,3,0)]),(6,[(1,4,3),(0,1,5),(2,0,0)]),(3,[(1,2,4),(0,1,5),(2,3,0)]),(8,[(1,3,4)]),(4,[(1,2,3)]),(3,[(1,3,4),(0,1,5),(2,6,0)]),(3,[(1,2,4),(2,0,0),(2,3,0)]),(6,[(1,4,3)]),(3,[(1,2,4),(2,0,0),(2,4,0)]),(3,[(1,3,4),(2,0,0),(2,5,0)]),(3,[(1,2,4),(2,3,0),(0,6,5)]),(3,[(1,2,4),(2,3,0),(2,1,0)]),(3,[(1,2,4),(2,3,0),(2,4,0)]),(3,[(1,3,4),(2,2,0),(2,5,0)]),(3,[(1,2,4),(2,1,0),(0,6,4)]),(3,[(1,2,4),(2,1,0),(0,6,5)]),(3,[(1,2,4),(2,1,0),(2,4,0)]),(3,[(1,3,4),(2,1,0),(2,5,0)]),(3,[(1,3,4),(2,5,0),(1,6,2)]),(3,[(1,2,4),(2,5,0),(1,6,3)]),(3,[(1,3,4),(2,5,0),(1,6,0)]),(6,[(2,3,0),(1,5,0)]),(3,[(1,3,4),(2,5,0),(1,6,1)]),(0,[(1,4,3),(2,5,0),(1,6,1)]),(0,[(1,0,2),(0,5,3)]),(3,[(2,3,0),(1,5,0)]),(6,[(1,0,2),(1,5,3)]),(3,[(2,4,0),(1,5,0)]),(6,[(1,0,2),(1,1,3)]),(6,[(1,0,3),(0,1,3)]),(6,[(1,0,3),(0,1,5),(2,3,0)]),(6,[(1,0,3),(2,4,0)]),(3,[(1,0,4),(2,3,0),(2,2,0)]),(6,[(1,0,3),(2,1,0)]),(6,[(1,0,3),(2,3,0)]),(3,[(1,0,4),(2,3,0),(2,4,0)]),(3,[(1,0,4),(2,3,0),(2,5,0)]),(6,[(1,0,3),(2,1,0),(0,6,3)]),(6,[(1,0,3),(2,1,0),(0,6,5)]),(3,[(1,0,4),(2,4,0),(1,6,1)]),(6,[(1,0,3),(2,3,0),(1,6,1)]),(3,[(1,0,4),(2,5,0),(1,6,2)]),(3,[(1,0,4),(2,5,0),(1,6,1)]),(6,[(1,0,3),(2,5,0),(1,6,1)]),(6,[(0,1,3),(1,1,3)]),(6,[(0,1,3),(2,3,0),(1,6,1)]),(3,[(0,1,4),(2,3,0),(2,2,0)]),(3,[(0,1,4),(2,3,0),(2,4,0)]),(6,[(0,1,3),(2,0,0),(2,3,0)]),(3,[(2,4,0),(2,1,0),(0,6,4)]),(6,[(0,1,3),(2,5,0),(2,3,0)]),(3,[(0,1,4),(2,4,0),(1,6,2)]),(6,[(1,1,3),(2,4,0)]),(3,[(1,1,4),(2,3,0),(2,2,0)]),(6,[(1,1,3),(2,0,0)]),(6,[(1,1,3),(2,1,0)]),(6,[(1,1,3),(2,3,0)]),(3,[(1,1,4),(2,3,0),(2,4,0)]),(3,[(1,1,4),(2,3,0),(2,5,0)]),(3,[(1,1,4),(2,5,0),(1,6,2)]),(3,[(2,3,0),(2,2,0),(2,0,0)]),(3,[(2,3,0),(2,2,0),(2,1,0)]),(3,[(2,3,0),(2,0,0),(2,4,0)]),(3,[(2,3,0),(2,1,0),(0,6,4)]),(3,[(2,3,0),(2,1,0),(2,4,0)]),(3,[(2,3,0),(2,4,0),(1,6,2)]),(3,[(2,0,0),(2,4,0),(1,6,2)]),(3,[(2,0,0),(2,4,0),(1,6,1)]),(3,[(2,1,0),(0,5,4),(1,6,2)]),(3,[(2,1,0),(0,5,4),(1,6,0)]),(3,[(2,1,0),(0,5,4)]),(3,[(2,1,0),(2,4,0),(1,6,2)]),(3,[(2,4,0),(1,5,2)]),(3,[(2,4,0),(1,5,2),(1,5,1)]),(6,[(2,3,0),(1,5,0),(1,5,1)]),(3,[(2,4,0),(1,5,1),(0,0,6)]),(3,[(2,4,0),(1,5,1),(1,2,6)]),(3,[(2,4,0),(1,5,1),(1,0,6)]),(3,[(1,3,0),(1,3,2)]),(3,[(1,2,0),(1,5,3)]),(6,[(1,4,0),(1,5,1)]),(3,[(1,2,0),(1,5,4)]),(0,[(1,4,1)]),(3,[(1,3,4)]),(3,[(1,2,0),(1,3,4)]),(3,[(1,3,0),(2,5,0)]),(3,[(1,2,0),(2,3,0)]),(3,[(1,3,2),(1,3,4)]),(3,[(1,2,3),(1,0,5)]),(3,[(1,2,3),(1,0,4)]),(3,[(1,2,3),(1,5,1)]),(3,[(1,2,3),(1,5,4)]),(3,[(1,2,3),(0,1,4)]),(3,[(1,2,3),(1,1,4)]),(3,[(1,2,3),(2,0,0)]),(3,[(1,2,3),(2,5,0)]),(3,[(1,2,3),(2,1,0)]),(2,[(1,2,1)]),(3,[(1,2,1),(1,3,4)]),(3,[(1,2,1),(0,5,4)]),(3,[(1,2,1),(1,5,4)]),(6,[(1,4,1),(1,5,3)]),(3,[(1,2,1),(2,3,0)]),(3,[(1,3,1),(2,5,0)]),(3,[(1,2,1),(2,4,0)]),(3,[(1,2,4),(0,1,4)]),(3,[(1,2,4),(0,1,5)]),(3,[(1,2,4),(2,0,0)]),(3,[(1,2,4),(2,3,0)]),(3,[(1,2,4),(2,1,0)]),(3,[(1,2,4),(2,4,0)]),(3,[(1,3,4),(2,5,0)]),(6,[(1,0,1),(1,5,3)]),(6,[(1,0,3),(1,1,3)]),(3,[(1,0,4),(2,3,0)]),(3,[(1,0,4),(2,4,0)]),(3,[(1,0,4),(2,5,0)]),(6,[(1,0,3),(2,5,0)]),(3,[(0,1,4),(2,3,0)]),(3,[(0,1,4),(2,4,0)]),(3,[(1,1,4),(2,3,0)]),(3,[(1,1,4),(2,4,0)]),(3,[(1,1,4),(2,5,0)]),(6,[(1,1,3),(2,5,0)]),(3,[(2,3,0),(2,0,0)]),(3,[(2,3,0),(2,1,0)]),(3,[(2,0,0),(2,4,0)]),(3,[(2,1,0),(2,4,0)]),(6,[(2,3,0),(0,5,1)]),(3,[(1,2,0)]),(3,[(1,2,1)]),(3,[(1,0,4)]),(3,[(0,1,4)]),(3,[(1,1,4)]),(3,[(2,0,0)]),(3,[(2,1,0)])]
def s21_t : TabsA := (s21_C.map (mkCutA s21_Z),[[],[0,1,2,1,0]],[2,3,4,5,7,9,10,11,12,14,18,19,20,21,25,26,28,29,32,34,36,38,50,51,52,55,59,62],[0,1,8,16,17,24,33,35,37,39,40,41,42,43,44,45,46,48,53,56,57,60])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsPA s21_R s21_T s21_t := mkTabsPA (cutsGoodA s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,16,32,128,512,1024,2048,4096,16384,262144,524288,1048576,2097152,33554432,67108864,268435456,536870912,4294967296,17179869184,68719476736,274877906944,1125899906842624,2251799813685248,4503599627370496,36028797018963968,576460752303423488,4611686018427387904]
def s21_QM : List Nat := [1,2,256,65536,131072,16777216,8589934592,34359738368,137438953472,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,281474976710656,9007199254740992,72057594037927936,144115188075855872,1152921504606846976]
def s21_C16 := toC16 s21_t.cuts
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfgA s21_R s21_T s21_E s21_t 757 4194303 28 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,1099511889920,70368760954884,4503600701112576,288230444871204864,4398047559680,281475043819536,18014402804450304]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s21_PM s21_QM s21_C16 := mkDagCfgA s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[12,77,18,276,79,2,78,191,16,192,74,50,95,94,38,149],[40,272,34,99,122,44,49,257,45,295,337,104,102,58,163,48],[252,11,150,56,4,36,52,123,386,409,335,97,296,69,369,142],[107,293,464,396,47,284,62,66,231,338,35,201,226,10,63,376],[67,68,9,65,458,24,141,287,312,374,628,431,121,204,402,46],[119,311,342,358,603,693,495,219,113,288,446,87,451,541,551,117],[384,387,394,415,648,498,209,372,43,75,588,591,60,96,410,553],[613,51,260,346,82,334,341,383,6,112,283,501,81,90,444,716],[725,762,7,769,109,118,261,262,326,392,579,696,766,767,768,487],[559,577,763,770,773,114,136,217,267,303,347,356,435,465,519,688],[706,720,759,774,55,76,98,805,133,206,325,493,560,576,699,708],[757,786,37,798,799,139,937,943,405,670,729,748,758,778,760,8],[764,765,772,787,53,54,57,64,70,80,783,791,796,800,807,156],[158,822,829,833,854,861,251,339,933,934,936,941,945,948,956,984],[1013,1019,361,1026,488,586,691,700,747,761,788,792,59,775,781,784],[789,790,1085,120,808,810,811,827,828,830,836,839,848,849,856,890],[892,299,300,913,329,922,926,340,931,939,940,942,944,955,957,965],[974,975,983,985,987,1001,1014,1028,403,404,418,454,485,509,540,615],[631,723,732,740,776,110,806,812,819,820,821,824,826,835,843,845],[851,855,862,258,874,875,877,879,880,881,883,893,1187,884,902,310],[904,905,906,317,909,911,919,920,921,928,930,932,935,938,1228,961],[962,969,970,971,972,976,988,989,998,1000,1017,1018,1023,1025,1293,1294],[1306,1039,1040,375,378,456,468,486,1175,590,594,1276,617,642,694,702],[707,724,731,771,779,782,794,795,105,802,801,803,804,813,818,831],[832,834,837,838,842,844,846,847,850,857,858,859,860,867,868,872],[889,1186,897,301,901,308,1199,908,319,912,336,923,924,927,946,952],[954,958,1233,959,963,964,1254,1258,968,977,978,979,981,982,993,996],[997,999,1002,1003,1006,1009,1012,1015,1020,1022,1024,1296,1027,1301,1032,1034],[1302,1037,1041,1045,1046,390,467,476,481,496,500,504,1081,522,1261,1319],[1323,1336,614,618,640,712,19,777,785,1074,797,116,815,816,817,153],[825,865,1091,1158,866,1060,869,263,268,870,871,878,882,885,1180,891],[896,298,888,899,907,915,916,925,929,949,1225,1226,1227,1229,1230,345],[1251,966,1237,967,973,1266,986,990]]
def s21_d_5 : List (List Nat) := decSt W_tab 362 [0x18e27feb8c,0x180ba5ac20,0x18250e4854,0x180b9b4eca,0x180c0d47cc,0x181fd83291,0x1420482f7f,0x3405b448a9,0x1c54ef253b66,0x1c55469c729e,0x3416baaf26,0x342d379632,0x282e876134,0x351260d782,0x3405c3895f,0x10a2631352,0x3406139c8d,0x887baedf43]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelNA s21_T 5 s21_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s21_P 4 [0x588000c]) s21_cfg (LevelNA_nil s21_T 4) rfl rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_5 : 18 = s21_d_5.length := by decide +kernel
def s21_d_6_0 : List (List Nat) := decSt W_tab 362 [0x22006a224344,0x712bac72492c,0x2330485f7b5a,0x22006a228b62,0x180b9bacac,0x220077c1cca2,0x222465aeae2a,0x2200699e334f,0x220050b18f90,0x221c4da1a4ed,0x1c74ebfd504b,0x76ff038aafaa,0x49d41c3fedd9,0x222586188755,0x220052fd6f04,0x23b4234ebbbb,0x1e0cc1aa6719,0x2028fbc29ab9a,0x4aebd8dec6f1,0x1c54eef53eed,0x22244f0d89e5,0x2224ba7fa8ea,0x4f37cc022f49,0x220052fd8221,0x21fc4dc45b5b,0x1c54ec2006b9,0x22943d24386d,0x1cecdb7fe3cb,0x21fcbedf8a52,0x174579db9095,0x22204fcd836d,0x49906a5ddaa9,0x220055414f95,0x21f84e34bf85,0x2330324450b9,0x22244f938389,0x220052fd6ec0,0x21fd0b375d43,0x1c55a99308a1,0x42cab21ee04dc,0x22006b582596,0x220069ace105,0x7157a1e65b0a,0x2200ee9f28d0,0x220069f22e40,0x2200eed6e90c,0x1d30f0ae7e9f,0x1b36d03326461,0x22256ca5ebad,0x220052fd6f07,0x2390273ea02b,0x1de8c59a4b89,0x2200530ea9c3,0x602d96742032,0x1c88ec29552d,0x49c3f94be38d,0x22244f1df6df,0x22005397659d,0x21fc65a46bde,0x21fc64ff5881,0x2200530eab2d,0x21fc64fe74df,0x1c55035a203d,0x2200530eac97,0x2200530e2be9,0x49affb7beadd,0x1c5503cc1a01,0x2308827a0c2d,0x602d82a935a6,0x32e6af0553231,0x230972d0e6b5,0x22258bc03825,0x220052fd6f08,0x23bc226ec1db,0x1e14c0ca6d39,0x20dde7f7254da,0x4af3d7fecd11,0x22021654cd52,0x247c59cb28fd,0x1c54eef53ef1,0x602d82a9362f,0x21385e116a97a,0x4af7d78ed021,0x22021654d464,0xaf88d6c9d652,0x49fc17e20c5d,0x22249b695c3d,0x22244f0d89e7,0x2268479dbdc3,0x4fa354c06289,0x220052fb7c97,0x2268479bcbcb,0x1cc0e5f77729,0x220055494f25,0x21fc4dc45e2f,0x1c54ec20098d,0x2268479dbd92,0xaf54d6d00915,0x22209bd95a8d,0x49fbf31c0de9,0x602d82a7439a,0x49c3f93de2f1,0x281019e6c9b48c,0x16a98aeb614c,0x498ffc17e306,0x1c88ec1b6141,0x1c88ec593bed,0x602d82d932b3,0x602dda5069eb,0x6315314b6efa,0x602d82d932ba,0x602dda5069f2,0x49c3f93e26c7,0x498ffc18a1b1,0x2200530eb0d5,0x220063f48111,0x220065626c56,0x2200530eb23f,0x1c55039c1ca1,0x2200530e54eb,0x87e52d1b90cd,0x1c55040616d5,0x22005027a479,0x1c54eef48493,0x2200554b4f09,0x2200554d4eed,0x220063f4817d,0x243026b62d49,0x222460049c10,0x230c46a54db0,0x22004d53f318,0x22017365a779,0x220053f56079,0x2434154f1dd9,0x22144b240c29,0x1c6ce97fb787,0x22144b23d69b,0x220065c26716,0x24ec1226bd0a,0x16c587db6fa1,0x239437c5b5ab,0x21fc655c6fbb,0x243012e950b1,0x22244c37bf78,0x21f84e33f6f1,0x230c32d87118,0x21fc509b39cb,0x21f84b741d39,0x1c50e9cfc897,0x21f84b73e7ab,0x24ebfe59e072,0x16a9882b80b1,0x239423f8d913,0x21f84e33f6e7,0x21fb9ba37898,0x21f84e33f6c0,0x10fe273ce421,0x10fe26f12955,0x1c56014a545d,0x49910e6ce2bd,0x499072e97b05,0x2593ffc73daa,0x4f4f586279e3,0x222460249a2a,0x4f4f858401eb,0xa9b18b7c6d9a,0x2200653c6e6a,0x1c4d120d626b,0x22144b3fd4ec,0x3891fa050e59,0x220064149266,0x22206074aca6,0x1c6d16d906c3,0x49a7f6be2543,0x22007a917972,0x222049d40b72,0x1c8ce377bdbb,0x4987f79a31bb,0x22148f002034,0x22d436246974,0x3891d26f428f,0x221478615ced,0x38d1cb6f69a9,0x22206094971a,0x22215c1ad502,0x49a823dfad4b,0x49940f92cefa,0x3416ba9b5a,0x4b0bcfb3375b,0x22204f9d84c9,0x22204f7d86df,0x4990267fc6c1,0x3405c38909,0x498ff942b9dd,0x21fc6462c422,0x16c5cbb7823b,0x21fc4dc46986,0x178572dbcb7b,0x21fc64847b92,0x16c5b518befb,0x101aaa7fd2,0x2220503f93d1,0x49901002e995,0x49910ba90811,0x4990105cdf01,0x1755b3211730d,0x3406659811,0x530daa78d50ad,0x49901002cbf2,0x17538428e8ef1,0x49901012cb09,0x4990979b6129,0x1917819093c13,0x8d648d82075c,0x21f84e4fbfc8,0x8d8c8bdc09ae,0x242c135b52fe,0x8d64d14252a4,0x8de07fd667d4,0x10fe26f0f280,0x10fe26f15da7,0x8d692b7f5612,0x8d688fca212a,0x16a9cec76d1c,0x8d688cf697f2,0x17257d5b824c,0x49b7f7b8153e,0x4f33802c622b,0x10fe4e870d29,0x21f87309bd34,0x11323d878429,0x22204cc3baba,0x498c1e880d8b,0x22005059a6ae,0x2200a7d0dde6,0x21f8922c0935,0x227440c01e65,0x21f8922c093c,0x227440c01e6c,0x10fe4e86c7df]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_0 : LevelNA s21_T 6 s21_d_6_0 := levelStepA_fast (nl := 18) (nx := s21_x_5) (decHints s21_P 126 [0x849d881cd59d500c849dca88d88d300c,0x88888880b0bcaca80b80b88d805d880b,0x9d8888d1d8888410c89d89d5b02082b0,0xc05d8f10c46d020c99d88d10cd10c89,0x6d21ddab5d866d856d56d8eb289d88f1,0x5b4f566d598d25b4f58866d21d56d2b,0x5b6d552cd552a8db5d50b9d2a9d0a9d0,0x5c6d5252c6d25]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_1 : List (List Nat) := decSt W_tab 362 [0x22204d07bcaa,0x498c26f1a1a6,0x498c7eb2caeb,0x22743de44674,0x10fa43a7632f,0x22005027dc52,0x22204ca7f4d2,0x1c50ea1f8e7b,0x498bf742337b,0x2200ebdd113a,0x1c51306bb61b,0x1cccdeffcb4b,0x22d47a00b32d,0x21f84bc3e31d,0x115e1c7131c9,0x21f44ca3d9ed,0xc042f9d727a9,0x22d47a00b334,0x21f84bc3e324,0x115e1c713baf,0x21f44ca3d9f4,0xc042f9d7318f,0x113e22b6f114,0x17533b59c5193,0x11ba1261821f,0x498c3d8e5b1b,0x4a07ec22704b,0x21fc4b047692,0x17257a9ba87b,0x16a9887b452b,0x498ffc172993,0x499053bd25a9,0x2200536d67f5,0x2200532d6bbf,0x1c558aa8b989,0x21fcec1b579b,0x21fc91a0b33f,0x1785b6b80b55,0x16a9cee955c2,0x21fcedf0f73a,0x21fcec1b57a2,0x21fc91a0b346,0x1785b6b8153b,0x21ff9e375152,0x21ffa0db2c5a,0x1725aa9af332,0x21fca89ec1e5,0x498ffc47f835,0x499053df170d,0x16aa1071c011,0x105ec4c625,0x499097cb5e89]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_1 : LevelNA s21_T 6 s21_d_6_1 := levelStepA_fast (nl := 18) (nx := s21_x_5) (decHints s21_P 26 [0xd2a9d1e09a9dcb1e5b7d3bb5d696956d,0x555b7d553cdcb2e5c6dc6]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6 : List (List Nat) := (s21_d_6_0 ++ s21_d_6_1)
theorem s21_l_6 : LevelNA s21_T 6 s21_d_6 := (LevelNA_append s21_l_6_0 s21_l_6_1)
def s21_x_6 := toC16 s21_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_6 : 292 = s21_d_6.length := by decide +kernel
def s21_d_7_0 : List (List Nat) := decSt W_tab 362 [0x30149559d5b382,0xa007c1d917df9a,0x2200699e929a,0xa0023682869254,0xa007c1e73ad184,0xa007e5d527b30c,0xa008f1b7d8803c,0xb803d210367e56,0xa007c1bfc4e224,0xa007ddbcb4f781,0xa002365b10a2df,0x30149559d55398,0x325ad1d8c88359,0x1e7cc8d48510321,0x3014e1845cc59d,0x3014e18466c511,0x30479bec223ff9,0xeff53b36533c59,0x3014b955c36f96,0x3014a957836340,0x306f1f71c8ad23,0x28706f5f6902e1,0x3017012f59e37c,0x3016b5512e2bed,0x53f45a85be164f3,0x30479bc48a6916,0x304777c87a4d90,0x70648c06f5efd1,0x3014ba6ade4879,0x306ee77512d025,0x28703762b325e3,0x303c05064be4a9,0x283d54f3ec3a67,0x306f0b73f89dda,0xa8285619e6b565,0x3041f47c5ab151,0x28714f46e9ae61,0x6865dbf4964591,0x30c968e46545f1,0x36b49ffc3da279,0x30c9672b716499,0x32fec7e8661979,0x311e344a10c750,0x33046f172335a0,0x3014b955c36fc7,0x44f6782cf173861,0x30c965914de64c,0x3014b955c3835f,0xbffcd2d59ac127,0x127ebc394633207,0x3014b955c41d49,0x28703762b34ee5,0x12819469c7bb221,0x766e599ea160f21,0x3015394ae7a6cd,0x30162d300a6421,0x30162dba78d1ad,0x30162e25eaf11d,0x22018a086bc5,0x3048b3a8c11911,0xeff652f2f21571,0x3014755d333c7c,0x31fab02a67a913,0x29fc001807fed1,0x304757cbfa3593,0x7119583f006b51,0x301930db7cb4f1,0x300ec9f929f8e7,0x281019e6ca4ea5,0x3123d7ac03195a,0x1a7d11d58b95865,0x30427457bc5011,0x2ec6e1dc53ba71,0x691aa82ca0c111,0x321151b3acd40d,0x36cb3d52bd9611,0x33b95b4badc982,0x3014755d333c80,0x54f3d41227c4c51,0x2f79fa7be0f9a1b,0x26fb5faf6af1249,0x26fbba5ec734a6d,0x3047583a622c51,0x3016b52108ccd8,0x3014b958974835,0x30150d79d13632,0x300f66182ce193,0x2810b605cd3751,0x26fe8dcf7301411,0x53f3fe0fdbcf830,0x26fb5f6f3fd39b2,0x26fb04f9258e513,0x301701190903ed,0x343b651495394d,0x3047583a8e29e9,0x3016b52108cd18,0x3016b92098d035,0x30150db805cf22,0x300f6656617a83,0x2810b64401d041,0x301940da0abced,0x36dc3377f88fad,0x30c9659471a7cd,0xa007c1c2c6b7ed,0x22244f5d867d,0xeffaa27a835e6d,0x3016b52108cd25,0x220052fd6e55,0x2200be6f8d5a,0x21fcbedf8a4b,0x301475cb793329,0x1c555d3b35a9,0x3049f385c20e11,0x33befeadc21b13,0x2bc04e9b6270d1,0x3014755fa11ab1,0x304757cbfa3550,0x30475437dc5152,0x70044afa6e5511,0x281019e6c9f06b,0x3014755d334f7c,0x300ec9f9299a29,0x281019e6c9efe7,0x3009ba86e534fd,0x280b0a74858abb,0x300eca6771031a,0x200c5a6225e1e5,0x3041b06aa3dd71,0x68059ae80eaad1,0x3014718ae0bf76,0x300eca293c6b54,0x36ed299c9791d1,0x220050299636,0x26fbb9de759a07d,0x3014755d333c86,0x28101bc7791609,0x3014755fa91a41,0x30147617f305a9,0xa007c1c2fcb4f9,0x31c2265a8454c5,0x30147618590015,0x2200538367f9,0x304757cc822ee5,0x3014755d333c29,0x300ecab97086db,0x28101aa710dc99,0x306eeb77788581,0x3331a624d7d6f9,0x304757cbfaf979,0x304757cbfa3575,0x304757cbfa48dc,0x70044a8c2691a7,0x6ffee32382439b,0x30479c8d4d6f21,0x304757cc742fa9,0x706583ebd6adb1,0x70044b38a2ee01,0x3014755d333c88,0x301472fd487bfa,0x28101b89447d19,0x3014755d34fcf7,0x300ec9fa3efc23,0x281019e7df51e1,0x3014755d334fa1,0x300ec9f929ce7b,0x281019e6ca2439,0x300ec9f9453e21,0x281019e6e593df,0x300ec9f9293fb0,0x200bbe70ab8e01,0x3041b06a55e070,0x299bde99b8b927,0x68059a79c6e767,0x3009629084f1a4,0x18678478553109,0x3014718ae0dc74,0x3014720749f0a2,0x3041ac980363c2,0x280ab27e4f450f,0x280b626ae5ce1b,0x6800331122995b,0x300eca296c678a,0x300ecbdcac98ba,0x300f461bacc91a,0x200c026bc5a86b,0x30700358d95bb3,0x300ecaa5a59c03,0xa986dfbfb33425,0x200cb258862545,0x3041f52ba91a81,0x3539cd3be64079,0x3041b06acfdb09,0x3014755d333c39,0x3014755e8b29e5,0x3041b06badcee5,0x28101a16dcde3b,0x6866d3d9770371,0x76ede5acfeeb421,0x28101a9345f269,0x68059b264343c1,0x281019e6cab1a1,0x28101bcd20c6d9,0x76712d4f738b421,0x68059c601e18d9,0xa007c1d96b862a,0x5e729fdfa4ce2ed,0xa0023682947985,0xa007c1e748b8b5,0xa007e5d5359a3d,0xa008f1b7e6676d,0xa007c1d9157e49,0xa007c1d36dcd6e,0xa007ddd05de2cb,0xa002366eb98e29,0x3014956d7e3ee2,0xa007c20ee28e2d,0xa03518f14d73e9,0xa002826c2f78e9,0xa00236828678e9,0xa002365aeea386,0xa029de043d0303,0xa007c20eec8da1,0xa007c1e73ab819,0xa007c1bfa2e2b6,0xa007f1ba630743,0xa008d9a6bf6b68,0xa008d9c0320710,0xa007e5d52799a1,0xa007e5bbb2fe26,0xa007ddbc92f82b,0xa008f1b7d866d1,0xa007ddbc92f87d,0xa007c1bfa0f0d6,0xa007ddbc910633,0xa002365aecb191,0x30149559b1624a,0xa007b9bdad2a45,0xa002125c08d5a3,0xa007ddbc92f7fa,0xb803edf687d097]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_0 : LevelNA s21_T 7 s21_d_7_0 := levelStepA_fast (nl := 292) (nx := s21_x_6) (decHints s21_P 295 [0x895d804d1cda20c69d889a7d720c888d,0x9d872da7d0a895d8899da20c024c920c,0x6dc0d888ead1d94dd1dd1d8e956d7a89,0x28cb7a7ad30cd30c8944d885ab5d8ba6,0xc250d390adb5d250d291d66d0888f9d,0xcbd30cb6d14d39292da0b740c8740c74,0x14ea689188c6d1ba9db7d9ab6d88b4f8,0x4c1ad80b1ad45d45d9a9a45dcfd2bd7d,0xb450cc03c550cfaf450cc4f1ad59dd2,0x2b33d55d882ad034c8833d59da1d86cd,0xcd1bf83b33d51d7bc4f81b2ad134c1ad,0x8882ad0b4954d859dfb68cdfb1ba10b7,0x9399cd1bb99cd1be7d460c18e7d68988,0xc300c69d760c3ada7d13ad760c888d8,0x7dacd760c300c3cdd7d8300c1cdd7d30,0xf4f56d1e4f46d7a89d9a3cda6d18e4fd,0x22a60c10e391405f40efb12044b93a10,0xcc60cc4dc4d79d80dcaca4adca84ad2,0x4dd1dd1db8d51d51d55d55da1dc5d8c6,0xd15d15d1e0a8bac8dc7d8dfdc0dd1d9,0xd88b1d82d8d5d883bf8370c8d6d803de,0xbcdbcd81dc8]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_1 : List (List Nat) := decSt W_tab 362 [0xa029a607870b25,0x303c05064bbbde,0x3014955aab47a5,0x2200ee95295c,0x267bcf6755b21cd,0x3015516cc9b9f5,0x30155158eeceae,0x3014956d7e3f0a,0x294733f3c86e29,0x267bcf7796ce80d,0x301964d5dadbfd,0x30147570fe2763,0x2b4f3b0e56bf29,0x267b77e72ef73cd,0x30196cd4fae21d,0x325ad1a8c523ad,0x1e7cc49638bb9e9,0x3016094a7b0d75,0x1afd5accc57280d,0x30160933e8498d,0x301609589e477d,0x22017095d01d,0x30478bc92e35ad,0xeff52b135f320d,0x3014a95a573ba9,0x30147570fe265e,0x30584e04b21dab,0x28599df2527369,0x1afdb24332b5789,0x1afdb20449266cb,0x304757dfc51fde,0x703189af79c889,0x3015f935a83d4d,0x3014755a5d98d6,0x283d58f37c3ee1,0x3014955c97999f,0x30147571981dd2,0x2200530ddb4f,0x301478e611bdd5,0x30147570fe26a1,0x300ee5f61946f5,0x281035e3b99cb3,0x303c091c7c7692,0x60070664572995,0x3014955c97435d,0x30158941e7e78d,0x3041d069b9d1bd,0x283d590a3cca89,0x29963b4e44f669,0x6832d99d1a1e49,0x3014e1dec7d37d,0x30162d468b2905,0x30c3be7ed92a4d,0x4bf5513d4e85551,0x301974d40ce901,0xca41e305d0c731,0x3725b36d02e011,0xc801326ab0e24d,0xc82e9d2639d931,0x3189d086b70e11,0xc7fbf2d617079d,0xc970e1e3d0b0d1,0xc7fb86ba4cde46,0xc83f5f4e00d593,0x28599dde8788e2,0x30163545ab2f25,0xc801335b07bcd5,0x318b006577f6d1,0x3016362ab2a80d,0x22018fb01c95,0x3048bba7e11f31,0xeff65af2121b91,0x3014755d333c90,0x3205feedb05253,0x2a074edb50a811,0xc7fd0a92b3e0d1,0x31899c89910ca6,0x237e6bdb2fbc5f1,0xc8231a65cb2e7a,0x303c0908b18c06,0xc828e1c6c57541,0x33267760c32061,0x77ee19a25cadb51,0x325c1984d81f91,0x1e99be69663ea51,0x3014e23eea914d,0x335a85aebaffb1,0x31511707e56ded,0x325af5a4c74001,0x1e7ff2bbe87c8b1,0x373102304b8951,0x325ad1a8b72311,0x3014755d333c92,0x35f8e9caf5110d1,0x1e7cc494fbedd51,0x1afd5e4eaed50dd,0x3016f166e4cded,0x1afdb247f872b8d,0x3047c3d9a12475,0x3014e16ada2975,0x3014e15437667e,0x3014955c872ca7,0x30a7954737c47b,0x28a8e534d81a39,0x1b0088f3b102271,0x33979eff69cc31,0x1afd5accc492771,0x1afd578cf232786,0x1b0195162d71ed3,0x60506e5f25305a,0x68330d867534f1,0x3014e252b57c25,0x30160a32565ec5,0x3048bfa7712241,0xeff65ef1a21ea1,0x3014755d333c93,0x320ba64f54a6f3,0x2a0cf63cf4fcb1,0x3016f166eecd61,0x3014e36d7604c5,0x33593e1ef3d76d,0x3047c3e7c45e7d,0xeff56331f55add,0x3014e178fd637d,0x3014e15437669e,0x3014a95a573bf7,0x30a7a94507d3cb,0x28a8f932a82989,0x30160980341d2d,0x3014e4ee00fc05,0x3747a00336aead,0x30149da803067d,0x22249b695d9d,0xeffaa2c68f358d,0x22009f5940ad,0x3014e1543766d7,0x220052fd6e57,0x3014e15437666b,0x2268479dbd8b,0x3014e154376669,0x1cc0e5f968e9,0x301994f550fead,0x335c317fec4761,0x3216f939c52a39,0x32171d35d545c9,0x30478bc9203511,0x304757cbfa3526,0x30584df0e7330b,0x704dce83e484d1,0xeff52b13513171,0xeff4f7162b3186,0xf038cfa9df28d3,0x28599dde8788e3,0x3014755d3149c6,0x30584df0e54113,0x28599dde8596d1,0x3014755ef12451,0x281019e6c9b4fb,0x43fcedf5ca722b85,0x300ec9f9295ec5,0x281019e6c9b483,0x28599dde87889a,0x88005ac345676e,0x30584df0e732da,0x602d82a9355a,0x88005ac3456765,0x3041e4677be1d1,0x28599ddea78835,0x684f1e7184da91,0x680b79daf6e491,0x49c3f93de451,0x51f6cb45fbc9f31,0x303c0908b18c8f,0x1afdb2030c58a33,0x2ff9e7bcf552e51,0x467634f0da60311,0x3048dba46137b1,0x354ac763171b91,0x683e484bedcee1,0x32171d0e3d6ee6,0x304777c87a4de0,0x2ffd15e3e1c27f1,0x304757cbfa3637,0x46796317c6cfcb1,0x304757cbf84346,0x7031899bacebf1,0x304757cc942de9,0x354aeb5f273721,0x304757cbfa3569,0x300ec9f92931bd,0x70044a8c268383,0x6006ea67676355,0x30486bb0a0e1f1,0x718a6bdfd707d1,0x30199ccfad07a1,0x3015f9359a3cb1,0x3014755d333c99,0x323339fad2f753,0x2a3489e8734d11,0x3014755d314a09,0x300ec9f6695805,0x281019e409adc3,0x303c0908af99fa,0x6006ea64a73aa5,0x30158941d9e6f1,0x3041d069abd121,0x29963b3a7819d1,0x6832d9894d41b1,0x300ecbbd924c4e,0x300ecad4231265,0x3014755ef32435,0x300ecad2e32283,0x28101ac0837841,0x3014755ef52419,0x300ec9f929bd83,0x281019e6ca1341,0x3763e09caca646,0x300ec9f929318c,0x200bbe70978f19,0x3041b06a55e066,0x68059a79c6d943,0x3014955c894f71,0x3014955cc72a1d,0x303ef0b753c553,0x303c0908e18913,0x303c096058c04b,0x35506ac2559373,0x303ef0b753c55a,0x303c0908e1891a,0x303c096058c052,0x35506ac255937a,0x6006ea67671e0b,0x3194eb4cd9b5d3,0x247b6dec832a565,0x3014755d33fa31,0x355632234fda41,0x3042c44efc8d51,0x30172514cb23c1,0x3041d069ac14f7,0x30446021edc8c1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_1 : LevelNA s21_T 7 s21_d_7_1 := levelStepA_fast (nl := 292) (nx := s21_x_6) (decHints s21_P 551 [0x9ca044cca80dca80d80e42db8d91d91d,0xf044c35ffa25f15f544c42dfa4ad5adc,0x51d0b25fc70ca1d15f45f79d80d5ad45,0xdf70c45fe70c844cd70c14d5914d51d,0x280c14d280c39180c059080cca14d598,0x8efd380c14d280cf7d14d14d280c14d8,0x9923cc5dc98bbc9680cc4df7d08480c8,0xccd398c80c8ecd55d6ad08a80cdcddbc,0xce23c59190c28f80c55f070d09c951d,0x55f6bf005bf9a4bf490c7959490c5829,0x90c65f790c10f0865f490ce23c0b490c,0x59d90cecd20f7ad2b90cdcd087bf00f8,0xada99ad39d90c733c7ad9ada9ffd28ad,0xc86a30f881a0c30f6080c8f90cd7d28,0xafcd6a9a0cfcd87a0c40f6a0c8bf1b2a,0xc88aadaa0c14d8a0c0dd14d8a0c0b3b6,0x1ddbaea0c85fda0c9aca0c0a0ddeaba0,0xbf4b0c85f8880b0ce975f5afa0cbad7a,0xd1dd1d95f14067b0c40f6b0cbad5b0c8,0x7d14d805d82dd1950f88888888b0c50f,0x94d1c0cd1d843c94dccd3dd6adb5f9af,0xa5c0c9a9b0c9b9b0c9b8b0c8b8b0cd1d,0xdb0cc5fcb0c9bcb0c943cbb0c9bbb0c9,0xf14d88d5f2c0c60f8b0cf7d14ddb0c9b,0xcf5fbb0c31dd5f888f5f9b9b0c31d60,0x5f81b80f7c0c4ddcb0c31d6ad8880f6c,0xc8ac0c0b453c8c0c5dddb0c31dccd8be,0xdfc0c4915d60f8dc0c8ea52dea31dac0,0x83d0c6ae5f6a2d0ca5dd6d70f80d0c05,0xd4dd88d0c16f7d0cc96d0ca5d5d0c05d,0xc36fcd0c69a923c82d5dd8ad0c26fd5,0x6f605d68a0fed0c30ddaddd0c4946fdd,0x6fbbfc8d81d553cabf03d05d05d683b3,0xcb5f66ddcd0e0c0e05dfd0cdbf6cbf85,0xad81e0c46f8fd0c16f05d805d943cfd0,0xa5d6a6aecd3e0c6a6a90f6a6aa5d91dc,0xa5d5e0c0ea5d4e0c524c29a5d6a6dd6a,0x295e0ca5d4e0cc5f4e0cebf3ddb5dffd,0xe901da5fbcd6e0c05ddad84e0c26fa5d,0xe0c655f8ae0c9b8e0d299e0c68e0c1e9,0xf0c26f889f0c16f888888880f0c8888c,0x888ef0c610f29865f86884bf0bead0ba,0x5d447af53c49f5da0f08a4ddada4d188,0xf5d456fe5d4cbf481d649bff5d4063ce,0xebf407d4a5d8901c20f801c84bf9666f,0x29]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_2 : List (List Nat) := decSt W_tab 362 [0x6832d9896f3315,0x281019e7d75251,0x797050a0b4228f1,0x29963b3a7a0c3b,0x6832d9894f341b,0x698bbbcd775d91,0x2f6ad7ebf15091,0x2bdc93839817f1,0x6832d989ad2e4d,0x6bd214169569f1,0x329902dad4c68d,0x32fec7b862b9cd,0x311e345db9b29a,0x30147570fe268f,0x19fd818be2ebda9,0x46f67aa9504efda,0x30147570fe3a27,0xbffceea27777cb,0x30147570fed411,0x2200530e09f9,0x281035e3b9c5b5,0x307fe59ed975cd,0xbffcd6bbd81ce9,0xc02a11c8dac3a9,0x20fc5b9bf6a0d29,0x335ee531687f82,0x3014755d333c9c,0x4cf523ffc81a851,0xc801321e57aafd,0x329926d6d6e2e1,0x3774dac3ff80d1,0x329902dac6c5f1,0x3298fed860ea93,0x3014755d333c9e,0x3b7802d796d6191,0x304757cbfa48ef,0xc02fb5144e5bfb,0x304757cbfae2d9,0x70044a8c26ac85,0x20ff89c1a661bf1,0x33648c930cd422,0x3014755d333c9f,0x4d750f00ee15291,0x32fec7b854b931,0x32fec3b5eeddd3,0x447688ec4275a11,0x311e3449ecd602,0x3014755d3149f7,0x19fd818aa61e111,0x311e2c47f8f33d,0x3014755d334f83,0x19fd814a7fe015b,0x300ec9f929170b,0x19fd26d4659ae25,0x3014755efb23c5,0x281019e6c9f9cd,0x1a00553b78677d1,0x46f67aa81381342,0x220050299639,0x3014755d4d483b,0xbffcd2a2c788db,0x3014755e272dfd,0x281019e409d6c5,0xc02a11b50de711,0x20fc5b9ab9d3091,0xbff17fdfe8de49,0x301473603f1232,0x281019e6e5aebd,0xc02a0db2aa075b,0x20fc5b5a93950db,0x3014755d351d7d,0x281019e7bf53a1,0x3014755efd23a9,0x28101b1dd25da9,0x3014755d342333,0x3014755d333c3e,0xc02a11b52fd875,0x281019e8114f25,0x281019e6cab8b3,0x5e729fde3f41bd9,0xa0021770c38abd,0x301477ce250d9d,0x58f386d2a78e0da,0x233031ce577f,0xa007c1c2772efd,0xa007bdd3de3e3f,0xb803f6069ce7aa,0xb804dded3d994a,0xb803d1f3ec3eb2,0xb7fe2692b7e701,0x3014755a5d98fa,0xb803d20a8ccc40,0x220063f48080,0xb803e5f1bc222d,0xb7fe3e9017cd8b,0x30147570fe3a2e,0xb803ce0afcc912,0xb803ce0afcc939,0x21fc64647d79,0xb7f8972e737a55,0x300ee5f6192c4e,0x30147570ff0151,0x22017375a7dd,0x2200530e1dc5,0x3014791e9ea5f5,0x2434155f1e3d,0x30c3be2fa97de8,0x30c3bf52e790e1,0x233031c0ca85,0x21fc509a06f1,0xa007bdc0b4e4bb,0x3016a91f84eb51,0x332bfac0abb2f5,0x243012eb4271,0x30149d58d35a18,0xb803f5f2d00b12,0x22244c39b138,0xb803c9f4cc0cf5,0x3015853f740bb8,0xb804ddd970bcb2,0x230c32da62d8,0xa007bdc012f3c9,0x1971f7a91923b,0xb803d1f6bfefa8,0x22005027a3e8,0xb803c9f20c333d,0xb7fe229067de9b,0x3014755d4d4842,0xb803cdf72fec7a,0xb803cdf72feca1,0x21fc5097a0e1,0xb7f87b2ec38b65,0x300ec9f6693d5e,0x3014755e672a7d,0x22017367a741,0x243415511da1,0xb803c9f4cc4279,0x30147521d27af0,0x3796c70b03a308,0x3014715acd9f99,0x21f84e33f6b9,0x1c50ec8fa217,0xb803c9f4cc0cc4,0xb803c9f4cc0ceb,0x21f84e33c12b,0xb7f2cfcd893409,0x300ec9f9451556,0x301473e7f7a5b2,0x24ebfe5bd232,0xb803d1f997dce1,0xb803d1f9d5b78d,0x30160d309473b3,0xb803cdf761db93,0xb803ce4ed912cb,0xb803cdf761db9a,0xb803ce4ed912d2,0x16a98aeb5a31,0x300ec9fa5efa63,0x239423facad3,0x300ecb57c7dd9b,0x3014755d3417d2,0x301475d3f4bcc2,0x2947145a3eebe1,0x267b74aed40eacd,0x267bcf5da8799d5,0x267bcf5d9c3a38a,0x267bcf64db14bd2,0x267b74aec7cf421,0x301475d3f4bd1d,0x58f32c2c7ce9e3d,0x3019d0ca0b2ead,0x30147570fe277e,0x3015f546ff4c2a,0x28119dd2fb4d49,0x30155148089aaf,0x3014757100123b,0x3014757238155e,0x30147570fe2780,0x30147570fe3a56,0x281035e3ba082b,0x28f804870b0e0b,0x3015520df4e91d,0x301475d404d385,0x3014780985ce25,0x3041b0e12761e5,0x29482bd8a92c09,0x2810c1eb2aa319,0x2813e1938d0959,0x6806427e07f6d9,0x267bcf5eabac966,0x267b7627045b70b,0x30148d57bd8007,0x3014757100150f,0x2593eee02bbd,0x22246004afb6,0x30476fc68478eb,0x4f4f58467b6b,0x304757dfc53d75,0x22244f1da09d,0x70046689407079,0x4f3771a72089,0xeffaa28b2a87a6,0xeff50f10b5754b,0x30148d57bd7f9d,0xa9b17a75740d,0x30147570ff02bb,0x2200530e5655,0x22004d6ff16a,0x22144b3fd4e5,0x30148d57d97dc3,0x1c6ce99b8043,0x30146d58b58a3b,0x1c4cea778cbb,0x22144b23d674,0x3030b240ad3629,0x3891d26f38a9,0x30148d57e7731a,0x30148d84fb05cb,0x220064147e9a,0x3016653abfa1ea,0x3041c864e0244b,0x3041b47db0ce3a,0x2220607498da,0x28320269a04bcb,0x1c6d16bd084b,0x2acd492f527deb,0x680b5dd85b270b,0x49a7f6a226cb,0x3014755a8760d9,0x301475879b1f41,0x2200531d6c49,0x3041b067803dc1,0x22204f7d8689,0x2810161fc67be1,0x1c55195d21c1,0x498ff9424041,0x300ee5f6bb17f2,0x21fc64947ab2,0x21fcec1d10d2,0x300ee5f61935fb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_2 : LevelNA s21_T 7 s21_d_7_2 := levelStepA_fast (nl := 292) (nx := s21_x_6) (decHints s21_P 733 [0x1c12ba01c2b901c733c1cf1cf9ad0cf,0x33a311c0bb59211c059111cca13b07df,0xa8711cd84c3a76f239611c70d511c2cf,0x1cd0fd0f33690d84c33c0f5939a911cd,0x91415b35bb1ba9522e0f3cf28c63c0a1,0xa4a201d311ba0c0d15b352117a0d0d68,0x1cf0fd11c4b976ff0f14b992cf996b94,0xf411ff1ddab9811c963c501f8ab94ae1,0x321fca592bfcaca4ad3cf2988d0f6bc0,0x21ca913d8813dc60c0ea913dc60cc60c,0x1c56969773c3673c35cf13d894c121c3,0x790ca95cfe7de7d673ce7d886f6cf542,0x1c0896fca90dda8dd37cf882b773ce7d,0x21c28cf1b31f81aab70d1a070d51f862,0x6f9ddacf9cfd90ca9a99cf283c5a4c09,0x9283cb6f86fadd96fa9a95989ab8da9a,0x370c13da970d17d7dde21c41f0a970da,0x3bf3bf3b8a13ddb121c370c18a8a370c,0xff905dbcdf97a4cf9eb813d3bf1f913d,0xe0c15cf483cf9bcd231cbcf05d1bcd51,0xe0c1d6f673c8c6fb0fb9c6f331c483cc,0xee0c1390db9783c71fb9ba4c531c61fc,0x81f931c5f0c198a483ce7d61f892d90d,0xf0c401d1a0bcfa31ce6fd0d90d881f88,0xcaf0c18a9cf1b4c0b31cf6f0ba1f40d8,0xe83c8a01d8e31ce6f40e21c8ac1f8c31,0xc1198ddb9bdd041c81fef0cf9197cf88,0x1fb0f44a31f3e83c17fbdd141c91fff0,0x4d4ea8e73c7a341cbdd293c293c241ca,0x28d06d428d44906d028db94a441cccfa,0x801c1a6ff9293c741cf6ffbf148cf298,0x1cbb598a1d51d0b25f283cf98841cc1f,0x9c988b41c69693b851d398dcfa1d3aa4,0x90d20da9593ca9d4d593c0ea98dcfa9c,0xda909693c55ab4c070da970d693c27f,0x90d17d02f90d17d8e1f0e20d3c4d20d2,0xf1f50cb4c50204990d92d90de1f2390d,0xfdaddd11d202f52db4c22a92a2a9eb22,0xfb4c259599a22ddd50eb4c502017d37,0xfad69a1dc5d20dfadfad54dfad2237f5,0x8edd20d20d355da1d20dfcf20d47f20d,0xd83b0b47ffdde1d8a1dfdd88be1ffdd8,0x2de4d47fe1d569e4df1de4d80bd92de4,0xd90de8d52f3e8d693fcf017d33842f9,0xa2d02fda2ed92d90dedd2e1d390d1ed9,0x1d2edda5b0ed3a57f390bf1fe4d3ada3,0xd12f2390d3bd0e21d90d693a21d751c2,0xdda0dfcbda4bf1d883ede4d17d332f21,0x217d4bd21d4ed21d3ede4d821d2b4b0b,0x97c4c3955c95cb5c9557b1b1bd21d22f,0x932f58c4c2cb1e53b3c1e567f550edc,0xc551df55bd50bd52df395551df55bd55,0x4df70d0070d4970dcb51bd53df2556b3,0x9b3c0962f70d090970d09fb42f097b3c,0x25ed087f2bd]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_3 : List (List Nat) := decSt W_tab 362 [0x16c587db387b,0x300ee5f6431e7b,0x300ee62356b295,0x21fc64847b8b,0x2033525740a2f5,0x16c5b518b515,0x301475711e4215,0x3041b07e20e8d5,0x3041b46cc9d2ed,0x22204f8d9d8d,0x30147571783781,0x323e8cc08f932d,0x3041b1cbd68b9d,0x3041b179c70751,0x2220503f7d31,0x2810361120fab9,0x6805b676e0c639,0x680b45f1bbcc29,0x49901002cbe9,0x4993fe8bd56d,0x3405b3a1cd,0x28103690560571,0x337952c675da6a9,0x68078e59b8f509,0x20ff2f4cc8cb229,0x49910b8909d1,0x7571530edb41669,0x6805b676b6ddbb,0x4bf5a8b38f6bf4e,0x11fed13821f5bd3,0x1201a4e8f26025b,0x3379528510cec1b,0xc801561791651e,0xf0660eb691e4ae,0xc80239fea213ae,0x2308334a736e,0x1917818ed3d9b,0xc8012a19a75fb5,0xc7fb82b8030b13,0x3014715ae968a4,0xc8012a198b6144,0x8d648d6608e4,0xc8012a198b6190,0x21f84e33c150,0xc7f02ff2488889,0x30091e952ee61a,0xc828c5c6ff8622,0x8d8c8bdbf5e2,0x3014715c534aa2,0x242c135b3f32,0xc8012e1c21301a,0xc8012e73986752,0xc7f5db56e4a542,0x8d688ffbd7ba,0x8d68e7730ef2,0x16a98aeb235c,0xc8012e1c213066,0xc80131f6bf38ce,0x16a98aeb8e83,0x300ec9faaef603,0x3014755d334f8c,0x257b9e64e964d1b,0x281019e6ca0687,0x31a05e0f085451,0x2ff9f73b435ec31,0x257e7255e1ec391,0xeffac6736fb85e,0x2848a3b750b7b3,0x3041d865f5fef2,0x683e244a320b3b,0x49b7f7b80172,0x683e284c97fa5d,0x304757cbfa492c,0x257ecc8bd5d46bb,0x304757cbfc26ab,0x70044a8c2702c7,0x32171dd70074f1,0x2ffd25622fce5d1,0x22244c53bdca,0x21f84e4fbfad,0x304753c9b061f3,0x4f335b726473,0x304753c6d489fb,0x4f3358968c7b,0x30091e952f34f9,0x10fe26f13779,0x304753c9be574a,0x304753f6d3dffa,0x6ffe9f637ef7ab,0x6ffedf23f2408b,0x304757cc2232c5,0x70044ac4b35399,0x300ec9f9530943,0x200bbeabc2a1c5,0xeffaa2777995ba,0xeffa9a7585b2f5,0xeff4f313e15e53,0x3014715ae968a5,0xeff4f31105865b,0x301471580d90ad,0xefe9a04e26dbc9,0xeff4f34104dc5a,0x3014715c054ee6,0x3014732a86027a,0x3014755e692a61,0x21f87309bd2d,0x3014717fa3660b,0x1c511165688b,0x3014715ae9685c,0x280a6eaa651139,0x30091ebcc4bb82,0x21f84e4fbf7c,0x30091ebcc4bb79,0x10fe4e86bdf9,0x301471880cfa26,0x3041ac680c0d53,0x3041b469e5f72e,0x22204ca9c1ce,0x280aae7eb142c3,0x280a6eaa650f11,0x680b41db871013,0x498bf9ce0fd3,0x21f84b73e784,0x30091ab1e556c9,0x10fa43a75949,0x301471935a563a,0x3041ac6530355b,0x3041b469e3f1a2,0x22204ca7bc42,0x280abe7a15770b,0x680b41d8ab381b,0x498bf6f237db,0x3014715b6f571a,0x2200505992e2,0x2200a7d0ca1a,0x280a6e82cf456f,0x67ffef15cc8d89,0x30091f7a285e0d,0x21f892100abd,0x227440a41fed,0x18076310a883fb,0x30091f7a285e14,0x30097e8d750714,0x21f892100ac4,0x227440a41ff4,0x30091e952eefaf,0x10fe26f0f22f,0x30091ed081a5ad,0x30095e90f4ee8d,0x18076310a87793,0x1807b6f3abcfa9,0x1861dd16b0dc69,0x3041ac681a02aa,0x3041ac952f8b5a,0x3041acecd4c9f3,0x22204d07a8de,0x67ffef511f4d6b,0x68002f1192964b,0x680b4208aa8e1a,0x498c26f18dda,0x280a71377f566b,0x680b42604fccb3,0x20ff2f0b65bf5db,0x498c7e96cc73,0x337c2635e2f911b,0x67ffef15cc976f,0x300ecadb5cba02,0x21fca83ed552,0x300ec9f669470b,0x16a9882b498b,0x300eca31b6019b,0x200c0e67b5ce35,0x3041b06a7dde25,0x3014755d318221,0x3041b06a542721,0x220052ff6df9,0x22204f7f8679,0x68059ab253a959,0x680b45ddcf29e1,0x1c54eef384a1,0x498ffc1629a1,0x20ff2f4b8bfd591,0x68059a7706eecb,0x281019e76b5839,0x3014755e894bf1,0x2200536d8b1d,0x3014755d6338dd,0x3014755d6338b1,0x1c54ef253b31,0x30147781fd3805,0x301475b4da704d,0x301475b4da6fe9,0x1c55469c7269,0x300ec9f92a6733,0x200bbf55690af5,0x300ecbdcdc9613,0x21fcec4d0e2b,0x300eca3d059bcb,0x21fc5097d943,0x300eca3d056065,0x16a9cec762e5,0x3011d1fec86a5b,0x300f45eb9a002b,0x21fc4dc4500b,0x300f45eb997595,0x17257d5b7815,0x300ec9f92a673a,0x200bbf556914db,0x300fa624f7fd72,0x300ec9f9295212,0x200c1e68b5bddb,0x300ecbdcdc961a,0x21fcec4d0e32,0x300eca3edb3b6a,0x300eca3d059bd2,0x21fc5097d94a,0x300eca3d056a4b,0x16a9cec76ccb,0x3011d1fec86a62,0x300fa63b96c0b2,0x300f45eb9a0032,0x21fc4dc45012,0x300f45eb997f7b,0x17257d5b81fb,0x300ec9f9530912,0x300eca266891c2,0x200bbeabc25c7b,0x200bfe6c35a55b,0x16a9b82a9442,0x200bc02979716d,0x3041b06ab3f8d9,0x316d57a1b9604d,0x300eca7e0ddba3,0x3041b06a85ddb1,0x3041b0c1fd14e9,0x68059aa7065725,0x68059afed56be1,0x20fc00e479608e7,0x68059b26634365,0x20ff2f4b8e1c6f5]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_3 : LevelNA s21_T 7 s21_d_7_3 := levelStepA_fast (nl := 292) (nx := s21_x_6) (decHints s21_P 922 [0xd2026bd2e8d525df200b77f6ed26bd02,0xfc4c39252522252f506df39502490b5e,0x51ca9597f222aa9dbeafeb253921ed52,0x5597f2527dfa9db2ed67f2a0d4c22a98,0xb7fb7f5093bd55a7f0970d70d552e70d,0x4ca90c3c2aa98dfa9b4da9b7fa953922,0x4c25552392392a22e0f2cb3ed5bd2a2d,0xfeaf9adeaf593c572f822f8d523d4c19,0x851c8c7f59b4c50e2a5e4c851cb4d582,0xb6ed7ed4ed851c1df52a2a4d4ceafe7f,0x1e51bc7f50c3c59df2a8d82fb4d522a2,0x1db95280b7ed25d7f54bd55adf70df7f,0x90d02db992f0e20d3ab20de0d20d11df,0x3a2f0b93882b92f88a2f892d90d92f13,0xad2f318f18f693b2f04a334a4a3d2f69,0xb93c51c21dc2f1390dc51c21d21d02d3,0x25d28f25db93d51c21dcdf4ea4a4a21d,0x48f093f4c25d0925d094b8ed0938fddf,0x92b0d2f524f4c1020b4d3c2f9025b9ed,0xd693aed121410b918f525f4c10299992,0xd16293892d90daed44a4a90d90d92d90,0x6de0d20db0f20d7bd20d20d3e0d15d20,0x7bdb98e0de1faeda4da4dbed20d20d3d,0x90d92d7bdb92390d90d21d21dbede51c,0xf02f21df1f92d90dbed29b9390df51c,0x20d3b1dd5d1b20dedf8dddf51c21d0bb,0x1bced061cdaf0d82d11dfdd3b7bd8ced,0xf161cedf381da4da2ffcf8880e3c20d8,0x7f261cced41d0b8b1deddbed78f20d78,0xdaed361cc2f88f12faed54d11dee0c5,0xf03febfdd0df03f0bb0f361ce2f4a5be,0x313f378f361cf2fb950da4d361c98f22,0xd41d2da390d90dded3ded69edf3021d3,0x90d561c21db8f21d90d69a8f90d92dce,0xde3c21d21de4dce3c21d3561ce2f4a23,0x69abfdf0333bded561cf2fb9221d561c,0xd8fe3c0f3c4ab2d69fd3c491e69fe3c3,0xa3f3c692f3c0e3c03d8f0e4a92d90d02,0xd8ed42f0b3f3c38e8f6968f494a690e4,0xa4a8f3c761cf8f2e3c04a8edeed4a32b,0x8f3c9bd302d38fb3b3e3c494a9ed2bd4,0x90db98852f9bd861c3b78f29b93e8d0b,0x61c21d88f430e4a21d21d4a21dabd21d,0x1b61c21d21d4edb61c21dda83ed21d3a,0xd21db2d21d09fe4d9bdb61c21d21d03f,0xc21d98f24aa61ca61c21d09f21dabd21,0xd2e091a861cdf3c819f02db2ddf3ca61,0x3f2920253f2202053f13f29fc05c4901,0x1d2c61c22a8f573f0201d52201dded56,0x539f222a52a52a01db8fc61cf05c4220,0xde3cc61c115c9901dc61cc61c2a2ce3c,0x9c8f8504c215c3e2b05bbdfed2258bbd,0xe3c52315c02704c99242504c409704c0,0x990f3c55415c49555995454494906d2f,0x79fd8f869f59f090970d70d0970d499,0x9f99299022f3c589f02501d269f0901d,0x5d61c55d61c494906d43f3c52715c207,0x55915c994959999599495e8f5815c495,0xc04c0b77f6b04c38f7b3c6490928f8bd,0xf99f02b0c04c893feed899f83f70d28f,0x209bf8fe61cb15c001d2e61c01d2038,0x50e4906d8f3cf61cbbdc15c99093f990,0x49d61c23f29fd15c4960d48fa9f071c5,0x33fd61c53fe15c994987f9999214c495,0xbd502f15c16ed52214c6b04c6bdf95ed,0x2a8d2872f99b7f25314c2314c0611c49,5]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_4 : List (List Nat) := decSt W_tab 362 [0x68059aa7063982,0x281019e6cb543f,0x17537337b62cd,0x16aa0fcfde23,0x68059a7a68aa39,0x68059abda4fcb9,0x498ffc47e031,0x499053bf1769]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_4 : LevelNA s21_T 7 s21_d_7_4 := levelStepA_fast (nl := 292) (nx := s21_x_6) (decHints s21_P 66 [0xa8d07d40e991ea8d52927edb9f29414c,0x222a35c714c599299c9f2029909f271c,0x14c208f2bdf29414cc9fdf3c52125c20,0x4c99508fb9f9919f371c2a225c499228,0x9943f60dfed325c499571]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7 : List (List Nat) := ((s21_d_7_0 ++ s21_d_7_1) ++ (s21_d_7_2 ++ (s21_d_7_3 ++ s21_d_7_4)))
theorem s21_l_7 : LevelNA s21_T 7 s21_d_7 := (LevelNA_append (LevelNA_append s21_l_7_0 s21_l_7_1) (LevelNA_append s21_l_7_2 (LevelNA_append s21_l_7_3 s21_l_7_4)))
def s21_x_7 := toC16 s21_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_7 : 968 = s21_d_7.length := by decide +kernel
def s21_d_8_0 : List (List Nat) := decSt W_tab 362 [0xa007c1d917977c,0x315116eb9cf9f9,0x43fd4e376cd94189,0x3014b97d5b4659,0x43fd505b22c7ab11,0x53f458c7865ec71,0x30479bddff05f1,0x153586a04e1825f51,0x3014b955c36f76,0x30149559b353f0,0x306f0b73f89dd3,0x43fd4e3745416a91,0x28705b6198f391,0x104361bdb57902879,0x44fcc9e90fd4f0b9,0x44ffb99d674882d9,0x33046f4a0a6e19,0x307fe59c1785d0,0x30c965914dd280,0x3014b955c36f93,0x44fcc9e773018421,0x127ec0b8f590d21,0x43fe03037d99e331,0x43fed9dbfbd27559,0x4445f73422cae1d9,0x457caef96c7522e3,0x3a2e89ff712e6461,0x43fe045f5a12ca31,0x3015d139fa1f71,0x30481bb960a4b1,0x153586a84bce3fe11,0x3014755d333bf3,0x3123d7ac031953,0x43fe03037d4be611,0x29252799a36f11,0x46cc7d87a46bdfb1,0x49241b1d0646c2d9,0x46cc7d83d1cb6602,0x43227c8de561d7161,0xe24cf4d954e5ba51,0x33b95b4e83a331,0x321151b088fea2,0x46cc7d87a41de291,0x2f79fabc0756b91,0x43fcee91e9c3ab71,0x301475cb9b32b1,0x4400878cf89b94d9,0x49dbfceeacdf0e99,0x371ff589fed0f4371,0x26fb5fa88691a71,0x4444e226a0303041,0x43fd4e1748c15270,0x440021c81aeba230,0x43fce88ed015ac32,0x43f4e9debdb601f3,0x38a6c4e4c26f4371,0x301475cbc73049,0x2200534d6aed,0x4400878cf8c79271,0x30171116fb1471,0x49dbfceead0b0c31,0x44fcc9a37abf4d31,0xe24af7fcff081a71,0x304757cc483211,0x1535869c0cfcb8b71,0x440021c81aeba270,0x3014755d333bb0,0x301471c91557b2,0x300eca67710313,0x43fcedf638b9cfd1,0x28101a551158d1,0x371ff8b825baa3f79,0x371ff589c1a6ec9c2,0x371ff52f4b8ca7523,0x371f75444a66acae1,0x76b78c3f2853863f1,0x26fbba5e94f7502,0x26fbba1e9bf71f3,0x43fcedf5fbd925ad,0x44fcc9a37bc53edd,0x3014755e872a1d,0x4824451aba517ad9,0xfad8d5b1cd06f6659,0x4494dab28b95aaf0,0x43fcedf5fa853713,0x1a273683b68164861,0x43fcedf5fb0d30d5,0xe24af7fcff421745,0x3014755dbb3545,0xe24b2adf6da31679,0xe24ca5adfba53c59,0x1043566eaf08e58f0,0xe24af251cac34c23,0xe242f3a1b863a1e1,0x43fcedf5fa85371a,0x44454247ee1e4e70,0x304757cbfa3510,0x304753f9a7b862,0x4444e2269fe23321,0x70044abc39bc21,0x43fcedf5fbad2815,0x1535869c0d0a57f85,0x3014755e5b2c85,0x1535869c0cf7d8e70,0x1535869bcfd2b11c2,0x153506565892712e1,0x43fcedf5fa853733,0x43fd4e1748c21699,0x4ef3270a5fc87559,0xfc429a510c6fce359,0x43fd4e1748c165fc,0x447cd8f6f06cb069,0x392eb3fcf525f1e7,0x43fcedf5cb87c900,0x3014755d33ffd9,0x4f03246a8465ca70,0x3014755d333bd5,0xfdac5ef04bd6860f0,0x3014755d334f3c,0x300ec9f9293fa9,0x43fcedf5ca720c67,0x281019e6c99567,0x3009629084f19d,0x43fce88e61cdbe5b,0x280ab27e25475b,0x300eca293c6a2a,0x43f4e9de4f6e1585,0x200c026bc59e85,0x43fd4f2f2a222871,0x3014ba1e867581,0x43fcedf5fa853789,0x43fcedf676ee68c1,0x3014755dad3609,0x43fd4e1748c16fbd,0x443ce3768d8288e1,0x443ce921c19b5999,0x3041b06a77dfd9,0x2871534679b171,0x38a6c4e4542754d9,0x38a6c59470fb3141,0x28101a9345f1c1,0x392eb3fcf54fbb49,0x931ff0cbd9746c61,0x68059aa9da11e1,0xa007c1d9257ead,0xe24ba745eaa4fcb1,0xe24af81de8bf3939,0xe24af81d22d20cc9,0xa0023682867a49,0xa007c1e73ab979,0xe24af82513ced8e1,0xa007e5d5279b01,0xe24af930f67fa611,0xa008f1b7d86831,0xa007c1d9177e11,0xa007c1bfa2e296,0xe24af81cfb3a35d3,0xa007ddbc92f7f3,0xa002365aeea351,0x30149559b3540a,0x3015515ea67fed,0x44002d36dd983cbd,0x3016c11fc8d66d,0x366b133c5f0de793d,0x45bcaa4532cd377d,0x315116bb999a4d,0x43fd1b68d72e592d,0x3014a95a673c0d,0x262abe1505d835bbd,0x1afdb24333b57ed,0x304777cb5e265d,0x1535869e0cee17fbd,0x3014955c872c59,0x43fd1b34edc5435e,0x30147570fe263e,0x303c091c7c768b,0x43fd1b34edc54349,0x283d590a1ccc49,0x43fe03377a71e791,0x43fed9fbfb066801,0x4445f75421fed481,0x457cdc384bea4473,0x3a2eb73e50a385f1,0x44f4cb276537a751,0x262ac9079336b8671,0x6b69609028e8a4981,0x44f4caf36811a5e6,0x1972570804c44ab71,0x11ad2ed8045743591,0x11ac9d9f67d607d71,0x11ad1b112e441d751,0xc7fbbab772df91,0x43fd1c98b5e142b1,0x11ad1b242c302c011,0x3015d9391a2591,0x11ad1e3e15538c1a1,0x153f050f22bed2341,0x11ad3262612cf9941,0x3189bc88e6fec1,0x11ad1b0dee71bd5e6,0x11ad1d872929a2633,0x11ac9d9c2803a7bf1,0x43fd1b34d9fa58c2,0xa9972bef0eedbc581,0x31525e97ac9631,0x43fd38c5a0b6d771,0x262abe27c3ca64231,0x43fec33e751f2366,0x38e89514fa760c91,0x45bcaa59308f4791,0x45bcdd27a18631e1,0x47346c98924f7a01,0x45bcaa4532bf36e1,0x45bcd1b8dee79673,0x2b1c70ce9d62d45f1,0x31513ab79bb6a1,0x325ad1a8b72471,0x315116bb8b99b1,0x45bcaa2533694611,0x1e7cc494fc0cf11,0x43feeaf21ff365e1,0x43fd86c13d468fad,0x3014e16ada2ad5,0x489c318bcd206741,0x262abe1645b456bd1,0x1afd5accc4928d1,0x44450f997c7d5631,0x1535092d865c235f1,0x43fd1b68d7205891,0x43fd1b34d9fa58a6,0x43fd3779c22fffa6,0x44352e4a42cda753,0x38e709504786e8d1,0x43feeb061dc37531,0x3015dd38aa28a1,0x3014e178fd64dd,0x22009f59420d,0x43fd3a7171e81f21,0x489c319fcaf07691,0x43fd26b79a690331]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_8_0 : LevelNA s21_T 8 s21_d_8_0 := levelStepA_fast (nl := 968) (nx := s21_x_7) (decHints s21_P 2695 [0x5d8912d89869d571c8888d6ad980ef3d,0x9591919590e7988899d571c4c6cf3d89,0xc6c52dd9b6d197919fa79b3fb5d79591,0xf52dc3f52d804dd9871d1919ab19b4f0,0x40cc3f8971c971ca9d71d5971d1c6cc3,0x3cb71c3d6c8885cd871dc3f8c6d6a199,0x19896a1919f3d8919896a6bf3d8c3fc0,0x1c0afa79196a6cd196bf3dd71c196a89,0x1ccb79c6d79000afa790792c6c790ae7,0x1959d9199bb7d0f4d7cd798d4ffa79e7,0xf191983d5c6c00d198883d19940c1959,0x989481cd9191989898d19883d93dd9d4,0xfd95bcfd19193a581c89d481c581c6a1,0x7a781c7afa799cd7982cd19481cc0dd9,0x8dfa79781cd92bfaf007afa790796c6c,0xc7cd6a59d397c6ce93cd6a1916d1b0b9,0xa3d39a3de9981ce98a3de4f6a913c981,0xd0f4fb0d0b0bb9d88981cd9b6d398e98,0xcf81c59e81ce81cb8d08d81cd81c084a,0x5ff81c5ad0be81c7e6c940c6bd9ead81,0x369be6c389c8d33a33a3333a33191c82,0xfd95ad3193a3319196196d919f7dce6c,0x193319d919195919598efd19369c0d35,0x85b15f23919940cccdba1969345fd933,0xccd2efd52de6cd939293929223922b6d,0x971d7789755f880fdffd7762d44d891b,0xbf861919d9691c8e23c691c9a71d71d5,0x679fa4979798865f44d691c71db71c85,0x744b6bf9ad7920f0fdfa79e71c15bf79,0x791c83d7720f83d178687791c9a83d77,0xdfa79781c7f900ffa497940f64830f19,0x1c30da3d8aad19ad110f0dd711b30f1f,0x2d10d8902b0b8bf09dcb8981c7992989,0x10d10d5910d10d7089485f064d230706,0xbad0b10dc91c410d8610d619d9b91c9a,0x93d91c04abad34aa2d33d91950fa07c4,0x995a9930d2299199150f24142dd4a36,0xb4d6c45db3db3da5fb3d9922dd52e91c,0xd8b5f33d75f1adecdd7d33d33dcab3df,0x10d89744d44d89c4f88c5f8017cb3d45,0x17c0a1c777a5f5b10d70f44db5f1010d,0x843c191e5f159c94b3dd0a78f5f1a1c6,0xdb3db3dd5fe9773b60f7a3bc5f00dc0d,0xd8c17cb3d45d806f1ad5ddd7d1eb3d45,0xb3dcab3db3d45db3d3e45d33db3d88ca,0x46fd7d36fd7d33d33d26f1ad16fd7d3e,0xad9bfd7d8727cb3db3d45d45d8dad1ad,0x7593a1cb71c77b71c44d5dd2fd88cbf1,0x4a1c550c3a1c7ebf8944d867d97d979a,0x110d46f2fd476f61936f10d06f81cf7,0xd27ceadad6a1c80f4910d10d0a0ab10d,0x50ca0fd0f10dc0f6a1c137c10dab10d6,0x8659d97a1c9a9a7a1cd959789453c195,0x1c8a1ce0fb71c963c88a1c8a1c19c63c,0x1cba1c00d3aaa1c3a00dd91983cf0b7a,0x37c8aa1c62dc0f4a39bfca1ccada2dba,0x4910d10d7a0da1c07a4cf64801fca1c5,0x1c637c10dda1c62de27cbacbfea1c90f,0x913915cf732d7df76b56f51f71b01fea,0x1c62d9929f27c5a66f0b1c6dd30d7dfe,0x3f5f673c0fd70f0b11f0b1c737c7df1b,0x6fb9192b1c4acf689209d11fd4dd773c,0xd0b47d4b1c14a3b93b9b9a2d47db9d98,0xbaf9ba40d491af95d6c64f94f9b9b97d,0x7b1c5989605f059f9f97dd81a6b1c1f9,0x9ab1c9a7b1c7b1c89599b1c05f8b1c59,0xb1cab1c347c7b1c9b1cbb1c176fd966d,0x7489194194431f890776ff81c78dd1b8,0xf73c65d49d1e73c88d89998dd29ac6c3,0x9720c3e6ca7d44d720c598965d8965d8,0xebd962d8619d9283cdb1ca6f9a65d895,0xcf0a95d8c6f44ddb1cc47c65d720cbcf,0xf7a46df47c3c0d89d11918cf72da6d1b,0xd91f0a0ea66d81f7172161fe956df9c6,0x693ccf018d1e32ad1a1f36036949ea18,0xb9c0f3369693e0d333ea0fd0fdf6f33,0x1d0f61d50dd1f1657cc1f369357c3e0d,0x2299ad23d55228d6c22250dbdd1857c,0x10d10d895910d5989892c1f5457c261d,0x1ca57c10d0c1c10d662d8619d9fb1c9a,0x71ecfe94adcf00dc0d419ecf10ddcffb,0xba11d93d062d18964597895971950d74,0x1593c86598979ad959d9f770e19395a0,0xd87890e198693c1c1c81c1c7791f1c1c,0x1c5c1cf1f19a1f5c1c8619194c1c9a43,0x1d7c1c54d93d3fd8973c0d19802f194c,0xf3fd35f0e11dd9fd3ff1f71f341c11d1,0x93c7afcf364837f11d7c1c11d1916dcc,0x37f019f6d3332cdf902f036949baf6d6,0xff0f1f6ff2d1ddd57f197a1c1edd3693,0xa8cd9929cbda9c1c30d5af2de1fe9812,0xfd22f333eddda9c1cda47f3919efd0ed,0x67c3b1d0c1d8b01f69693b1d33ba1fd1,0x2bdb942fc1fb911ff0d80bdb980ed693,0xd2dd02dbc1cf1ddaf7ddada5a09d09d8,0x81ed452f05f0edbc1c467cdaeb39c1,0xc081d50df94cf40f03d09490081ded6c,0x2f921f91d3bdf8df9677c09b22f09567,0xd390fcd41d552fd6c2229224bdf9877c,0x9cc1c0ad1917f15a167f10ed5667c291,0x8cc1cc67ce83c119d9191959fb119195,0x979a32dbdd7df5bd13b3c595a3ed19d9,0x19e932d8b0bdec1c732d7d1f62d7867d,0xb3c42959705f215cf50d5bd1a77c71df,0xdd8fc1c50e2a50d05f0e6c250d2c946,0x1bdfc1c767c2a50d02fc1c151f47b3c,0x918cc1c39cc1c0ad913c9b3c087c150d,0xb77f87f39eb12f5a8cc1cf67c19dcd13,0xc32d57d79929aad5aec1c30d32d85ed1,0x93981f6caad6ed913ce97b2bdec1c267,0x87c2e6c250d6bd12a187cd4d9997f992,0x2a50d50dfc1c990c3c1dd8fc1c52a2a7,0x3dcae9fca2d1c72ff3d2be8dfc1c967c,0x8888bdff3de9f87edcae9fca8882f2ef,0xc69dcdf52dc2f52d6ad9e3fe3f64d64d,0xd1c9ed6d1c2e198ed1919c7f1904d5d1,0xa52d6a6ad96ad95d1c1cd1918f19d2f5,0xd3c5d1c38f6d1c2e6a28f6a6ad7f52d6,0xd0a6a0a6aaed7d1c95d0a0a58f6a6a84,0x8bed7d1c7bd8d1c0a6a0a6acdf6a6a7e,0x199df72d1972d6a9d1ca6d72d72d6a6a,0x196ae2f199d1cced72d4b72d19196a0e,0xfd0d2b9edad1cd0df9fd0d8ad1c0ef3d,0xe19d919888f2fad1cf9fd91b7bdd0df9,0xdd919bed191908f00d1900d8dd1c99d1,0x1c46dca7c3e3c7a7a19868fdd1cf2f93,0x7a0af7a2b18ffd1c6cd92f7a0af7a8fd,0xe1c56dd95a1e6a82b68ffd1cfdf0afd9,0xfd3c3e1cd96ae96ae96a6aa2fe96ae92,0xdd90e19894e1c98f19895a1b2e3c2e1c,0x194e1c0e3c4fdd96a6a19b2f6a4e1c66,0xe42d987ccaf3fca13f42df3f42d5a03f,0xf42d42df3ffa82fa8fc9c9caded42d80,0xffaa9fe3cfa0c8f1e42d76dde3cfa8b8,0x9a87ccbd1b7cd8ffa0f3c76d42d42df3,0x79aaae1c799e1c79a982f3c82f3bdedc,0x9be1c70de8f798c90e79597959ae1c2e,0xed71daab87c80d79d8bd70d799e1cfa7,0xdce1c80dca0e79d2b7c71df8fc7fcae,0x8f3cc9a8f1e71d5971d5971dc87c79d8,0x9d89bd70d0d7fce1cca2bca80d2f3c88,0x8d79f8faa38d9dd8819fce1cdf3c71d7,0x8de9f70d0a90a9a9c938d5938d5938d3,0x79d87c790ec4dfa79a9a9bbd9dd53f3,0xa79c4da99bd7907ed79fa09fa0e79079,0x42d42d70d7b09faa0ee1cfed7949f8bf,0x2d842d842df87c0ec5d42d842d42de2d,0x604cdbabc5de2dfa2bdf3cfa09bdf0e4,0xd904c5980d1af83d3bca69f80d704cfa,0xb7c83da9c04c70d0caa1db04cc979f83,0x3da1de2d49f08fb8f0e83d097c0ea1d3,0x97c0e55dfa7993f07979899fa1d604c8,0x955de2d1b43f92ffa09fa79790790791,0x297c51d8214ca980da9fca1b99febfa7,0x8b9fa9e1d414c51dfeda929fa2fa3d39,0xde3ca3da3d39a3d39a3d0e51d5b7ca3d,0x3f0be04ce1d704ca3d51de2d8bd2d8f5,0xfd777b1919814c7744d71919714c77c,0xa14c40664d914c81f1ca3d09d791fd79,0x59ae1c992298d91c40448a14c3f1c406,0xa35de14c6a6a43d2af7872af48c14c79,0x971d71d6a71b0e2af6f1c71d8f14c6a6,0x4c224c25d6a192af6f1c124c6f1c71d5,0xaf89624cd93af88324c86f1c71d2afa1,0x3af9f1c71d824c71d6a35d724c6a43d3,0xc9a9f1c71d5971d71d6ad9af1c2b890e,0xf8b24c5931d866a893af89d98924c9f1,0xc1abf14c6a6abf1c88d24c89f1c71d3a,0x27dfa7914b224c6a6a27daa2bc24ccf1,0xa1024c796cb79fa49fa7907979cb790e,0xc874b1c1711bf79134c5fdfa7927d790,0xf1c534c1f98bdbf6cd5d6c6b1c80b134,0xc524cff1c634c712b891bf1f24c6a6ae,0x919fa797834c7977797971f9d734c002,0x2c6862b734cf9d6e3fa34c8102c4af77,0x67d79602c7791919c34c77502c4af830,0x94af8902c479802c0a7731d834c19877,0xce34c479602cfa79b02c4acd4eb401e7,0x2c9ac14cf34c59080cb5de8f77899c6,0x2c044cd02c4acd86acd61919d9c02cc,0x2c401d044c798c9592e798144c467dc,0x6c9919912be34c414abf01d79802cfae,0x12cabff02c49930d9939180cb6d8bdac,0xc94dd1d771d19eed71d7112c99995af0,0x4f497cd08c0ed1dbc6c444c8edd1d697,0x1d0ba34c31d31dc2f544ceed714c14db,0xdb34c212c888944c94d844cd1d8644c3,0x44c8719f8f7778d44c19644c76d1c4f9,0xc597ceac9d78054c19312cf44c777874,0xd844c797cc0ddfd7d9dd44ccdf0a744,0x4d054cd2f897cc7d1d9e2d89f44c9edd,0x97cbae9d254c1919944c77412c7152d0,0x2ce9c44c5a4cd354c7154c18f7ab44c9,0xe71d78971dc3f112c23f454c71d82b11,0x2c8654c5944d8619d933f554c712c9a0,0xd94d2ed1dcc6c88854c512c712c71d11,0x1d124c23f454c14da9da97cd1d328c94,0x64cd1d8e54c31d8c54c28f94db54c1ed,0x4d94d94d3ed1d31d0ed1d888164c94d0,0x4dd1d1e94de14c14d914c14d33f564c1,0xdb64c14dd1dd1d88864c31d31d8664c9,0x54c274c912c04d812c88888c64c94d94,0x9d374c212cd54c6b212c374c812c52dc,0x8686474c0a864cc38ceac9dd]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
def s21_d_8_1 : List (List Nat) := decSt W_tab 362 [0x30478bc9203671,0x1535869f4cca38fd1,0xeff52b135132d1,0x3014a95a593b71,0x43fd3779c22fffc6,0x3014755d333b86,0x43fd3779c22fff93,0x30584df0e732d3,0x43fd3779c22fff91,0x28599dde878891,0x262ac1432cc3c5621,0x33978b0199bce1,0x262abe1505d755b21,0x262ac08c4099dbab3,0x262a40a13f73e1071,0x1afdb24332d5751,0x262abe1305e1f6a53,0x1afdb2030c77bf3,0x3216f92ba1f031,0x3315653ee60d11,0x153589cc33d9a7a21,0x43fd26839d4301c6,0x38f6ea6b84109631,0x32171d27b20bc1,0x483c742d5f6b65e1,0x3315893af628a1,0x304777cb5025c1,0x44450f657f5754c6,0x304757cbfa3506,0x303c0908b18beb,0x44450f657f5754b1,0x7031899baeddb1,0x43fd1cb8b2615b31,0x153586b44a7e49111,0x3015f9359a3e11,0x1535869e0ced37f21,0x1535869c0cf7d8e66,0x1535891547afbdeb3,0x1535092a4689c3471,0x43fd1b34d9fa58c3,0x43fd1b34d9f866c6,0x3014755d3149a6,0x303c0908af99f3,0x43fd1b34d9f866b1,0x283d58f64fefb1,0x43fd1b34da945169,0x4b93b4e29ea09501,0xaff320bbac4587801,0x4434e4c64b0fa605,0x38e6bfcc4fc8e783,0x43fcedf6a42bef56,0x3014755dcd3449,0x4b93b4c29f4aa2e6,0x3014755d333bc9,0xaff320b9ac50285e6,0x43fcedf5ca71fe45,0x300ec9f9293185,0x43fcedf5ca71fe43,0x281019e6c98743,0x43fd1b34d9fa5964,0x43fd1b34d9fa587a,0x38e6bfcc4fc8cca5,0x4434e4c64b0f8c18,0x4434e4c64b0f8b2e,0x303c0908b18bba,0x4434e4c64b0f8b25,0x6006ea67671425,0x43fd1b34da1a5815,0x43fd1b34d9fa591b,0x43fe74171e228291,0x30158941d9e851,0x443d10b56cf7aa71,0x443ce941c0cf4c41,0x3041d069abd281,0x38e6bfcc7d0847b9,0x38e6bfcc4fc8ca7b,0x3ace9cffc01cd2f1,0x29963b3a7a0b91,0x38e6bfcc4fc8ca7d,0x93201e0ab8e98df1,0x6832d9894f3371,0xe24b636d4060412d,0x4495e4717b35102d,0x311e344cd2a0ad,0x46f67aa841ddded,0x307fe5afc0711a,0x30147570fe265b,0x4494dab29f6095a9,0xbffcd6bbb81ea9,0x11ad2ba9dd6ad3bf1,0x4498252262a0c8b1,0x11ad4fb4ebe26f3b1,0x335ee5343e5931,0x11ad21c4f25de20c2,0x11ad1b0dee71bd603,0x11b61994031d5ce51,0x4494dab28b95ab22,0xe24b63913c625d81,0x104361ce70a2f96c1,0xe24c01bbee4b8371,0x44975f40092936d1,0xe24d7c8a7c4da951,0x329902dac6c751,0xe24b636d40524091,0xe24b63693dec6533,0x1043566eaf08e5903,0xe2dae05e497415d1,0x4494dab28b95ab0a,0x3080099805a1d2,0x304757cbfa3523,0x44950d94fa5ca471,0xc02fb916b42d71,0x48ac9a3c3421ee31,0x4bac1c431801c631,0x4495e4717b270f91,0x4495e47178513742,0x44fcc9a37a715077,0x110f34f883905aed1,0x48ad388ae21b2fb1,0x33648c95e2add1,0x4bacba91c5fb07b1,0x32fec7b854ba91,0x311e344cc4a011,0x311e3449eec7c2,0x311e304a5ec4b3,0x4824451aba2f7bb7,0x3014755d333bb7,0x4574b5f48e0c49d1,0x19fd818aa63d2d1,0x46f67aa840fdd51,0x46f67aa813a0502,0x307fe59bf39482,0x3014755d3149c3,0x4494dab28b93b911,0xbffcd6a7eb4211,0x307fdd99ffb1bd,0x3014755d334f4f,0x4494daae892fd95b,0xbffcd2a587625b,0x4494d507278b8625,0xbff72b43e30f25,0x3014755d33e939,0x3014755e0f30ad,0x43fcedf5ca722745,0x281019e6c9b045,0x4494dab28bb5aa75,0x44fcc9a37a716dbd,0x449507ed98b84fd1,0x4494dab28b95abc6,0x45e4a3958f479951,0x10f7b8789a2aac379,0x1a273683b382ce749,0xc02a11b50fd8d1,0x10f7b8789756b4686,0x20fc5b9ab9f2251,0xe24af7fd758b9ee5,0x58f386d1991ceed,0xa007c1c286bbbf,0xb803f5f5b5d5bd,0xb804dddc56875d,0xb803d1f995b9c9,0xb803d20a8ccc1a,0xb803ce0afcc90b,0xb7fe26a9587469,0x30147570fe2662,0xe24ba745d40639c3,0x104361633c3049b42,0x105253f8d17c44c51,0x44f4caf36811a60a,0x3015a93e5a0123,0x233031c05843,0xa007c1c2792ec5,0xe24af7fcfeba9147,0xa007bdc0135367,0xe24c83c5b40f1dd1,0x104356712ec2e7772,0xe24c83e9b01f3961,0xb803f5f5a7d521,0xb803f5f2d1fcd2,0xb803cdf731de6b,0xe252cf1d680153f1,0x1043567fad2cf2912,0x1043d44be9e2ab141,0xb804dddc4886c1,0xb804ddd972ae72,0xa007bdc012dffd,0x230c32da62b2,0x197237cf763b1,0xb803d1f6bfef82,0xb803cdf72fec73,0xb7fe26958b97d1,0x3014755d3149ca,0xb803d1f6c1e168,0x2200502995a8,0x1043566e6ee28875d,0xb803c9f4cc0cbd,0xb7fe229327b81b,0x3014755d334f56,0x1043566eaf08e58da,0x1043566eaf08e5901,0x1042d628f7a2489e5,0x43fcedf5ca71e39e,0x10435613f8c84342e,0xb803cdf731de3a,0x10435613f8c843455,0xb803cdf731de61,0x21fc509992a1,0xb7f87b318364e5,0x300ec9f92916de,0x3014755d341679,0x22017367a8a1,0x3014755e2b2f25,0x243415511f01,0x301551484db8d9,0x267bcf5da199fd9,0x44002d175505cce5,0x43fcee9ecd3d30ed,0x3014766f883b3d,0x7dc85ca468b3531e5,0x43fe24efdaf0cd0a,0x30147570fe268a,0x3015195f0ea3ba,0x43fcee9dceb31bd9,0x2810c1eb0aa4d9,0x267bcf5eabab59a,0x267b74a89865de9,0x30147570fe26e5,0x222460049bea,0x304757dfc51fc9,0x4f3771872249,0xeffaa28b2a73da,0xeff4f729f61c29,0x30147570fe267b,0x220063f49426,0x22004d53f2f2,0x22144b23d66d,0x30148d57bd7f4b,0x1c6ce97f81cb,0x3014755a5d98c1,0x1c54ec1f9b41]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_8_1 : LevelNA s21_T 8 s21_d_8_1 := levelStepA_fast (nl := 968) (nx := s21_x_7) (decHints s21_P 3798 [0xbd6ac9dd38cea6fdea10ec9db12cdc6c,0x12c9be54cb12c49b12cf14c654c0c6d9,0xb12c674cc9dacd66a6fd574c0a6b0a1b,0xe12cec6c6af4da64c6a53dd9d88774c8,0xf54ce12ca14c754cb7d09f7f12c0ed9d,0xe71d88b74c8e12ca74cd9d619d9de12c,0xcdfdc0d122cc0dd0d0edfd022c71d591,0xdfdd0dc0d022c9b064c022cc9022cb97,0xc8022cdfd31d2b674c01d038f122cd0d,0x89c7dc7d164c222cc7d76a31d6a88e74,0x4c8689d9222c322c9a9a322c184c592b,0x2c324c5cd19fc97c1ec7d322cfc6c728,0x2ce74cc7d31d2b774c4d3c222c322c32,0x4c867ae64cbae9dbbf6488384c222c32,0x22c6b7a0ee9d422c1d6c88784c645bc7,0x422c49422cdbf954c0faf43fd97c8ba5,0xce9d31d48f522c7a7b7aba422cab364c,0x4c6a5a4cdb84c76a6a4b484c8422cf74,0x84c763d196a622cc84c76a974c6ae907,0x959d29f5a822c5a10e4cd622c2d6c88d,0x929e98be91bb464c622c30d622ca54c3,0x77d44cd6f3b584c0b622c084c4cd31d9,0x9fa7970a1e44c7687498701979774d87,0x22c1154ccdd194c79f44cb1f094c7971,0x2cf9f101d08a08a8ac95938d38d094ca,0x49f90bbd64f94f986648a8a294cb1fb2,0xc891989fa79f9f9cddc22c294c0af1f9,0x9ea19474c89689619194919791979e97,0x79a7597919797394c197919fa79d22cd,0x64594ce22c494c77919fa79714798676,0x9494c29394cb58c61d04f87e0d86694c,0x9fa491e79f97c0ad22c0a79fa79e34c2,0xd8994c79894cfa79d22cea574c660a67,0x4c7986dfa79d22c1acdfa497902e7986,0x7bd79fa09fa0a7c790e15dfa01e798b9,0xaeae94c79d94c18d9b15d0a8a674c790,0xc180a4c60ae0d132c49f94c0ea48dfb0,0x4c132cd4f49f1a7c068c0ee0d132c6d6,0xd7960e79896fe0d132cd94cfb0abed89,0xcedffa49fa79079792a7c0ed6dfa7981,0xd5a4c15b0a0b96fe3dfa79d6d0af9874,0xd6c04f50d6a4c16a6a1974c6a6a61d50,0x32c5232c9ad27cdfed268c0e61d232c8,0x9d841f23d232ce94c61d0a6cf29a94c2,0xbf504c6a2b890ef9d332c9d6cd9df9df,0x31d866a89d9332c9a332c034c7a4c590,0xca74c532c889a4c8332c8a4cf9d594c6,0x2c14aa4cc74c732c81d632c47101d8a4,0x83d73dd0dc0dd74c932c50d741ba4c83,0x3d8aca4c01d0d0d73da32cc9c0d3fd59,0x3d7aad94cf2fa32c5a7c0e73da32c0e8,0xc0ed5dfa01e79e6f0798da4c73da32c7,0xf6d3bd5d7aaa294cf74cfdffa09fa6a7,0x4cfd3c7a7c82d81b4c8ac0dd0d1bda4c,0xb32c391ea3d83b4c8af2d82de94c8a08,0xf2db32c82de9aaabf2b32c5b32c0e82d,0xc64d32c79598971969fc32cd970bea4c,0xc777fbe95afb7aba7931d18919d97e32,0x1979fd70c83dd95975b4c1919904cc32,0x3dc32cf94c17b4c8666b4c8959d70c9a,0xc9aab4c5977d32c788b4cc32cd70caa8,0xa4c771a4c0e19c04c758d87778687f32,0x1d8664db4c19877e32c78bb4c19f32cc,0xbb4c7ab1d242c498b4c0ba96deb4c64b,0x68f242c98d99f9a7c0eb1d242cad6cf9,0xc4c800dc7d1fb4cb1d242cda4cfb7a7,0x4c26df0d584c141f2e3caa7cf0d1cb4c,0xd6c9929e9f0d442c30d9b4c395a26d1c,0x2cea4cfbe97442cb9de04c0ef0d442cb,0xbbf8681d741982c4c74542cfb4cf0d44,0x4c4c85c4cc88c542c79994b91d299979,0x6c4df48c4c82df098c784c81d647c4c4,0x42c334c40f09cd93fba7c0e81d642ced,0xce6f81d50df98884c254c3e3c642c496,0xa7c91d62f5dff96b7a79cbeb4c03d642,0xd6c29996dff941d91d4a4cf9a84c88fd,0x87a742c5742cfcd23ada3f0e91d742cf,0xfc4cd9a9f57d89fb4c41d742c0b4c91d,0x63da7f6a6a16a6a842c0d4c2b89c84c7,0x79a875919214c763d87776a4c4cd6a6a,0x6a6a63d5df719942c1b4c75a4c8b7868,0x29d9e2daa894b61d1d84c6a6a50da7f1,0xcd314c6a1e50ddbd0e6c7be84c42d4c4,0x4d4c6aa0ddbddbd5dbd534c3d4c0dd23,0x4ca0ddbd2b4c50d0a04f12bb84c354c4,0xbe9aad6d4c5a414c57de9adf10b81d0c,0x2c1e6cad4c6a6a63d8d4c842c887d4c7,0x29942c30d942caad39913cb9f0e63d94,0x42cbd4c16dfcb4c63d942c3b4c0ad799,0x6aadf6a99cd4c99eb5a24da3de950d1b,0x1dd2e4fc9f1e50ddbd2e6cad4c19d4c1,0xb4c50d50d99ed4ca0ddbddbd5dbddd4c,0xf70dfd4c00addd42cca9b1c4ca0ddbd4,0x914f10d10dc4d0ca10d10d70d010d014,0xdca010d08a8c80d34dc90e10d5910d5,0x91a1a8dfaa8c10d1e4c34d10dc4d10d1,0x1aee1c1a70d80d70d80d70dc91a591a5,0x33a33a052c2e380d9e1c70da91a4e4c8,0x4ccae7fda8c3693a1d01b1e4c3696933,0x333a970d80d70d0369c98e4c370d597e,0x4f70da970d89e4c336935e4c02e3152c,0x23923924f2e26afa98be4ca98df22392,0x10d05914f1b8c2e7f5251d08bde1d552,0x934d9a10d5910d10d6890e10d05914f6,0xee4c34d10d27ddb410d10d89610d619d,0x2c141f4c4aee4c33a052c0f4c7b8c10d,0xd4ddf0a3924f41410f4c293924f5b315,0xe72d4e6c72d172d168910d10a174d74,0xd19d9352c9a3f4c59111cfd4c6894b89,0x5f4c67d352c4f4c0bd94ddf89672d667,0x3ba1445f4c7a401d4f4c0d0d7f4ceb8c,0xd69691e300d3ea602c414717f4c29e9,0x64694930af4c49f4c0c8c3693e0d6b9e,0x99161d414bf4c336938f4c6ba3331438,0x9f4c5261d6e34c23d5522292e9234f14,0x301d0467d667d89010d610d14f3c8c29,0x34d9a1e10d0890e10d14f2944991d94a,0xf4c34d10d452cdb410d10d8610d619d9,0x2c7d02c710dd22c67d0aff4c6c8c10dd,0x6767d97d979a759211cb8d0e4cd02cd0,0xe10d205c7105c86d552c005c789486d8,0xd010d08c8cc0d34d8b15d0d0d10d591,0x919505ccc8c10d305c34d15d410d10dd,0xca2ddf4c3a311c1e4ce0d300de0dc8dd,0x5c652c305ce0d44ae0d00dea8bea652,0xd010d752c67a10d44861e4805cfc8c6,0xc1d8c605c34d10d752c49c8cba34d491,0xd9e3d66d9852c9ab05c59789e3d44a05,0x2c405c705c4990ee3d511c25f2e4c499,0x1dae6c4994463f761d1441b905ce3d85,0xd1ac8c5a952c30dff4c39611c8df2916,0x91a1a4d8c0b805c952c505c61d4e9161,0xa73f40d532c41a01dc0d01dc0d01dc95,0x4b94aa2d4a3a4e4cd9f05c4a1901d8a1,0x9333a1e3c0d802c1bb94aa52c73f632c,0xd593115c8d8c36973dc2d09b305c3696,0x939f403e38a01dc0d01d0369c9215cd0,0x259f8a415c8a505c201d8a01d315c336,0xdbd8c2115c582de90abff2d5522391e,0x6c2d4a605c4a691e3ba902c4a00d3330,0xb71fc52c54dfd8c11d89789f4a693b1d,0x4c71f96d711c45f5e4cd3f71f93d71fb,0xf4c1bb94a815c71f96dc52c39f4b3f8f,0xce7ff0df0df7d5a5af83fb9915cb9db9,0x9fd52c115cfbe9c2dd52cf1d2ddda811,0xe929229e9dbf92999a05c994f960e8c8,0x59e52c479989f5291de969941d9951e2,0x7af4c911c6ad7e4c1b15c2b8968979a7,0xf4c43198e4c693789c15c48f52c215c7,0x15c436903fd8c31d15cd9593659699a1,0xe15c39c15ce999c05c1bf4c1994e3d4e,0x49941da11cccd9e4c5a992999162c30d,0x5ce94f15c6f7f9941d162c315c815c5a,0x5c61d34f30d394189163f29124f41402,0xc99991125c99325ce999225c29be4c12,0x9199a0d9959999224f992ce4c99e91f6,0x6c0e99e99999915c262c415c50d4991e,0x95a9930d9930d993999bba8d6af50d2f,0x88425cc9ca72f999983f362c59f50d49,0xda980da980dce8c40d40da9a87c09a9,0xfe9fa9a940d7af40d40dcbd70d040d04,0xda9a9ce1ca9321ca965da965da965de9,0xa9a9a25cce1c925c65de9fa9825ca913,0x8da908d40d091a01a01a1aa9c4dd87c,0xa01a1aa9c4de87ca9a91a8af81ac4da9,0x25c81ac4d1aa90f8ca9462c40d091a01,0xd40dc5dc5df87cc940d84d40da9a91ac,0xd0940d53fe6d1f8ce6d40dc940dc940,0xdd7f8ce25c40dd25c40dc5d84d40d094,0xd3a47d3a47d47da1da1d80d8035c9dd9,0xd25c47da1d84d4e4c3c25c32b7af6947,0xa55d55d197c08635c1a535c1acf8c83b,0xa55d84dbbdd8d2f8cd8d40d091a01a01,0xba939aaf297cca1ea9ca109c4b235c81,0xcaaf51d84deb2eb2a9e1da9e1da95a9e,0xc35c7fda959309ca35ca9caa93b3be25,0x7fdb2f80da9e35c70da90e1da9d35cc9,0xa9935ce1df25c7fd435c80da9a9e1da9,0x2d404809c1229862c4a33f35c113d13d,0xfbaf13d844f0e13d65d13d0e4b8972d7,0xd113d13d6fdbaf13d72d2e1196fd19e3,0xd13d196fd825cbaf13d110e72d193e72,0xd72d72d3e1196fd11baf13d196fd1113,0xf0e65d11245c13d6fd19bafbaf145c13,0xf18a145c8a13d8a8a122c8a321cf9ff9,0x9cf9f913d1c09c8a8a345c122cb62cf9,0xcf9c62cf913da25c0af0aff9e09cf9d0,0x810a58ff9f9522cc62c345c0af1f9522,0x8a15d0a7c01a1a10a0aaedb93745c10a,0x8a8a1a845c40d15d18a18d8a18d40d09,0xe0d1b969b938afb98bea945cb9d6fd6f,0xd2a7c81df91af91ab9b9a45cd62c845c,0xc81ad6d1f9e3df9e3d40d491a01af9d6,0xa1a174d74db9b45c167d8172df9f9a45,0xd11a8a909c8ae62c40d098a15d3a7c01,0xd74dd45cb974d74d8a8a1ac45c40d15,0x19cf62cc45ce0d1d6fb969b93c25cb9e,0x172cf9245cf93bfe2f4f9072cf9b9b96,0x74df9f9e3d8172ce45c1f9e3df949f90,0x4de0d3369693374d74d3374d74d3374d,0x5cb933696933e0de0d633ea3b9696e37,0x1e295529292e2299b61d61d55228e1f4,0x5cb1fb1f2929f45c6e0c552261d61d81,0x5c3845c372c6973dbb3a47d47dc0d805,0x555cc19c8255c372c73d22db0d73f3c4,0xcf6d40d09d5dd5d6a7c01a1a08655c1a,0xd129c4b255c40dd5d7ab0d294cf6db09,0xf2d8af2d8a57a7c39aafaafd0d0e8ad0,0xd598a8a3b355c572c82d1b0d8a28a28a,0x55c01d8a0f2d8a672cc9329ca55c8ad0,0x672c455c1c0d8a8af2d0e3c7fdc0d8ac,0xb9b98fd8e7d035cb958d22d8a955cf2d,0x9b9b9d55c8fd055c58d1b9d45cb9b45c,0xd4e58d22d19f55c198fd19e55c1922d1,0x5cb90e8fd8e7df35ce7d135c8fde7d22,0x65c8fd8fd155ce7d58d58d119b90b74,0xcdd38465c4a365c4a3065c34a265cb98,0x2d872c697dd3235cb1d7bba2bd55ccdd,0xc00d0eb900df29c665c872c255cfb7a2,0x902db9f1db9da335c5a265cb9a22ca22,0x4fd7b9665c972c355cf0d122db9f45cb,0xfd3f341c0add3fa72c54d039c11d8989,0x112dd3fd3f26d435c4fd93dd3f139c71,0x5c861a03d8a65cd3f765c26da72c455c,0x3d648d65c86439c64992941d19941a44,0x903df949f90f9535cf981dba7c8f65c0,0x545c1af9f9365cb72c555c81d1f903df,0x645cf9bcdf940df91a635cf981d78ff9,0x81d1a866e4f9f9465cc72c655c81d1f9,0x2c40df91a783c1a735c81af91e81d40d,0x72c40d755c1a81d81d44f9bcdf940dc7,0x175cf9997af9f97af9175cf9565cbcdc,0xc91d17af941df941df95f929afda7c29,0xc0b39c275cf97a66f94f9665cd72c855,0xf941d935c03ff9baf941df9e72c49475,0x74fd74fd74fdf941de72c955c765c1ba,0xa55c771a35c2b898678979a7fb1174fd,0xaf1170ad70ad70ad70ad1275c63df72c,0xafcaf19caf11045c9cf199cfb35ccafc,0xd19cafcafb55c9cf0ad72e119d39c11c,0x9a119c35c182c7fd98f789115bc65c22,0xc8182cadd7fd039c11d9db861959182c,0xe21c114419a0d382c382c81fe21c1475,0x641144114419a0d114419a0de35c382c,0x44a0d19382c382cc55ce21c139c482c8,0x80dca80d76dc9c9f3ff3fca13f8f3f11,0x9675c76de39cc9f3f09425c76dce8cca,0xa8875c09c8fc9c9cbdcacbd1b7c775c0,0x75c09b75c249cc9cbd0909425ccacbdc,0x5934d59582cc9ca4b875ccac9ca76d8c,0xd0749c80d975c34dca582ccac91e34d,0x34d185c849c34d34d582c34d34d525c7,0xc698485ccadb80d385c0976de75c285c,0x9ce3c675ca9685c70d0c96980de6d682,0xd0e76d885c1e69785cc969e6da75c1e6,0xa1dc9697af185c693b75c69690ea1d80,0xd8c85ca9c9b85c259c985c69f49c6969,0xd51d8095ca95f85c659c5a94bc75c551,0x5c059c5551dc952d8fe1d775c55b7c51,0x36933e697afa1db75c80d782c782c598,0xdc75cc90ea9c9a98395c0e69295cc969,0x95c55b59cc9eb2eb2a9e1d5449c5a951,0x70da90d59c80d5a9c3d5a9595ccaa953,0x5c59cc9a9a955549ca95d75cc9a9695c,0x3308d08d3308d08d3308d08da95495c5,0x33795cf80c0369695e38aff80c336969,0x9ca9509b95c2a90a95ca98895c336969,0x52069ca9751ca952e2a9090c60d2a926,0x2260d2469ca95a9d95c22c95ceb2895c,0xc5522169c090c02e2554e2fed090c552,0x33a33a3334e4ca1d80d982c22995c751,0x2a901a5c2a98f95c3693e95c0336969,0x2f95c52769c0a9e1da952392392a951d,0xd270da69c80d5c93a5c270d592a5cca2,0x11d11da1da1d220a5c52869c02e20260,0x795c20d295c2b20d83e11d5ea1d3e1af,0x885a5c20d4a5c811d11d80d3bcaa1d5b,0xc5e69a2d1e69e6de6d1e69e6de6d6969,0x5c1e694a5c290c80d69c97e69d25c290,0x933d8dd8d696933d8dd8d3aa5c7e388a,0x5a5c890c0380d36969333235c890c696,0xdaea5c3ada5ca1d80de1d8ba5c696933,0xeda335cabe1de1d881b5c30b5c69fa5c,0xb8a5cda6a5c30d4b8895c90d395ce4d2,0xc90d6b5ce4d5b5cdada4b5cabe1de1d1,0x4d0edae7f7bf985c7bfdada5ee1d87b5,0x5ce4ddada7a5c7bf30de1d80de1d92de,0x6dbb5c5ab5cc99b5cc5dc95ca5c90d9a,0xe5e25c390c5530d5db5c5cb5c09189ce,0xc390c5558a5c5079c30d1e56f8c421c2,0x3e530d1e50c5c55689c421cfb5c55eb5,0xc421c55179c390c30d5c97e5704c390c,0x559a5]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
def s21_d_8_2 : List (List Nat) := decSt W_tab 362 [0x21fc64647d52,0x300ee5f6192c15,0x16c587db2e95,0x43fcee11c78beb39,0x30147570fe43d5,0x301475711e2469,0x2200530d850d,0x43fcefe9aa641a09,0x301476beb3e69d,0x443ce921d54444e9,0x3041b07e20cb29,0x3041b46cc9bc4d,0x22204f8d86ed,0x281035e3e37439,0x1c5502e026e9,0x28120dc6bba309,0x680b45f19bcde9,0x49900fe2cda9,0x4bf5a8b38f6ab82,0x30c3be2fa9918e,0x44f4caef65abd45b,0x11fed1382035d5b,0x44f4caf36811c37d,0x44f4f82e75344ad1,0x470c7308371b3491,0x1972543413ce628c9,0x1201a52918bd3d1,0x337952c5372bd91,0xc8015617915152,0xf0660eb691d0e2,0xc80239fea1ffe2,0x2308334a5fa2,0x1917c1b530f11,0xc801321b81498e,0xc8012a198b613d,0xc7fb82b7e70c9b,0x3014715acd6a2c,0xc8012e1bf132ba,0x8d688fcbda5a,0xc8012e1bf13306,0x21fc509992c6,0xc7f5db5642b965,0x300ec9f92916f6,0xc828c5c9d55fd1,0x8d8c8eb1cf91,0x3014755d344f09,0x242c163118e1,0x31a03e0fb26222,0x3014755d333bc0,0x462c97c634a49591,0x257b9ea50fc1e91,0xeffac6736fa492,0x30149d58d36dbe,0x43fd267f9add303b,0x2848a3b734b93b,0x43fd26839d431f5d,0x3041d868cbd8a1,0x38f6bd2c74b21389,0x683e284c97dcb1,0x49b7fa8ddb21,0x483dcd17a2b39621,0x31a0620bc27db2,0x46d4af1a254486e0,0x304757cbfa3560,0x462ccaa8a36b8f31,0x257ecccbfc31831,0x22244c39c4de,0x22244c37bf52,0x21f84e33c135,0x304753c994637b,0x4f335b5665fb,0x304757cbf84331,0x4f375dba45b1,0x300ec9f92965d5,0x16a98aeb6855,0x304757cbfa529d,0x304757cc1a3495,0x70044a8c505b09,0x70044ab965e3b9,0xeffaa2775f9cce,0xeffaa2775d9742,0xeffa9a7569b47d,0xeff4f313c55fdb,0x3014715acd6a2d,0xeff4f716293f91,0x3014755d3149e3,0xefef4bb2210ca5,0xeff4f7164b30f5,0x3014755d3417e3,0x3014755e7b2ac5,0x22005043a23a,0x3014715ae96855,0x21f84e4fbf75,0x3014715ae96853,0x1c50ecab6ad3,0x21f84b73e77d,0x301471580d905b,0x1c50e9cf92db,0x3014715acd69e4,0x43fce84a6677b289,0x280a6e82cf3b89,0x30091e952ee5d2,0x21f84e33c104,0x30091e952ee5c9,0x10fe26f0e849,0x43fce84aa1ca726b,0x3014715af75daa,0x43fce88a623dbb4b,0x301471880ce65a,0x443ce91dbf13889b,0x3041ac67f00edb,0x3041b469e5e362,0x22204ca9ae02,0x280a6ebe21fb6b,0x280aae7e95444b,0x280a6e82cf3961,0x680b41db6b119b,0x498bf9b2115b,0x21fc5097a0ba,0x300ec9f6693d25,0x16a9882b3fa5,0x43fcedf602fece59,0x3014755d5b3925,0x443ce921c1776851,0x3041b06a53ee91,0x3041b46cbbbbb1,0x22204f7f8651,0x28101a1f565759,0x680b45ddcef151,0x498ffc15f111,0x3014755d33add5,0x220052ff9121,0x2200533d6bcd,0x43fcedf5ca71ed4b,0x281019e6c9764b,0x43fcedf5ca9bd5cb,0x443ce3765d6f3565,0x38a6c4a094240b15,0x68059a79c6be65,0x300ec9f9cb027b,0x21fc50c98fd3,0x21fca840c70b,0x43f4e99a541a1213,0x200bbe70719b13,0x300ec9f9cb0282,0x300eca3d075502,0x21fc50c98fda,0x21fca840c712,0x300ec9f929208b,0x16a98aeb230b,0x43f4e99a8f6ac995,0x300ec9f953090b,0x43f4e9da4fde1275,0x300eca266891bb,0x200bbe70718eab,0x200bbeabc25295,0x200bfe6c359b75,0x43fcedf5f7b17c25,0x43fe79be7fc6f4dd,0x443ce921c17977bd,0x3041b06a55fdfd,0x43fcedf5ca9bd688,0x443ce921c19959b5,0x3041b06a75dff5,0x43fcedf6770e6865,0x470c7308373b3435,0x443ce921c1d754ed,0x45e4d0d09c6a3e51,0x3041b06ab3db2d,0x470ca043443dd991,0x443ce3765d6f3f4b,0x22204f7fca27,0x38a6c4e054c14659,0x3ad66e70c31dfa89,0x931ff0cba98b0b49,0x68059a79f0b0c9,0x38a6c5944111d029,0x3ace6fc0b0be5049,0x38a6c4a094251657,0x2ea4d988caf307bc9,0x931ff0cbd6a093f9,0x68059aa7063979,0x680b45ddf0e2b5,0x498ffc37e275,0x38a6c5946e2758d9,0x48c98f0ae2d7f8cf9,0x281019e8b34649,0x680b45de2edded,0x20ff2f4b8c1c751,0x498ffc75ddad,0x337c26760956291,0x68059a79c6c84b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_8_2 : LevelNA s21_T 8 s21_d_8_2 := levelStepA_fast (nl := 968) (nx := s21_x_7) (decHints s21_P 4377 [0x2b00989c70d3c5c09092c5c001c5c70d,0xdf8c621c1e2b3e0535ca90c93fa90c09,0x4c5caa5c621c092b00279ca90c60d70d,0xe89cd8d5098c5c27c5c06c5c55d00228,0xc30d009c921c551e29afb90c284c5c22,0x921c55ac5c229c5cb90c222ba5c52379,0x9cb90c30d2025522a3fb90c558e2199c,0x95c32d51da98bc5ca9ca5c921c552247,0x4c80dc85cc932d59a951d51d259c32dc,0xb5c32dca51da95c32d32dca51d70d021,0xeb2399ca9c3da9bc5ca951d6c5cda5c9,0x95ceb2a9b6fa950e39230da97ad8dc5c,0x85c5fc5c7ad7c5cea5cab5c39679ca9d,0xc02799cb6fc3d7b5a97adf7f2a9f7adb,0xc2a9b6f2b8c2a95552359c55939390d5,0xfa5cb6fbb5c55939779c7ad1a5ca9b95,0x555c85c0b55a951d5ca9c3d39398c5c2,0xc550b5cc955879c5c9570d0459c80da9,0xca9ec5c2aeb2cc5ceb2eb252392a2dc5,0x7da952d5ca92aeb22aa98ad499ca91d5,0xdca70d24c5c1b5ccb5c2a979c222a91,0xd70d270dc970dc970d1e25925922a227,0x5c52a22022b5c52a79c0270d22270d80,0x92a270d2a22a2a9eb70d8ad314c8add8,0x22a917d70d17da9570d3d5c5559c52aa,0x60da9070d3b5c17ddb5c52a2b79c8ad0,0x1d095c532d3951d659c32d84d5c51da9,0x99c5c4b5ceb5c32d0e51d32d6af2b9fe,0xad5c7ad8886d5c2c99ca9c3d5a94d5ca,0x22a9cb6fc3d30d5be4c2414c7adf85c5,0x3939d79c7ad39393b8c252759c5bd5c2,0x5c51dcd5c5a9c3dac5c25b5cb6ffb5c5,0x5c26d5c56b5c555e79c552859ce1d509,0xc22e5223923922a226af51dce4c2228d,0x2a25d5ceb227b5c52f79c25b8ce1d4b8,0xad195c52a2d99ca9cd5ca99d5c2a7d5c,0x7d8ed5c5959c52a2a22a2dd5c8adc9f8,0x8b5c17d0c5c52a2089c8ad60da95a9c1,0x931e5c034aa2d334a00dd9195c5c0e5c,0xe20d54d0e11d00dd91c93d20d1bb936,0xd90d4a34a2e5c0e20d11dd3d64d1e5c,0xdf1d0eda2dd6b5a862c4e5cb93e5cb99,0x412291414090d90d92dda2e5c39d3d92,0x1391992992992392992992129922230d,0x930d9930d2299e999223e5c52ba9c499,0x91e3b98beaa82c224e5c52ca9c4995a9,0xe5c03a33a3333a33b9b936935e5c0b96,0x5c033b9691e3b91b0cb95fdb9b936936,0x933b95fd336969335fd5fdb9b936937e,0xe5c1b0c6333ea3b9696e3b91b0c33696,0x91bf2b0c5522298e19e5cb9336969338,0x2c55221b9c2b0c811e295529292e2292,0x54d1e11d00d4b1c93dc82c29299e5cb8,0x2c11d43d35d1e5c87e5c20d85e5cd82c,0xdd7bbae82c38fe5c38de5c3388ae5cd8,0x5cb9b93a81f5c693ae5c043d69693337,0xcb902db9f1ddadab96b5af82c3bb983f,0xdd919b91f5c092cdabe5c143db99e5,0xeda3bb96f5c1bb93192ca2ddab95f5c,0xb0c87f5cb92f5c192cdace5c143d0eb9,0xc1f903df9292c0949092b000f981df93,0xc0909af5c009f5c25df9f9de5c2b05b9,0xe0f93b0c334c3b0c092b001c9c25dbf5,0x92c092b006b9c3b0c125df9292c1e2b2,0x92c092b000f94b0c00088cf5cf9ee5c2,0x444090940044f9f9fe5c2b07b9c1f93,0x92c1e2b4e0f94b0c434c4b0c092b0006,0xf5cf90f5c392c092b008b9c4b0c44f93,0xf941df952f991d29ff5cf92202f9022f,0xcba5492f9006c7a662421f5c529b9c10,0x5d222f5c52ab9c10222cf5cf922028c9,0x5c52bb9c0212912925d2552592591e22,0x521125d5b0c534c5b0c492c52a21023f,0x25d592c1125d492c5492c52a2a22a22a,0x11025d4f5c8492c52a2cb9c5b0c02111,0xc32d77132d5989867d979a7fb1ff1c77,0x521144634c6b0c792c52a219b5f5c692,0xc6b0c864114411444792c5114442a22a,0x33693d91986d11046f5c8792c52a2eb9,0x93e0d622d67d3c2d33369a2d33a33e0d,0x9d94d9196619699a359789206c9c9c36,0x6c7306c319693106c63e3d3196931931,0xb58c52991606cdc9c161d29161d48940,0x5261d6e91291494c5a530d2392922929,0x706c6b969333b98bea992cbc9c29206c,0xe0de0d00de0d48d48d93d48db9b93693,0xc1e20d5b0a706c1e20d54d0e20d1b20d,0x23db06c4aa06cb94aa0db9906c34a806,0x2d90dda90d9f4c02d206cf0d23d23d5a,0x702d892d90d806c1ea92d892df1d90d0,0x529124040229219e0c40a406c2986489,0x906c521d9c1a92c4eacc9c29154eb449,0xc15121c06c134f2999e9dc9cc06c1629,0xec9c292e5292e229234f61d606c294d9,0x4f9e0c55222929a06c522d9c44c8c23d,0x42929444292955444229292e24429290,0xe86d642929b06ca92c55223d9c9e0c4,0xc3693e0d6d6fe0d69691e3e0d33693ea,0xc14eae3d63694930f06c0aea6e06c5d9,0xc9d9c016c33693d06c6e3d3369333994,0x268c5234f129606cad9c161d61d41406,0xd9c29e06c5261d66cf23d55222922929,0xe20d795c20d20d5ee0d5e48de0de0d8,0x20d316c20deafb0ae0db92c0e20d5e5c,0x8d18d33696918d18d3388416c20db92c,0xe0cea303696933845cae0c3369696e31,0x6933e3de3d03d7e38716c336969316ca,0xea369692e3a45cde0c696933e3de3d69,0x3b16cb9eab98916c696933416cde0c63,0x5cb9ee0cb923da0d906cb9c92cb9c16c,0x23db9916cc92c0b516c1b992db990d89,0x23db06ca0da06cc92cb9e16cb9d16cb9,0x995c92d90de06c02dc92c92dc1f90d5e,0xc90d616cee0c123deab992d02d90d02d,0x9c8a509f16c8a02a16c02dc92c92d816,0xc5fd9c18ad92c8a5fbbe0c2222a28a7e,0xe0c557e22a28e9c8a58a026c8a222716,0x16cd92c550e9cbe0c1202e25522e94cb,0x9fe0c19df9299e9cf954920126cf9228,0x22226cf9916c521e9c1f9f92cf95222f,0x29552e24a4cfe0c55225e29ae9cf95f9,0xa2c657ca16cf92c55222e9cfe0c1296,0x61d865a4cea0a2c49d1f0161d9d9c61d,0x52d1f0a14bb16c0a2cf16c0a61da95c1,0x2c16c5024e9c0286757cea549122b95c,0xd0a2c5bdd2ad9c61d0a2c857cc06c1e1,0x6c0a2c026c61d61d1c95c34f296a4c23,0x957c23d552d95c52bdd61d2a21113bd1,0x5c00d632c93d1a2c2e16c5226e9c1229,0x3df4d706c20d2a2c54d1e5c11d6e5ce9,0x73fbb3a333c0d3a2c88426c2a2c326c5,0x2c9b4a334a8726c369326c53d0336969,0x4a926c693426c653d4a691e34a7bba4a,0x9f1db9daf95cb96b5a5a2c3b9b93a26c,0xb26c00dd919b9926c6a2c0b526c153db,0x91bb90a5c34aa0d4a4a7a2ca2dc26c3a,0x82d3922028a02b94a7a2c0b626c453db,0x26cd0d59222726c5fe9c108af2d8a58a,0x26c50f9c401e2022a201d5f9cc0d5c9d,0x941d9952229991d19d99296292629228,0x22f9c026391a5c5229926c521f9c169,0x5c6894897d979a7fb14932c7712a26c5,0x9a143a5c5278914b26c8a2cd26c7712a,0xd11d11d14c26c5024f9c16db45919d95,0x9a2c2b20dfad3e73d6e11d3e3fd73d73,0xa2cfad3a11d00d11dd0d11deb316c20d,0xd54d20d11d00db1d93d96d88e26c20d9,0x7a426c3e20db1db1d96d96d20d136c20,0x36c1e20db1db1d96d96d236c20d20d6b,0xd5a5c20d20d3eb1d3e96db1db1d20d83,0xc20dbafb7ab1d00db1daa2c20dae5c20,0x6c11d00df0d93d26d8536caa2c20de26,0xa5cf0df0d26d26d88836c20d37d54d73,0xdf26c7be9db8bb806c37d37dbe5cfdd6,0xc37d37db36cfddf0df0d26d26d536c37,0xd7a5c37d37d3ef0d3e26df0df0d88c36,0x6cfdd5afbe9f0d00df0d37d37d2e5cfd,0x69f6df6d333f36c6e32b236c37d37d03,0x33a36969255c6f0c69694e3f6df6d69,0xbb3adac0df2d8046c6969e26c6f0cba3,0xc7f0c0edaf2df2d88346c3ba2c69246c,0xba2cf26c6b39db8716c90dba2ce4d355,0x90dba2ce4d646c7f0cdadaf2df2d046c,0x115c90dba2ce4d4eda3ef2ddada8746c,0xa2ce4d036c7f0c5adacbda3ada92de4d,0xaa2da46c34a3a946c00dd919146c90db,0xc64a4a3334a2e34a34a353d4ab46c694,0xb9926c02db9c46c4a334ac46c3693136,0xd02df1d02dda02d6b5a41dd46c02d02d,0x6c29ba92d02d90d02d90d89f02d41d41,0x694a4af46c34a3e46c4aba4a92d90d23,0x156c693336c634a2e34a3334a34a056c,0x3d03d556cca2c4a8356c3256c4a9b4a,0xc693365cb0fca2c6922f30e03d6903d3,0x3436cb0f603da0d4aca2c698de5c3aa5,0x6c7bba41d33916c4a8656cca2c69f36c,0x1c41d41d02d83b156cda2c69956c385,0xb536ceb5ada2c92d1f5c90dba5c665c3,0xdb56c301c41d41da16c02da56cda2c9,0xd02d90d02d301c41d41dda2c92dc56c9,0xdca5c92d90dda2c92d0ed90d3e41d892,0x92d146c90d636c301c2941d5a41dba41,0xa2c32fd91963dd16cf0db9d56cb9da2c,0xcda5c00df0d4a3ea2ca2d0bd3bb9f0de,0xce56cb9f0d856cea2c246c00df0d1b16,0xdafa5c27fda0bd00dd919e16cdab9ea5,0x7f3ada736c1cbc16c3ada4a327fa2db9,0x6cb9a0db923db9a06cf1ddab9da956c2,0xdf56c1b5cb9a4db9a0db2db9e56cb9d5,0xcb2d9b836c123db9a06cb9b2db2db921,0xb4a21d2b5c4a00d4aa4dd9194aa0d656,0x906c4a4aa2d4aa2d4ab2d3f5c4a0b4a0,0x9a0d4a5ea0d34ab2d9b936c4ea4a4a0b,0xb5cb2db2db9a4d4aa4db2db2d1bda4db,0xb9b2d4ab2db2d4f5cb921d4a066c21d3,0xb2db2d546c21da36ca4d4a0dea0b906c,0xa2c42f5a63d63d166cf0db9a0db99b4a,0xdf0d1f0d4b5c83f02dea2cf1d2bddae,0xbd6b5a54f88266cdab9b56cea2c646cf,0xdab36c1da4e5c02d27ff1d5b5c27fda2,0xdb992db990db9566cb95ab9c56c27fda,0xa0d02db9366c892d90dc36c13b990d02,0x6cda3e5c21d7b5c83ff0d915ca4d5a0e,0x36c14ab2df1db2df1db2db2d4e5cda66,0xb266cb9166cb9a0db9c46cd46cb2d8bd,0x2d766ca4db2db2de8da4d5ea0db2db90,0x4d1a0da0db90eb2d8866c21d8b5cb2db,0x1d000756ca66cb2db2d846c21de36ca,0x6f8f0c092b7e033ac01dc66c0909b66c,0x8f0c602a01dd19ca31c1e09555c8f0ce,0x6cd5d0200228d66cf36ca31c090970ac,0xc55855c9f0c1e28d66c273acf6d509f6,0x5076c9f0c2e2046c580ac2939029cb31,0x29239202550b4c9f0c55ce283acb31c5,0x26c82d8a176c8a146cb31c5590ac9f0c,0xdfa2cc98a82d82dfa2c32d5932d82d0,0x6cfa2cd0d82d1f16cd0d82d01d01b4cc,0x7d8a176c8a28a28a25276c282df66c24,0x28a07f8a577d8ead22a376c2a93ac8a7,0x2259476c01d1e2d66c346c77db0ac122,0x1dc0d01d201dc901dc901d201dd0d01d,0x22a22a522a202446c5c0ac40201d2220,0xead01dead2b4cead77d522a2a2576c2a,0xd420228a07f01d07f8a501d77d577d58,0x6c82d8a2a8a001d546c07f77d5d0acea,0x3b4cf2dfa2c582dfa2c32d3932d82d67,0x76c4e2076c646cfa2c82d82d182d59f2,0x2dd8cf2dcd8c22e5259f82d415c23987,0xac8a77d8a676c8a22a8a22746c5f0ac1,0xad4b4cead77d52976c2a22a22a522ae3,0xead122a8a24ac07f77d77d577d5a76ce,0x75981d477e66cb76c846c07f77d501ac,0xdc76c4946c81a770e1a89648977d979a,0x6c0909a65ce5d002c4ce5d0909d76ce5,0x239c28d00092b00092b2e054ac28de7,0x6c00a46c28d0909476cf76c21ace5d00,0xb65cf5d49493c4cf5d286cf5d0909808,0x49339c06d4e49a4ac06d09090e492e09,0xc4949b46c06d60d386c090931acf5d0e,0xc76ce999629262999292b086c8668486,0x992919944ac5a586c59930d186c29939,0x94866429c46c5241ac16992999292292,0x999292299920e2919929299929521992,0x1ac149941d9959952e29991d12929992,0xba40d491a081dc88c4862e429d46c525,0x4000786ce46c81ae4ac81d41a7a67c4c,0x9d65ce5d5c4ce5d0909886ce5d043e0,0xce5d00539c28d1e2b0005ac28d986c09,0x49090e498c86cf46c28d09098a86c71a,0xcf5d6c4cf5de86cf5d0909eb41eeb449,0xf5d4949639c06d494965ac06d4e09e65,0xc86c6868196c056c06d8f86c090981ac,0x9999d86c2992786c992662999629293b,0x292962299929992922999f4ac99296c5,0x3d1b2c491ed081d098c2e4156c5291ac,0xc1b2cb66cb5ac81d49f5c1c5cf964df0,0x77c02c5c2b001ed81d52f0400496c256,0x6377c03d3c5c09596c491b7f5c002,0x6ce5d1e40944796c356c09696c0b1ac4,0xd996c2b2c09f65ce5d2dfe5d2b2c0989,0xc28d2b2c092b2c091b7f5ca96c06ac28,0x6c456c28d2b2c098b96cc1ace5d44739,0x5d3dff5df96cf5d2ed091e40909448d9,0x6d1b8f5c09477c093c5c0a6c09075cf,0xc66c09d1acf5d44839c06debdebd76ac,0x6a6c05a6cf9662983a6c556c06d81a6c,0xf95f924c5cf9fbf4bd96cd6acf919d49,0xa6cf962929656c19dd66ce1ac1f9f51c,0x95b796c2496c99f6acf919df988a6c27,0x5c5262ffbf19d53bd2c5ac994a6c19d9,0x9d5e66c2f1acfbf1996f919d5577c25c,0x7c5a6c6491df97a6cf9126c756cf51c1,0x91d5dfba4b2c49f8d0f991d91d4b2c67,0xa6c2291d856c4b2cf66c7a91d16c5c7a,0x9f928c5c52f8d7a1b6a6c2642f97c5c8,0x922aa6c992956c50212ac102777cba54,0x226ca56c5222ac142922292927ac9959,0x41d4b2c54bd291d4b2c877c299991df9,0x2e2b56c4b2c076c91d91d191d9c5c6df,0x52242ac12977c41d55ac5c524bd91d29,0x4e9429e97e97be963dbc5c7398e9c56c,0xd64f55bd210e50d64fa77cc06cd2d32d,0xd1c06c64f1ba6ccc5c150d450da7fa0,0x9429139dc5c715a6cd56c64f176c50d5,0x4d511122aec5c7b2a10cf5bd50d12543,0xa2a62ac1217b2c15b4d1242ac77ca0db,0x2522520d5c7dffc5c57d16a6ce56c7b2,0xd36d52a2ba6c07dfb34f60d2aca6c299,0xd536d36d2a22a2a2b07dca6c2a37acab,0xa6cf56c36d2a72ac222f01cabd47ac36,0xd36d52a2a22919dda6c8ea6c292260dd,0x36d52a2a22a2a22a522b07d4443d4c07,0xd52a282ac07d044f01cabd44436d51e4,0xd4d5c32d398e90b6c2a2a04066cabd36,0xb6c11d2d32d99e99929e963de97be963,0x50dad4ca0d64f56bd250d50d64f187c0,0xc166c64f676c50d50d164f1b6c5d5c99,0x96d5c1d2d32d2b6c2b6c63d63d32d7a6,0xa6bd50d87ac1b4d1110b6c1523999293,0xa2ac1b4d992a487ca0db4d52a7d5c7b2,0x92239228d5c52125c28a6c266c7b2a2a,0xa222366c522b2ac9e8c25523929392a2,0xc7b2a524b6c0cfadf0cfb4d53b6c0cf2,0x5b4d50e2ab7ac7b2cb4d52a2a22a29d5,0x2cb4d50e2a2c2ac0cfc7ac7b2cb4db4d,0x152bd5c2aad5c57d8b9a6c5b6c466c7b,0x42c62e929bd4c5a530d23929b42c521e,0x5995992e23b07d992e229566c52e7acb,0xd787c4b6c22666c52e2ac499abd99299,0x60d99599992a9927b6c99a8ddd5c9950,0x6c07d9999766c9b2ca76c50d499a0d99,0x4c07d36d52a2a297acabd36d52a2a21b,0x6d9936d536d52a2a22a527b6c3b07ddd,0x6cabd36d52a203ac07d42af7ac99abd3,0xd9960d995999922a9950d2a8b6c9986,0x995b6c0e299999966cab2c2a13ac499a,0xbf18ac99cb6cd61c99998ab6c9929b6c,0xc499f51c9919d995998b6c9920e5c7bf,0xa66cd61cb76c23a]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
def s21_d_8 : List (List Nat) := (s21_d_8_0 ++ (s21_d_8_1 ++ s21_d_8_2))
theorem s21_l_8 : LevelNA s21_T 8 s21_d_8 := (LevelNA_append s21_l_8_0 (LevelNA_append s21_l_8_1 s21_l_8_2))
def s21_x_8 := toC16 s21_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_8 : 672 = s21_d_8.length := by decide +kernel
def s21_d_9_0 : List (List Nat) := decSt W_tab 362 [0x3014b96f380c51,0x30c965c4350af9,0x43fe03037d6de599,0x3015394a99ab11,0x46cc7d87a43fe219,0x321151b35ed851,0x43fcedf5fad33401,0x3014755d813871,0x371ff589fece345d9,0x26fbba5ec254eb1,0x44fcc9a37a934f99,0xe24af7fcfedc1cd9,0x304757cc1c3479,0x1535869c0cf9f8dd9,0x43fd4e1748c15230,0x3014755d333b70,0x3014718ae0bec2,0x300eca293c6a23,0x43fcedf5fa8536e1,0x28101a16dcbfe1,0xa007c1d9177f71,0x3014955c972cbd,0x43fe03237ca1d841,0x44f4cb1367679801,0x11ad1b0fee671c801,0x43fd1c80b8813051,0x45bcaa4532bf3841,0x315116bb8b9b11,0x43fd1b68d72059f1,0x3014a95a593cd1,0x262abe1505d755c81,0x1afdb24332d58b1,0x43fd26a39c98f3e1,0x304777cb502721,0x1535869e0ced38081,0x3014955c892c21,0x43fd1b34d9fa5886,0x3014755d333b66,0x43fd1b34d9fa5873,0x303c0908b18bb3,0x43fd1b34d9fa5871,0x283d58f651e171,0x307fe59ed95f2d,0x11ad21c4f28b3fa71,0xe24b636d405241f1,0x3080099adb7b81,0x4495e4717b2710f1,0x311e344cc4a171,0x46f67aa840fdeb1,0x307fe59ecb5e91,0x307fe59bf58642,0x307fe19c658333,0x3014755d333b83,0x4494dab28b95aad1,0xbffcd6a7ed33d1,0xb803d1f9a5ba2d,0x104361633c5da74f1,0xa007c1c278bc83,0x104356712ef045121,0xb803f5f5a7d681,0x1043567fad5a502c1,0xb804dddc488821,0x230c35b03c61,0xb803d1f997b991,0xb803d1f6c1e142,0x1043566eaf08e58d3,0xb803cdf731de33,0xb7fe26958d8991,0x3014755d333b8a,0x301475d404bce5,0x267bcf5d9d3a3ad,0x22244f1d89fd,0xeffaa27a4361ed,0x220063f4805a,0x220052fd6e09,0x21fc64647d4b,0x30147570fe2629,0x1c5502c028a9,0x4bf5a8b3bcc8531,0x30c3be2fa97dc2,0x44f4caf36811a5d1,0x11fed1784692ed1,0xc801561a672b01,0xf0660eb967aa91]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_9_0 : LevelNA s21_T 9 s21_d_9_0 := levelStepA_fast (nl := 672) (nx := s21_x_8) (decHints s21_P 4167 [0xaa595c1e16d198916d8916d0e68d0eaa,0x989192e68d1968d1968d1eaa19aa591e,0x6d7995d191cd1979198849d197919595,0x6d7946d1999d1968d68daaaa16d16d8a,0xe0b6db3f49d19b3f0019b3f092b00885,0x19b4f0eb659006001e2b00092b1e0594,0xd19005cd19092b006a5cb3f198a9d000,0x7c4f779c1dc1d77fbdaa16d77aa788cf,0xd7aa8d4f7c1dfbd7aa76cd7c03c707c9,0x9c1d1eaa19c1d0eaa716d716d7c1d716,0x4767919c1d19c1d0efbd79fbd79afbd1,0x7c1d19fbdfbdaaaa16d7898d791787cd,0xd0007db2c092b0064d0700888cd792cd,0xf4f70e4f097077913c07c1d09c973c,0x1e3b9a2b00092b7e0764d00764d092b,0x92b0064d7442bf40004addb2c44d940,0x5c598962d8962d62d8c8d4400b8ddb2c,0xc1d15f33d25fc962d62d8959762d8b99,0xd88f7d73cd10dc4f44d33d33d45f035f,0x3d5962d890e62d88dcd33d88c5c62d2f,0x962d5962d2fdeb62d7b10d2fd44d33d3,0x4bfd944de23c33d55f33d9a33d7e62d8,0xf10d00f44d65f44d3e6b46bf610d0d5c,0x30f44d33d33d86d5c62d62d2fd2fd810,0x71a72b1c774fb0d35d77b0d7888bf10d,0xd74f7b0d770700dd7c1d7c1d7c98f7d7,0xeb0d111735da95c735d735d7b0d788aa,0x1d91d91110e5c2b1c119a1111e74f114,0x1abad2b1c74f74fb0db0d35d7418183e,0x59000fb2c695c05f7890c1d001e195f,0x9c90e5c65f4478850f066019d90949,0xaddadd8943c0c1d098e5c0fb2c8b5f00,0xadd59add78912d8912d2a5c88dc1d12d,0x2cc91178860f100f4ad072c19d980c2c,0xc2c0f5cadd12d3dd0f5f0e5fc1dc1d1c,0xe0a000b95c0a0a092b000885ddc1d1,0x16bbb6ad00603b6cdea0fd0909492b6e,0x90984f5c000a0ae5f0fd00092b000909,0x789f4d89f4d0c95c00890f00cad0fd0,0x9c94478816f120f06b9d53d09490590,0x63c198a0f0dad09cf5c0f4d003ddc1d,0x9f19206c19106c059591987dc9d9d919,0x453c19923c193c0d191987d193a3a19d,0x9a19d9c0d3a81cf8919866f1987d3adb,0xd3a3a18963c19476f619593a1987d87d,0x193e3a4ddd9f843cd9f46d19c0d87d87,0xc319c0dc0d5cd19c0d1e87d19c0d1e3a,0x3c33a1987d87d3a3ad0fd9f59195b553,0xe00db7d1e00d0e3a3ec1dd95ec1d88c6,0x2b3bcbab2be4f3384f84fa2d84f4e3a0,0xb306c3a3a00d00d59c1d5bcad30e84f3,0x7a092b1e04cf2e065e088f0f384f84f6,0xd5bd4fba1fd0909492b4e00e7af95c7a,0xb406c007a7a5905dd1fd1e092b3bcbec,0x3c13959616c7516c8982bf0f1fd09096,0x3939887cf0a16cc1dd4dc986f7acf177,0xbbbc8d299cd5ad4d30d0e81ee97b0a5c,0xd06c8e94b890f206f09dd4dd4d112b8c,0xd4d88cf1f73c3939e16ce9e91b01fd4d,0xce9e91a5c1ee90e398bcf2226c09dd4d,0x2926b2ad5a09dd4dd4d30dd4d4e39aa5,0xb506c398e9e95939c5f09d1ed4d3bf4f,0x12d12d88d12d12d51f211f09dd4dd4d7,0xdc6f78d78d198912d8912d6a1e12d78d,0xe78d1978d95d19f3d6af3d61ff3d19f3,0xcf198912d8919198881f19783c78d192,0x7f1978d78dd1ff3d12d12d198c1f6a8c,0x26c5eca536ccaca0eaaecf19dcf6a881,0x93c842d593c80d80d5eaa59aa591eaa5,0x98888802f079c6f1e80df1f42dfa7986,0xf79822f80d80d0df42daaaacaca857f7,0x87e2d7fbd19aa7aa19aa7c1d87778832,0x852f77195c2caa7e8d72bd779742f779,0xd8c9fa0eaa59aaaa626c7890e64dfaaa,0xd797982ed44700798667961f19d9fae2,0xe35d6c2caa4ed7979f8dd3dfaaa64d3e,0x6c2cc96c2c1eaa59aaaaa95c6a7896a0,0x7881df18884bd095d6a19d96a6c2ce2d,0x886bd43d6c2caa35d3ed887f79877f11,0xa797907987979726c72b890ee3ffa798,0xf7970c3c79783c1989d9fafa49fae2df,0xd87777ed79d7f79202cfa79e3f798872,0x2f79787e2d7fa87aaae1c7791902f7c2,0x5c779b2f7a2f7197c2c92f778bdf73b7,0x449d19c2ddddfa797b3f447c2d7b3f69,0xc2cfa449a44419c2d4bd7944db44ae1c,0xcfa8ed79fb2c744cdf44c2f419c2d447,0x4d2b890e1b31d795c89ed1e4c2d197c2,0x2d31d9b42f71d18faaa7d37f8826c780,0x3c79881f198952d89d90e31d828f31de,0x888edf04d31dbed52d88848f72b82f4d,0xdd952d891b31d1e1b0e31d895c52d52d,0x1d69d04d04d47f31d31da26c2e52d804,0xd31d9a1e31d83b3c71d2ed71d8fdf597,0xd04d1b8952d8952dd91b2e31d80e3c31,0x2d52d88878f43e3c62e3ca1f04d04d52,0xd877788888ded04d04d31d31d13f71d5,0x8f77c7f87e2d7daf87aa738d19fcf722,0x2d782f3c719dafd8f770f3c779fe3c84,0x8d1922dedddaf38d11712d722d712d71,0x22d119a111dafdaf1922d11fb1113bd3,0xd22d19dafdafe8f38d12d7418183e119,0x9b26c0a0a796c797890e0afa791e188b,0x7919d9fa79fae2dfa49fa0e798790797,0xc2f4bdf66798f3c7976679ccfeaeaf8f,0xc0a0a9bd797933feafa790a23f79178f,0xffa79c26c0a0ac96c3e0a9c2c0a0ab95,0xc2ceaea77f0e7998de8d079a6deaea57,0xea09feaea9c2cfafa799c2c9c2c49fa9,0xfa43f790a0a18bcbaed8df3c679f6fea,0xef4dac2cc95c88bbd79829feaea9c2c,0x2c49ac2c3edaa9b3cb9d089d12f7896a,0x4788504c18cb7bd8619d96aac2ce2dac,0x599eaa888904c53dac2c69ff4d23f794,0xc2cc0dc0df26c5ed0dbc2cd0dd0d1eaa,0xd1f1ec0dbc2c42dfa79bc2cbc2c842db,0xdd0d89aa7b43f791b7bdb9b3b92f079,0xc7d9d978893f79899fc0dc0dbc2c42dd,0x2f700d8777414c7314c78989775d7214,0x975d99f729f7ced7d7f8775d8783d192,0xd1975d75d9a78714c597d993d78b9f1,0x75d700dd95c700d18a14c74914c67890,0x1983d0ed75d75d036c700d700d71e00d,0x3d1993d2e75d1975d6bd83df8d83d99d,0x5d75de04c83d00d78976b5b33f17f199,0x4c419d979e2d79aa789888c14c00d197,0xe7907979136c2e7afa7979124c676402,0x8bb8f44a2f6679bddbabafa79fa49fa0,0xa79fa79797a7a4bc14cbafa797a79f79,0xc2c7a7af95c7a7a798dbf6794324cbab,0x8cd52f07956dbaba32ffa79236c3e7ad,0xadc2cfadc2cdc2c49fadc2cbaba6ed79,0xcfa93f797a6b897a2b4bebe2f293cbab,0xde2d824caa78989e987b6bb9fbabadc2,0x8c24c79b24c7a24c1924c119d9d95a24,0xa3d9cd3966d0bd336c6a2ee924d0a5c8,0xebcb9ed29dcf6a5a5a0e24d30d24d97f,0xee96be14c5a24da3fe95b86b9bd113b8,0x98888134c1034c0e5a24d24df24ca3d0,0xd5a5a1bd24d24d3ee924de9e91a5ce9e,0x30d24d24d5a5a4eda3d3ad1ed39a3db5,0x9fa3de97b89e93bb2f297ed5a5a1e24d,0xcaca092b0003b1b7bc9f5a5a24d24da,0x2b000092b2e05905900ec2c2e0caca00,0x634c9e1cddd70d80d9e1c001e09c9,0xd00a34c9e1c092b00caca4af70d8734c,0x59059ec2c0007890008c34cbd6c70,0xc1e34c06060085fc2d4bd43d094909c9,0x2a5c8444c3e6c0244c2b035d41488f34,0xc85f04adaddd42c634c78912d890e12d,0x867e6c6644cc2dc2d19d9fc2c49db0c2,0xd44cc2dfc2cc44c12d41488944c1844c,0x62e00a0a68960a0a49490008f44cee6c,0xc602cc2f4ea602c663efb6649493e066,0x6c866154c602c4949000a0a140a0a644,0xd554c014f734c768940a4a5c8354c2f,0xe43b8960a6467d654cc2d497d97deb41,0x5a5c0a0aa54c49f6c4854c97d754c0a1,0xe5c10d834c97d10d0e0a63b890a43e0a,0xd97d97de34c10d8b54c5910d414f10d6,0x7def6cd54cd967d410d1e97d9a97d410,0xdf54c10d0a0a440a3b89860a60a844c6,0xd7f4d8464c8207c164c4064c67d97d97,0xb411447e5c1a4af1d2c1a11447f4d7f4,0x444d94d94111e49a411441d2c1d2c44d,0x441144764c81d2c1d2c664c1af4d741,0xb000909d0dd0d000d0dd0d092b0059be,0xc44c802c8ed01dc0d802c001e09c92,0xc802c0909d0dd0d890664c01d6b754c0,0xdc2dc2dd98ec2d8a64c907c01d00864,0xd4a3a33052c3a34c9fd34e00db7d00d0,0x54c4a154c31e9fda2d9fd9fd3244c3b8,0x39fd9fd864c300d00d89c2d764c4a6b8,0x686894e606668968e64cd07c4ac64c,0x4c4d44c902c44ba45e498e01e7a49490,0x8074c44c64c902c4949007a6b8964416,0x44d94864494f49a4374c4db4274c4894,0xc94f3e44ce52c4419ba94f94f943c314,0x94f94f4419baabf34152c4cfd19bab34,0xf964c3d64ce52cd944254c419ba44ba4,0xc2d85d49674c07898474c44ba1994f94,0xc1ee99a5c44a74c1974c144874c6717c,0x5af9ed5a0e85d30d444c2c8d3924fc34,0x5da64ce9119988ba54c998354c29f44c,0x17c5af85d85db74c2e9e9417c0be64c8,0x5d24ee9aa5ce9e9f74c9918d74c9929c,0xd2985d85d5ad99392224f29ae5c2acd8,0x89e9d2f995a5af992985d85d30d85d85,0x7c99174c29f64c5af85d85db64c2e97b,0x59b0d596eb0d2eca526c1ecab0db0d51,0x184ca9c940da940d81a027c9ddb0db0d,0xc1aedda980d227c80d9dda99dd6d6c1a,0xc40db0db0dcaca4afa90484c01aa9384,0x9626c927ca9884ca9784c1abbf9dd584,0x22d40dc940d84db0d590eb0d64d64d78,0x401a011a861a61a3bdd3da27cd3dcb5c,0x3e12dd27cc84c1a1ab84c40db0d64d41,0x1a84c65d1904d284c44f44f110e12d19,0x11904d1144f11144f44f1904d1165d11,0x4f094c65d12d12d11f84c1e84c2e104d,0xd1a10e0a789b26c1e18194c04d1944f4,0xe6c1a337c22d14981a40d84d100e1ab0,0xa111a1a494c81a0a118818111ea1ea6,0x11a1aee5c1a384c81a10a10a0ac26c3e,0xa111537c1a114911181a6d2c40d11011,0xc1a04fd6f6d2c40d694c1a0a0a11ea1e,0x4d100e1ab0d1a10a70a789d26c1e1894,0x1e27c174d744c1a937c22d14981a40d8,0x6c70a70a70a111a1aa94c81a0a2e1891,0x1101111a1afe5c1a484c81a10a170ae2,0x7c174d111b94c1a114911181a7d2c40d,0x37c1ad94c74d7d2c40d6cf1a0a72e1f2,0x66494900662e010a660a0a4949001e1e,0x66f94c74d4949000a0a668174d6649fb,0x8d2cab2ed0df26c1ed0d59beb0d0a4c1,0xb1fce6c1a8d2c8d2cc940d8d2c40d81a,0xf01a8a694c1ae8f8ac0d037cc0db1f8a,0xa4cb1f8d2cabd0dd0d89b0d664c8a06c,0xd922d85a4cae22d447c8a41f8a96f1a1,0x93a47db947db84c47dbbf29d29d6e00d,0xc3a94cb91b494c29d29da2d2e29dbadb,0x29d1a4c47d00d00d8922d764cb90bd94,0xa84d1ab0d789a47cb99a4cb987a4c29d,0xe1a1e7a136c8164ca4c41ba4c1a22d1,0xf91a8bdba137cbade6c1a40d4981a1a0,0x81a1a7a7ae47c4b7a4c81a7a4f9861a6,0x6c3e7a61a82b4c41b4c1a8e6f1acdd1a,0xd95ff901af91a1f5c1a784c81a0e7a23,0xbacddf9cddad2cf94940df940dad2c40,0xdad2c40d96f1a7a6b897aeedf9ba237c,0x6c3e7b89ae1891557cf94b4cf98a4ccd,0x91c84caaf2f5caaf884ca4fa4fe9e933,0x91115a15a1fe6ca22c1130d11ea4f113,0xca22ca4fa4f41faafe97b891110a4c12,0xa18b4c1fb1757c6b4c11891115b2b9a4,0xdafd80f7fdd9119b4c411815a11afd19,0x195a984cafdafd11054c4fdecf195aaf,0x93e15a1195a11afdafd195a11d84c7fd,0x15bea4c5a19afdafd4a4c7fdaa4c4fdd,0xec9ab4c7ec90eca0909536ccaca2ec91,0xc88db4c092b009e1fcb4c80d76dbb4c1,0xd8067c1ec9caca0e09084c76d0909184,0x909f1fcbdbb4c1ec983c4c09092c4c76,0x9093ec9b57c7ec9184ca9cacbda9cbd0,0x92b02b01e09127ca980d782ca9782c0,0xca96c4ca909095c4c782c1ec9567ccbd,0x92b5e0384cc4d0057fc4d092b007c4,0x4c08d092b00867cc4d327c08d00092b0,0xe1ca9ee1c0012fee1c092b0082df008c,0x9c90e2b00092b00590597e04af70dcae,0xee1c0009d6c70d80d982ca9982c00090,0xd5df70d62fa9004df982c092b00b67c,0x6933e3abbfa1da34c32c4ca1d3a3a7e8,0x4c693a3a6dfa1d9a80d1b8c4c35c4c69,0xc5d09090dfc5d5ec99a1ec9880d4c3fc,0x7cc5d9ac90e09527ce6d09095ec9584c,0x2b000adf7e083d4c0909fc4ccbc9c9f6,0x9a0727cd8d1e2b2e0784c55d32f55d09,0x88d4ccaa984b0d4cd8d092b00077c55d,0x7c80da98cd4cc9a9bd4c39ad4c395939,0x4c20bd51d3c4c51d3939888ed4c02887,0xca95552367ce1d8e39884ca951d51dc3,0xd62fa982df22827ca9e1de1dcd6c26c4,0xe4c51d6d4c2a7fe1d3d4c53939177c51,0x1d393985e4c2287ce1d4e4c58df39392,0xd6c252467ce1d2e39acd21bd51d4c4c5,0x4c22d4ce1d4d4c53939277c51d9a30dd,0x92b7e04489411003ed3f1c092b007d,0x787c3f1c00044d941100093b9a0e2b0,0xd3dd3dd98ed3d4411007e4cdd2c092b0,0x335e3ab84cd91cb8d300d33369693a3a,0xa3a8e4cd91c59d3d7e4c3e30e693a2d3,0x7cd3d5c93959be4c64d89e4c1e369693,0x39c84ce91cc8de9446af00144ce4c6b8,0x87c114e229c27c862cfb5c5a55530d2e,0xe87c862c553939ee4ce91c229e4c5399,0x922294ede91c5539390f4c212fe4c229,0x90c5c25a22295230d2229555e395ad2e,0xb0022229f7f862c553939a87ce91c593,0xe2b00092b8e0110a1110077fbf1c092,0x82c092b00197cbf1c11ea11100090949,0x6e01e1009b3ccf1c092b001e1001f4ca,0x1c0eb659000601e1001e2b00092b0059,0x1e100ddfed2c092b00297ccf]) s21_cfg s21_l_8 s21_n_8 rfl (by decide +kernel)
def s21_d_9_1 : List (List Nat) := decSt W_tab 362 [0xc8023a0177d991,0x230836203951,0xc801321b8135c2,0xc8012e1bf132b3,0xc7fb86ba4cde11,0x3014755d333ba2,0x31a03e12883bd1,0xeffac676457e41,0x30149d58d359f2,0x43fd26839d4301b1,0x2848a7b99a8ab1,0x31a0620e985761,0x22244c39b112,0x22244f0f8961,0x21fc509992ab,0x304757cbfa34f1,0x4f375dbc3771,0xeffaa2775f8902,0xeffaa27a356151,0xeffa9e77cf85f3,0xeff4f7162b3151,0x3014755d333ba3,0x22005029a94e,0x22005027a3c2,0x3014715acd69dd,0x21f84e33c0fd,0x3014715acd69db,0x1c50ec8f6c5b,0x21fc5097a0b3,0x3014755d314991,0x1c54eef34c11,0x3014755d333b5a,0x43fcedf5ca71e365,0x281019e6c96c65,0x300ec9f92916ae,0x21fc5099927a,0x300ec9f92916a5,0x16a98aeb1925,0x43fcedf5ca9bd5c9,0x3014755d3358fd,0x43fcedf5f7b15e79,0x3014755d533af5,0x443ce921c1795a11,0x3041b06a55e051,0x3041b46cbbbd11,0x22204f7f87b1,0x281019e6f35ec9,0x28101a1408e779,0x281019e6c96a3d,0x680b45ddd0e311,0x498ffc17e2d1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_9_1 : LevelNA s21_T 9 s21_d_9_1 := levelStepA_fast (nl := 672) (nx := s21_x_8) (decHints s21_P 2654 [0xb00092b8e01127d1110087f27d092b00,0xb00397c27d1e0115fd111000909490e2,0x27d665ed27d4949001e1003f4c5fd092,0x7c27d1e815fd6649fb66494900662e01,0xa3ad9ae43d5f4c1664f4c5fd49490049,0x3abadb900d4b1cb94b1c244c3fd2c693,0x33ddfb91f4c3fd2cb9a2d69b9696936e,0x2c693a3a6f4c4b1c5943d7e4cb983f4c,0x4f0008af4c8e09f4cb98f4cb97f4c3fd,0xff97a6b1cf96b1c6ed6b1c092b006083,0xe5cf9bae82cf9e82c0909492e2b5e095,0xef4cf97f4ce82c092b00797c6b1c5902,0xe2c53939fb118005c6e1fb111ff4cf9,0x30d1520e2c55e3911e91444c297fef1c,0x97cef1cfb1115f4c1291115a14e6c211,0x5c189111ef4c28f4cf82c0e2c539398,0x11305c411812a7c1d911e2c19a139112,0x3915e3911544c2b7fff1c1e2c53939fb,0x939997cff1cfb4e15e6c211521e2c511,0x796c70a0e4900011ff4c29f4c81e2c53,0x499afb6649491e05906662e070a0a1e6,0xa0a666892e6394c86d8f3c7d986d661e,0x8605c5a7c766405c86d4949000a78970,0x493e0662e0140a1116623fe22c494900,0xc4949008a7ce22c14ea111663efb6649,0xd36969333e6bd96eea141166805c992,0x3a2d6e33a1e3494ce0d154c333405c30,0x3696933905ce0d6ea805c330e6933369,0x3f41681441ca7c154920c05c18a05c1e,0x29530d122292392161d354c29605ce96,0x9a05c52aa7c1e123d3f6c296a7c5a155,0xf4f05c2911460d29ea7c1512173f1292,0xe2454c0e29705c29e9299bd61d552239,0x5a2950e2952930d295520e2922939292,0x5c23d5522ba7c61d814f6c0e297a7ceb,0x62e00e0a666c96c0a0a0e490001e29b0,0x86d19f115cea86d663efb6649493e066,0x3b7c66215c86d4949000a0a10e0a594c,0x9304fe0d215c33e2c69cad37eea859f8,0x3715ce0d6ea3e2c696931f4c3338c4c6,0x43f15d092b8e088915c33e2c69815c,0xc15d60637c18d00092b000909694c15d,0x94900ebd7e68c15c00815c18d09098b7,0x6d66837ce3d1e494e0894cd6dbbdd6d4,0xc101025c11183b915ce3d4949009b7cd,0xfd590f260d63f110c7c111bfd1491125,0x12297f5c22df521161d159f2949f61db,0xb7c61d1123d15b7c291151529bfd5112,0x325c1225c1e15c2983f23dbfd5c15c2a,0xed61dbfd56dd239f60df05c2c7c1bfd1,0x6b7c29529bfd52298f5c23df5289f29f,0xdf15c29b15c23dbfd5d15c2bb7c61d81,0xd632cb9632c4a35e2c69dad3d9ae53,0x4a37e4c4a3a3ddfb93334df693764c4a,0x25c632c653d805c335e2c4aa2d69b969,0x9ce0825c4a7afb9625c35e2c69525c34,0x4c01dd0d532c8a532c0069f532c09095,0xd3a2c8a3a2c000909c90e2b00090966,0x525c3a2c09095c7c532c61e0607c01dc,0x494900ebd81e686e6a25c01d925c8a00,0x4f94a2c5e499e0447a4f9732c79f732c,0xaff9625c4a2c4949006c7c732c6644ba,0xc832c6e2c5a0f281e182e1c25c1e1448,0xc511391229ef5c262f5211e919929b04,0x7c7c832c81115a199291130d199296e2,0xd25c4894118af297af5a2c6e2c5925c2,0x4460d444dc7c4d947e2c49a4e25c4db4,0xf5c25df521144c04c932c7e2c5f53c26,0xc7c932c644144114411447e2c511144f,0xd5e800d00d1144825c87e2c5a25c28,0x5c1e54d6f4c11d8e4c11d6df54d54d5e,0x35c54d54df25c11dd900d8900dbbcb90,0xc73d864c39e2c696e3a5ec0d3a3a8880,0x5c73dd98b593abb815c39e2c696931a4,0x333a33300d3d90eba88435c39e2c69f2,0x1dc64c3336969339eba33735c333a2d3,0x933035cb1d6ba625c3330e699e37a4cb,0xf35eba38a35c3693337bbaba89af696,0xae2c697f4c30d4c6938a4cb1dae2c69f,0x5a8c35cae2c69435c3135cb1d6abd9ba,0xdf1da2db98045c3bb98e35c00db9d90e,0x4cf0df1df1d01fda9e5a888245c3b9f1,0xada9e4cdaa7ff1df1d9a4cb9f0df0de6,0x5a7afb98db8a05cf1db91ef1d8f4cb9d,0xc6b5a5a2b9aff1df1d535cda235cf0d1,0x1d11fda5e5a88845cf1df1d745cda645,0xf1df1df7fda2d4cf1df1df64cf0df1df,0x935cf1df1d635cda335cf0d30dcbd95a,0x1e0996fd5d93fd5d092b7e0b45c6e02b,0x5c435cf6d09094d7cd5d60590247cf6d,0xd8a0cd0cdc98a8e45cd0d8a590e398c4,0xc2a3f82d0cd5ae39888055c028ee7cc0,0xa07c20cd8a55520cd541f8a82d82da64,0xc82d139925c8a8c15c22347c8af2df2d,0xd5455c82d3939c45c2535cf2d0cd55d7,0x4c2a9f82d0cd56e398555c24f7cf2d0c,0xcd56d7c82d30d395939b07c2520cd5b6,0x9855c040590755c4894d45c2635cf2d0,0x81d4949006867f7c4d94955ceb4499a4,0xb66649491e06662e0ba4c81d8666124c,0x949007d7c81d4482e6b47c03d86660ef,0x4920c55c7a66294418a55c66735c03d4,0x5a2930d293929e944d55c6629cf7cba5,0x222292da4c91d074c2911298a55c29eb,0x28d7c8aff91e29d47c41d017c2955529,0xe29ef7c41d5522e55c91d29291299af5,0x29eb5a0e2930d0e29390e29e929f55c0,0xe295520e292e2174c0e29224c91d5522,0x4935c41d55229d7c91d629117c0e2950,0x8c444265ceb40e49165c04000065c44,0xddbf81d4949002e68666fb6660666860,0xad7c81d6644f47c03d1e495e0e6f81,0xebd498665c0565c48365ca35c03d4949,0xb4c81d524c81debd494cf0508c4865c,0x7c03debd49ebd498af4c0216c0adf2b0,0x5cb35c03debd49b45c0bd7c81d60d405,0xf98d65c028b65c7af966e15c294f9896,0x941d2952924b91d8b08cbaf939d39d49,0xd91d624c91d39d521f2292983b8365c2,0x539d5ef4cf922316c26d4c524b4cf991,0x45c2cd7c91d129457cf941d41d39df95,0x5c2075c91df15c29f65cc35c41d39d5c,0x1f22941d2952924b91d018c41d39d517,0x9639d39d5416c27d4c52724c91d39d55,0x5c1e1d35c41d39d5d45c2dd7c91d30d2,0x111e9e9d2d516c8475c11375c1d2d127,0x8d4ce91e9a74c29a24c5ad2d30dacf39,0xd2de45ce9e91225c173f163d1d2d132d,0x9e97e97e9e9d2d7e9616c7e9b65ce35c,0xcb24c7d963dd2d79ad2d86f75932d11e,0xc32d7dd32d9d4cd2dd2d89e9e9476675,0x25cc05c163d774c63d12ed2d132dbe4,0xbc55cf35c63dd2dd2df45c32d897e971,0xacfe98775c11218c1c3d1e1275c1e91e,0x29816c5ac3d30d11139ad4cc3d39157d,0xc3d39390e7c1325c12154f15391396af,0xc57dc3d586f975c8957d3939d65c045c,0x7b5113e39bd4cc3d0e39157d674c2824,0x5939394a75c62916c918cd954fc3dc3d,0x7c57dc25c1125c2154f617c21552c3d5,0x475c1391e65c2145c54fc3d5590e391e,0xda74ce9874c50d111418c160d1775c1,0xd60d60d126af39b75c39ce4c2aed4c15,0x291a0da17c5a817ca0d1560d30d60d30,0xd55c245c60d055c2e7c29129111f05c1,0xd518c11160d111875c111575c111a55c,0xd1150d1c75c50dc24c50d60d60d7cf50,0x2e60d112a18d75c2ab16c2afd4c60d60,0xc50dbfd1f05c111a0d1c18ca0d1160d1,0xd2965cf75c345ca0d60d60d155c2a3e7,0x4c52150d448944450d4d24c50d60d58d,0xd460d5005c1244db4db4442a4c16c20e,0xf441a0d44d9444a0d415449a49a44460,0x4445ca0d60d5255c24e7c50d61e41b63,0xd450de24c50d60d60d31f50d60d1644,0x105c12a4085c2ad16c2a1e4c60d60d15,0xa5e7c50d61b63f1a0d4a0d160d41e60d,0xc1e91160d1ebd4545ca0d60d60d355c2,0x2de9e9e16ce9e98385c1285c1d2d1185,0x63dd2dd2d30dd2da6f585c3932d2ee9d,0xe4cd2dd2df74c885c29785c1bf685c5a,0x2ee91c74c63d1ed2dee4c32d283c32d2,0x85c1075ce55c645c63dd2dd2d455c32d,0xce957d3939888985c1128c1c3d139111,0x8dfc3d0e39b74c2f24c57dc3d5a6fd85,0x5c292126cd28c5a54fc3dc3d30d51e39,0x51e397e7c57d391b17c252c3d50f4ce8,0x1151112111f85c111175c2745c54fc3d,0x9292e22929334cb42c5522297e1f28c1,0x9845cde2c55228e7cb42c81111e29552,0xbcf22911328c160d10b985c1385c1292,0x74c99e950dd74c9950d29434c50d60d5,0x9939095c392fe4c22a29326c25e4c52f,0xd9930d60d30d560d9960d2960d50f4c,0x9e7c50d41f17c995aa0dd17c99a0d296,0x85c1b55c99f55c29945ca0d60d5555c2,0xd60d60d483c50d428c160d10ba85c14,0x95c2a426c2ae7f60d60d195c50d534c5,0xd655c2aae7c50d60d1138ca0d2e60d82,0xa65c495ca45ca0d60d60]) s21_cfg s21_l_8 s21_n_8 rfl (by decide +kernel)
def s21_d_9 : List (List Nat) := (s21_d_9_0 ++ s21_d_9_1)
theorem s21_l_9 : LevelNA s21_T 9 s21_d_9 := (LevelNA_append s21_l_9_0 s21_l_9_1)
def s21_x_9 := toC16 s21_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_9 : 135 = s21_d_9.length := by decide +kernel
def s21_d_10 : List (List Nat) := decSt W_tab 362 [0x3014755d553ad9,0x3014955c892d81,0x307fe59ecb5ff1,0xb803d1f997baf1,0x2200530d6e6d,0x30c3be327f5771,0xc801321e570f71,0x30149d5ba933a1,0x22244f0f8ac1,0xeffaa27a3562b1,0x220050299582,0x220052ff6dd1,0x3014755d333b53,0x21fc50999273,0x3014755d333b51,0x1c54eef53dd1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_10 : LevelNA s21_T 10 s21_d_10 := levelStepA_fast (nl := 135) (nx := s21_x_9) (decHints s21_P 837 [0x2c9ac96e590e8931f89898dd1e890e59,0x9ee2cc9888881cd608a7dd9c1dee2cee,0x595989898b5d066dc1d56d0ee2cc909c,0x9898dd898988b7d0c6dc1dee2cc98a1f,0xf59aa88dd9d959de2de2d17f5e89e2d8,0xee2d9ae2de2dd9d96cdaac03caa69dc4,0xd3cdaa8989888888882ad63bfaf1ed93,0x2b06e8931f898988888913cd9d9e2de2,0xb6fe2c495ad095d45900ec2c661f0c8d,0x5fc2d7cd4d9c2d86fe2c49fe2c49a49f,0xdc2dfe2c49efd08989f7d4835f415f62,0xd84d84d2e8917f3e898dcd4ed4ccd66a,0xe84d46d159b0d1b0d55fb0d783cb0dff,0xd1d91dfd922d122d2bddb84d19a84d12,0x84d10fb0d8989f7d1865f66bf184bf2c,0x9dca40fc959590c3c130f18820fdb84d,0x1bd0fcdc909c972fc95e59ffdcac8d05,0x1dd80d75fc959597edca80dd03b3c80d,0x4d95d089006c03c64d09c959598885f0,0xf0d900609c92b89ac90609c97e5955f6,0xd3d09c95959b2f64d50f2e065bdd3da6,0xd5ad06cd35d0f2cc959598a5f00062dd,0xac91c909c90f2cc98e5946d18935d135,0x843c13dd0c6f1d943d143d42f00f2c19,0xf43d0f2cc9595928f35d50f18943c60,0x6f5f68968cd0a494900e5f170f1d5f06,0x69a6494900066606eb62e04bf0a15f66,0xdd666b3ceae8d66658f6d960efb666fb,0x2c49b5d0806f1e65ddea4949007bd0a4,0xdd00681f00dd2b05bf0a453c69cd0a1f,0xe2f0a7b3ceaced61f2c49fb61f2c493,0xd2f2c49b6d08890f6553cea1f2c49cad,0x691f0aad2b0f7d489f4d1f4d863adf4,0x2c49a49149fb62f2c4950f4590843c10,0x36f068ff4d4dd662ed4d953d153d862f,0x6d3a7ed9a0f4dad146f626f53d2f2c49,0x2dd3a1dda2d3a20f00d6ad00da2da2dc,0x3c3af53c00d9ad93b2b5dd1ea2d60f3a,0xd03cdd0d3f2cc98e598889bfa2da2d06,0xdc0d3bd03f2cc909c93f2cc910fd0def,0x63cc0d3f2cc998fd0d9a593bcad05e,0x6676f666d96669a666eb66689688ebf,0x490006662e09ad7accd666f4f7a49490,0x13f7a46f6666edbaf8d6660efb66649,0x7d068d0f6ba6fb6067a86b9bfba49490,0xd5f0c1f085f2b0733c7a4ad7a4f2c49b,0xc49ebf0ded7a9a697fba4f2c494f2c49,0xd30d9a1811ffb18f0f89189bcbfba4f2,0xbfe930d30d5cd3988821f818eedd9130,0xf39e83c39bad30d30d30f1e9e9dcde92,0xb7f15a5a4bd5a30d13e30d70f13939a5,0x56f5a30d30d1cf39a8fe9dad183b806f,0x98886f19f5a30d30dacf39773ce92b4b,0xf3995f30d30decde9b8de930d30dcfd3,0x2cf39b8fe99a30d67f5a1e30db5f39d1,0x2b4b66f5a30d30d]) s21_cfg s21_l_9 s21_n_9 rfl (by decide +kernel)
def s21_x_10 := toC16 s21_d_10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_10 : 16 = s21_d_10.length := by decide +kernel
def s21_d_11 : List (List Nat) := decSt W_tab 362 [0x220052ff6f31]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_11 : LevelNA s21_T 11 s21_d_11 := levelStepA_fast (nl := 16) (nx := s21_x_10) (decHints s21_P 40 [0x91cd9a9a69d89a7d8949d899a9a88d59,0x889dcfdd95cdd93e9aa6d5995d59c6d5,0x8880b56dd99a9a66d592ad898]) s21_cfg s21_l_10 s21_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowNA s21_R s21_T 12 := lowSearchA s21_B s21_l_11 (by decide +kernel)

def T_raw : Nat := 14761674047963856636
def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [7]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s21_B (by change LowNA s21_R s21_T 12; exact s21_L) h hlt

end PEqualNP.Outside.V_meta_129290__k12

theorem PEqualNP.Outside.V_meta_129290__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14761674047963856636 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14761674047963856636 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129290__k12.upper, PEqualNP.Outside.V_meta_129290__k12.lower⟩
