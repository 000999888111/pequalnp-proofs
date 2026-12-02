import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130884__k12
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
def W_tab : List (List Nat) := [[0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xffff0000ffff,0x5555555555555555,0xf000f000f000f000,0x3333333333333333,0xaaaa0000aaaa0000,0xeeeeeeeeeeeeeeee,0xff00ff00ff00ff,0xff000000ff000000,0xf0f00000f0f0,0xaa00aa00aa00aa00,0xfffff000fffff000],[0xee00ee00ee00ee00,0xeeee0000eeee0000,0xcccc0000cccc0000,0xfff0fff0fff0fff,0x5555ffff5555ffff,0xf0f0f0f0f0f0f0f,0xffffff00ffffff,0x8888888888888888,0xaa000000aa000000,0xccccffffccccffff,0xeecceecceecceecc,0x1111ffff1111ffff,0xffffccccffffcccc,0xffccccccffcccccc,0xfaaaf000faaaf000,0xeeeecccceeeecccc],[0x3300330033003300,0xe0e0e0e0e0e0e0e0,0xaaaa0000aaaa,0xaaaaffffaaaaffff,0xee000000ee000000,0x55ff55ff55ff55ff,0xaa00ff00aa00ff00,0xff000000ff00,0xffaaaaaaffaaaaaa,0x3333000033330000,0xcc00cc00cc00cc00,0xffffaaaaffffaaaa,0xe000e000e000e000,0xfaaafaaafaaafaaa,0xdddddddddddddddd,0x2222222222222222],[0x5555000055550000,0x11ff11ff11ff11ff,0x8888aaaa8888aaaa,0xffff5555ffff5555,0xfcccfcccfcccfccc,0xa0a0a0a0a0a0a0a0,0xeeee0000eeee,0xeecc0000eecc0000,0xcccceeeecccceeee,0xfff0fff0fff0fff0,0xf0000000f000,0x1111111111111111,0xc0c0f0f0c0c0f0f0,0xfaaa0000faaa0000,0xff555555ff555555,0xeeeeaaaaeeeeaaaa],[0xff00cc00ff00cc00,0xeecccccceecccccc,0xaa00ffffaa00ffff,0xaaaa8888aaaa8888,0x8888ffff8888ffff,0xfff00000fff,0xaaaaaa00aaaaaa,0x5050f0f05050f0f0,0xcc000000cc000000,0xffffaa00ffffaa00,0xccff00ffccff00ff,0x3300000033000000,0xcceeeeeecceeeeee,0xaaaaa000aaaaa000,0xaa888888aa888888,0xfeeef000feeef000],[0x1010f0f01010f0f0,0x4444444444444444,0xffffe000ffffe000,0xf0f0f000f0f0f0,0xeeeee000eeeee000,0x55ff00ff55ff00ff,0xfcfcfcfcfcfcfcfc,0xffaaffaaffaaffaa,0x2200220022002200,0x33333300333333,0xcc00ff00cc00ff00,0xff00aa00ff00aa00,0xfafafafafafafafa,0xfcccf000fcccf000,0xa0a0f0f0a0a0f0f0,0xff888888ff888888],[0x3333111133331111,0x5500550055005500,0x333300003333,0xcfcfcfcfcfcfcfcf,0x3300ffff3300ffff,0xee00cc00ee00cc00,0xffccffccffccffcc,0x8800880088008800,0x8888000088880000,0xe0c0e0c0e0c0e0c0,0xee00ff00ee00ff00,0xeeaaeeaaeeaaeeaa,0xcc00ffffcc00ffff,0xeeeeffffeeeeffff,0xccffccffccffccff,0xfa00fa00fa00fa00],[0x4444eeee4444eeee,0x1133113311331133,0x555ffff0555ffff,0x55ff000055ff0000,0xa000f000a000f000,0xaaaaeeeeaaaaeeee,0x1111333311113333,0xccccc000ccccc000,0x55ffffff55ffffff,0x5555aaaa5555aaaa,0xff005500ff005500,0xcccc4444cccc4444,0xa8a8a8a8a8a8a8a8,0xecececececececec,0x1fff1fff1fff1fff,0xeeccaa00eeccaa00],[0xaa008800aa008800,0xeeaa0000eeaa0000,0xffff8888ffff8888,0xaaaafafaaaaafafa,0xccccffccccccffcc,0x5f5f5f5f5f5f5f5f,0xe0e00000e0e0,0xddffddffddffddff,0xf333f000f333f000,0x55555500555555,0xff55ff00ff55ff,0xee00aa00ee00aa00,0xff33ff00ff33ff,0xfa000000fa000000,0xccffffffccffffff,0xaa00fa00aa00fa00],[0x5555777755557777,0xddddffffddddffff,0xccccfcfcccccfcfc,0x2222000022220000,0xf555f555f555f555,0xcccc0000cccc,0x5ff05ff05ff05ff,0xfc00fc00fc00fc00,0xff0fff0fff0fff0f,0xff55ff55ff55ff55,0xaaffaaffaaffaaff,0xf000f000f000f0,0xff111111ff111111,0xeeeeee00eeeeee,0xffeeeeeeffeeeeee,0xff00e000ff00e000],[0xffffe0e0ffffe0e0,0xee00ffffee00ffff,0xeeaaaaaaeeaaaaaa,0x1155ffff1155ffff,0xeeccffcceeccffcc,0x5500ffff5500ffff,0xffffcc00ffffcc00,0xfccc0000fccc0000,0x5500ff005500ff00,0x555500005555,0xaa00ee00aa00ee00,0xaa0aaa0aaa0aaa0a,0xa0f0a0f0a0f0a0f0,0xaaa0aaa0aaa0aaa0,0xa000a000a000a000,0xaa88aa88aa88aa88],[0xf5f5f5f5f5f5f5f5,0xf0fff0fff0fff0ff,0xafafafafafafafaf,0x1133ffff1133ffff,0xeee0eee0eee0eee,0x5550fff05550fff,0xf555f000f555f000,0x4444ffff4444ffff,0xffffee00ffffee00,0xeeaacc00eeaacc00,0xffff3300ffff3300,0xffcceeccffcceecc,0xa888a888a888a888,0x5500000055000000,0xffff4444ffff4444,0x3030303030303030],[0xc0c0c0c0c0c0c0c0,0x1f1f1f1f1f1f1f1f,0x8a8a8a8a8a8a8a8a,0xec00ec00ec00ec00,0xfef0fef0fef0fef0,0xeee0eee0eee0eee0,0xa0ffa0ffa0ffa0ff,0xfaf0faf0faf0faf0,0xf0a0f0a0f0a0f0a0,0xf0c0f0c0f0c0f0c0,0xdd00dd00dd00dd00,0xcf00cf00cf00cf00,0xff88ff88ff88ff88,0xaa00aa00aa00aa,0xeaaae000eaaae000,0x8888f0f08888f0f0],[0xff1fff00ff1fff,0xaafaaa00aafaaa,0x3311111133111111,0x77777700777777,0xf0f0e000f0f0e000,0xcccceecccccceecc,0x11ffffff11ffffff,0xeeccffffeeccffff,0xddff0000ddff0000,0x1050f0f01050f0f0,0xff444444ff444444,0xcc444444cc444444,0x5555dddd5555dddd,0x5555111155551111,0x55ff11ff55ff11ff,0xff008800ff008800],[0x8080f0f08080f0f0,0x8888ff888888ff88,0x1100ff001100ff00,0xffff1111ffff1111,0xaa000000aa00,0xa000f0f0a000f0f0,0x5555500055555000,0x3333300033333000,0xcccccc00cccccc,0x5555f5f55555f5f5,0x5555ff555555ff55,0xcc00ee00cc00ee00,0xff00ee00ff00ee00,0xffffeeeeffffeeee,0x3f3f3f3f3f3f3f3f,0x3131313131313131],[0x3311331133113311,0x3303330333033303,0x55f555f555f555f5,0x5f0f5f0f5f0f5f0f,0xffe0ffe0ffe0ffe0,0x5f005f005f005f00,0xfac8fac8fac8fac8,0xfeccfeccfeccfecc,0xfca8fca8fca8fca8,0x3ff03ff03ff03ff,0xd0d0d0d0d0d0d0d0,0xf500f500f500f500,0xf050f050f050f050,0xaf00af00af00af00,0x88aa88aa88aa88aa,0xc0f0c0f0c0f0c0f0],[0xa0aaa0aaa0aaa0aa,0xffa0ffa0ffa0ffa0,0xee00ee00ee00ee,0xcceecceecceeccee,0x7777777777777777,0xfcf0fcf0fcf0fcf0,0x55fff00055fff000,0xaaaaf000aaaaf000,0xccfff000ccfff000,0x9999bbbb9999bbbb,0x1fff00001fff,0xe0000000e000,0xe000f0f0e000f0f0,0x1110fff01110fff,0x1000f0001000f000,0xd0d0f0f0d0d0f0f0],[0xee00e000ee00e000,0x11111fff11111fff,0x1111f1f11111f1f1,0xe000f000e000f000,0x11ff00ff11ff00ff,0xee00fe00ee00fe00,0xfeccf000feccf000,0xeecce000eecce000,0xeeccea00eeccea00,0x55ff500055ff5000,0x9999333399993333,0xaa00f0f0aa00f0f0,0x5555f0005555f000,0xaa00f000aa00f000,0xfe00cc00fe00cc00,0xfeccccccfecccccc],[0x5ffffff05ffffff,0xff88a888ff88a888,0xaa555555aa555555,0xcc333333cc333333,0x55ff05ff55ff05ff,0x8800ff008800ff00,0x8888f8f88888f8f8,0xbbbb1111bbbb1111,0xee000000ee00,0xff11ff00ff11ff,0xeeeefefeeeeefefe,0xffffe0c0ffffe0c0,0xbb33aa00bb33aa00,0xaa00eeccaa00eecc,0x8800aa008800aa00,0xaa00faf0aa00faf0],[0xaaaaf0f0aaaaf0f0,0xcc00eeaacc00eeaa,0x8800aaaa8800aaaa,0xc000f0f0c000f0f0,0xcc00fcf0cc00fcf0,0xfeeeccccfeeecccc,0xeeeeeccceeeeeccc,0xaa00a000aa00a000,0x55555fff55555fff,0xeeeeeaaaeeeeeaaa,0xf5550000f5550000,0xff004400ff004400,0xaaaa2200aaaa2200,0x7777555577775555,0xc000f000c000f000,0x33ff00ff33ff00ff],[0x5555050555550505,0x8888a8a88888a8a8,0xcc00fc00cc00fc00,0x3333030333330303,0x8888aa888888aa88,0x3333003333330033,0xffff8800ffff8800,0x4444cccc4444cccc,0xaaaa8800aaaa8800,0xffffddddffffdddd,0xffff5500ffff5500,0xaaaaffaaaaaaffaa,0xffffffff00000000]]

def s0_T : Nat := 13599952493558414524
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,8,16,32,128]
def s0_QM : List Nat := [1,2,64]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,5,2]]
def s0_d_3 : List (List Nat) := decSt W_tab 334 [0x6d076,0x6d065,0x1b676]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 3 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 334 [0x6d060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 5 [0x43210]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 5 := lowSearchA s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 3399988123389603631
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOKA s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceDA := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SlicePropA s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : TabsA := (s1_C.map (mkCutA s1_Z),[],[0,1,2,3,5],[4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsPA s1_R s1_T s1_t := mkTabsPA (cutsGoodA s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [1,2,4,8,32]
def s1_QM : List Nat := [16,64,128]
def s1_C16 := toC16 s1_t.cuts
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfgA s1_R s1_T s1_E s1_t 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 := mkDagCfgA s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := decSt W_tab 334 [0x6d060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 4 := lowSearchA s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 11212726789901884315
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceDA := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[[]],[0,1,3,4,7],[2,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [1,2,8,16,128]
def s2_QM : List Nat := [4,32,64]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3,4]]
def s2_d_2 : List (List Nat) := decSt W_tab 334 [0x1cb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelNA s2_T 2 s2_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := by decide +kernel
def s2_d_3 : List (List Nat) := decSt W_tab 334 [0x1b696,0x9418ec,0x6d065,0x6d1b5,0x1b676]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelNA s2_T 3 s2_d_3 := levelStepA_fast (nl := 1) (nx := s2_x_2) (decHints s2_P 1 [0]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 5 = s2_d_3.length := by decide +kernel
def s2_d_4 : List (List Nat) := decSt W_tab 334 [0x6d060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelNA s2_T 4 s2_d_4 := levelStepA_fast (nl := 5) (nx := s2_x_3) (decHints s2_P 5 [0x88880]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 5 := lowSearchA s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 8029759185026510703
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[[],[0]],[0,1,2,3,5,6],[4,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [1,2,4,8,32,64]
def s3_QM : List Nat := [16,128]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 3 6 2 4 1365 4095 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,4,5,8,2,15,7,10,11,12,16,19,9,24,18],[25,23,3,13,14,6]]
def s3_d_2 : List (List Nat) := decSt W_tab 334 [0x4734,0x82ae]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelNA s3_T 2 s3_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_2 : 2 = s3_d_2.length := by decide +kernel
def s3_d_3 : List (List Nat) := decSt W_tab 334 [0x6dd82,0x7cb14,0x941920,0x6d29b,0x7158d,0x1fa4e,0x6d0db,0x6d26c,0x6d060,0x6d83b,0x3735c,0x7518a,0xaa3b42]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [0x8080]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 13 = s3_d_3.length := by decide +kernel
def s3_d_4 : List (List Nat) := decSt W_tab 334 [0x8e3dd58,0x8f4e19c,0x8e3dd76,0x6d094,0xce90d838,0x8e3dd49,0x6d1b5,0x8e3dd56,0x1b676]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelNA s3_T 4 s3_d_4 := levelStepA_fast (nl := 13) (nx := s3_x_3) (decHints s3_P 23 [0x9db4295bbb319cb884272b682cb8800]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 9 = s3_d_4.length := by decide +kernel
def s3_d_5 : List (List Nat) := decSt W_tab 334 [0x6d060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelNA s3_T 5 s3_d_5 := levelStepA_fast (nl := 9) (nx := s3_x_4) (decHints s3_P 14 [0x888388885b88880]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 6 := lowSearchA s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 11502087481254191007
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceDA := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[],[0]],[0,1,2,3,4,7],[5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [1,2,4,8,16,128]
def s4_QM : List Nat := [32,64]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 0 3 6 2 4 1365 4095 s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,3,4,1,2]]
def s4_d_2 : List (List Nat) := decSt W_tab 334 [0xfc04]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelNA s4_T 2 s4_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 1 = s4_d_2.length := by decide +kernel
def s4_d_3 : List (List Nat) := decSt W_tab 334 [0x6d094,0x6d1b5,0x1b676]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 1) (nx := s4_x_2) (decHints s4_P 1 [0]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 3 = s4_d_3.length := by decide +kernel
def s4_d_4 : List (List Nat) := decSt W_tab 334 [0x6d060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 3) (nx := s4_x_3) (decHints s4_P 5 [0x83810]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 5 := lowSearchA s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 10055284024492657547
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceDA := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[],[0,1,3,7],[2,4,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [1,2,8,128]
def s5_QM : List Nat := [4,16,32,64]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := decSt W_tab 334 [0x6d060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelNA s5_T 3 s5_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelNA_nil s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 4 := lowSearchA s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceDA := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := decSt W_tab 334 [0x6d060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelNA s6_T 3 s6_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelNA_nil s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 4 := lowSearchA s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 11236934007271824369
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (3689348814741910323,6,[2,3,0]) := mkSliceA (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SlicePropA s7_R s7_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SlicePropA s7_R s7_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SlicePropA s7_R s7_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SlicePropA s7_R s7_T (1085102592571150095,4,[3,0,1]) := mkSliceA (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SlicePropA s7_R s7_T (6148914691236517205,4,[2,3,1]) := mkSliceA (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SlicePropA s7_R s7_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceDA := [(3689348814741910323,6,[2,3,0]),(17361641481138401520,5,[0,1,3]),(18374966859414961920,5,[0,1,2]),(12297829382473034410,5,[1,2,3]),(1085102592571150095,4,[3,0,1]),(6148914691236517205,4,[2,3,1]),(14757395258967641292,4,[0,2,3])]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SlicePropA s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_6
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,1)]),(0,[(0,2,1),(2,3,0)]),(1,[(0,0,2)]),(0,[(0,2,1),(2,0,0)]),(2,[]),(3,[]),(3,[(2,1,0)]),(0,[(0,2,0),(2,3,0)]),(3,[(2,2,0)]),(0,[(0,2,0),(2,1,0)]),(1,[]),(2,[(2,2,0)]),(1,[(2,2,0)]),(0,[]),(0,[(0,2,0)]),(3,[(2,0,0)]),(1,[(2,1,0)]),(2,[(2,1,0)]),(1,[(2,0,0)]),(0,[(2,2,0)]),(0,[(2,1,0)]),(0,[(2,2,0),(2,1,0)]),(0,[(2,2,0),(2,0,0)]),(0,[(2,0,0)]),(4,[]),(5,[]),(6,[]),(2,[(0,0,2)]),(2,[(2,0,0)]),(0,[(0,2,0),(2,2,0)]),(0,[(1,2,0),(0,2,1)]),(0,[(1,2,0),(0,3,1)]),(0,[(0,2,1),(2,2,0)]),(0,[(0,0,1)]),(2,[(1,1,2)]),(0,[(1,0,1)]),(0,[(2,2,0),(1,3,0)]),(0,[(2,2,0),(1,3,1)]),(0,[(2,0,0),(2,1,0)]),(0,[(1,2,0)]),(0,[(1,2,1)])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[]],[0,4,5,6,7,8,9,11,12,15],[1,2,3,10,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [1,16,32,64,128,256,512,2048,4096,32768]
def s7_QM : List Nat := [2,4,8,1024,8192,16384]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 41 63 10 6 64 18300341342965825 1152921504606846975 s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[5,10,4,13,25,24,26,8,20,19,23,6,12,0,18,11],[17,28,15,16,14,41,48,2,43,44,50,51,42,45,46,22],[49,54,33,21,47,52,65,27,72,73,75,76,80,81,82,83],[85,90,110,112,115,116,117,118,122,126,3,53,55,56,60,61],[62,64,68,69,70,74,78,79,84,89,91,92,96,98,101,103],[104,105,107,108,109,111,114,119,120,123,125,127,128,130,131,132],[133,135,137,138,140,142,38,1,57,59,63,66,71,86,87,88],[93,31,94,97,99,102,106,113,121,124,129,34,134,136,139,141],[143,145,146,147,148,150,35,154,155,156,167,168,169,170,172,176],[177,182,185,186,9,58,67,77,95,100,144,149,152,153,159,160],[162,163,165,166,171,174,175,178,180,181,183,184,187,188,190,192],[195,198,200,201,39,40,7,29,30,32,151,157,158,36,161,37],[164,173,179,189,191,193,194,196,197,199,202,203,204,205,206]]
def s7_d_4 : List (List Nat) := decSt W_tab 334 [0x23cee68,0x23c3292,0x6bd5514,0x821cd710,0x8e59abd,0x6b0764a,0x6b0764b,0xf9b32ac,0x6ae4082,0x7ce70ac,0x5979aae,0x6ac8e0c,0x23d2fa4]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 13 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := decSt W_tab 334 [0xba8e5c0c9,0x8ba3febf0,0x8c9babc84,0xbaf7e6a8a,0xa81538ee20,0xbe292b91c,0x2c5eb2913d0,0x6ab544a,0x8fccf0b0c,0x4b8400dc,0xba8eff754,0xa8175487d4,0x8ba2ee7a2,0x8d70de5de,0xbbcd193e4,0xbbd1c783c,0x23ad8940a84,0xbbcd1940a,0x8e3dd72,0xbbcd193ee,0x25c2dbae,0x8ba3fec78,0x8bb7e3bf8,0x8ca63305a,0x1fe1a488b0,0xbb03997cc,0x8bb7ad470,0xa815d58890,0x8bb03acdd,0x9c9208936,0xcaee4373c,0x8ba317cf3,0xb994b8dde,0xa81500c3ae,0xa815010707,0xa81502bacd,0x8ba2ee866,0x8ba314775,0xb994b5860,0x8ba892593,0x8b3df8878,0xb99a3367e,0x8b61814cc,0xb9bdbc2d2,0x2ea90c998,0x8ba2ee837,0xb994bad2e,0x97fdbe28c,0x97fdbf4b3,0x10d80fa2a12,0x97fdbe316,0x12b6a7e1950,0xad5debb18,0x9aa0e1c65,0x8ba2ee807,0x1448e80044c,0x2cf8e53b060,0xf8c31235,0x1448e8004d7,0x8e3ddd7,0x10d80fbd602,0x8ba5b2811,0x8ed43470e,0xbd306f514,0x24392a600af,0x1b8751336cf,0x8552190d3d,0xba8d4bc86,0xba8d4cd5d,0xba8d68123,0xb994abd26,0x1730597568,0x8ba30ca35,0x8b3872d1a,0xb994adb20,0x8ba46c2b7,0x8b39d259c,0xb9960d3a2,0x8b5d5b1f0,0xb9b995ff6,0x1bb542f0c78,0x2ea4e66bc,0xff01f44383,0xada4fce88,0x8bb835899,0xff01f0e604,0xb994b4ca2,0xa02e39fd5,0x8ba2ee86a,0x1b8751336cc,0xfc1e640b42,0xfc1f1f42f4,0x8b387e126,0x8bb850b0d,0x12a78666294,0x927065dad,0x9270143be,0x999a66e69c,0x1be40a67bf5,0x8ba3ad85b,0x8ba2eee0a,0x8c31114ec,0xba8d4c2f2,0x8ba30a46a,0x8c312cb4c,0xba8d67952,0xb994ac3a4,0x1730597e80,0x8ba317ba5,0xa81505e503,0x8bb86becc,0x919ae096e,0xbff71b774,0x8b5c813d0,0xb9b8bc1d6,0x2ea40c89c,0x8bbd87391,0x8bb86bed1,0x919ae0ff4,0xbff71bdfa,0xae0f96bb5,0xa3a691aa3,0x200e52f3ce2,0x8bbdbdb19,0x1be3e672b03,0x1be3e620fc4,0x8ba392740,0x6b59358,0x8ba392736,0x8ee1d06,0x8bad76af5,0xb99534914,0x8b467b5b8,0x98f62930c,0x1bb589e61b4,0x8b38f9b04,0x24490d4,0x8baea2461,0xb9987fa3e,0xc8d942bfa,0x203caf2eaf2,0xb9b8f3a54,0xa3ed6c934,0x1bb58a01814,0x8b5cb8c44,0x4808214,0xcef4d8dfa,0x203caf4a152,0x8bb887290,0xc75263a8c,0x8b533f312,0x4734f7e00,0x8b387f9f0,0xa765a7f46,0x121c2ac0c40,0x8b387dbee,0x6ac316a,0x9a7d0776e,0x2ea56e990,0x43e0294c0,0x141a21486f0,0xb994b8b42,0x23cd302,0xb994bf63e,0xb9afb08a0,0xb994bf8da]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 13) (nx := s7_x_4) (decHints s7_P 112 [0x4a21d804af3d700d9870d9888888859,0x495a705a88b0827070c91a1a328810a0,0xb06b126b4969eb8f91498a9bb001803b,0xb739eb39e9ab719e9fb39197acaba6ab,0x7728792ada2550a11be979092988e91,0x223a731d]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 166 = s7_d_5.length := by decide +kernel
def s7_d_6 : List (List Nat) := decSt W_tab 334 [0x8ba3febd9,0x8ba671268,0x6e37e80,0x8ba4a2264,0x8ff1834,0xb62f8cd0b5c,0xdb4b6db78e8c,0xb62ff65a43e,0x8c9baab8e,0xb62ff65a434,0xbaf7e5994,0xb63fecb8206,0x8bb03acd8,0x8ba2ee81f,0x3cf5d91e1f966,0x185691c33e9c6,0xa81500c35e,0x8ba2ee7f6,0x8ba2f2b4f,0x8ba30df15,0x8b38741fa,0xb62e9323aa0,0xb994af000,0x97fdbe275,0x18569e1e0e488,0x9aa0e1b10,0xf8c310e0,0x97fdbe3bd,0xc64d0e163bc,0x10d80fa191c,0xb6322ee3fb7,0x8ba5b280c,0xd9ad9ab246f,0xc536e4b4f5f,0xb62f8bc070f,0xba8d4bc6f,0x8ba2ee796,0x8ba2ef86d,0x8ba30ac33,0xb62e93207c8,0x8b3870f18,0xb994abd1e,0x14cb545093518,0x8bb835744,0xff01f4445d,0x14cb48caf7486,0xff01ef291e,0x8ba2ee7ed,0xa02e39fd0,0xc536e4b4f57,0x97288a81d,0xc536e4b4f5c,0xfc1e6404bc,0x8ba2ee820,0x8bb850b08,0x185691c33e997,0x12a786b75fd,0x185691c33e9a6,0x12a78665c0e,0xbdca20057d0,0xbf0ea5a1a40,0x927065da8,0xb62f8bc0707,0x8ba3ad085,0x8ba3ad1d5,0x8ba2ee784,0x8c3110e66,0xba8d4bc6c,0x8ba2ee81e,0xdb4b6da68a37,0xa81505dd2d,0xa81505de7d,0x8ba7d335c,0x8ba30a1c3,0xb62e931fd58,0x8b38704a8,0xb62e931fd4e,0xb994ab2ae,0x8ba7d3361,0xa3a6912cd,0x1be3e67232d,0x6b07563,0x8ba2eee0c,0x6ab5a24,0x8ba2eee02,0x8e3e3d2,0x8ba30a46c,0x6ad1084,0x8ba30a462,0x8e59a32,0x8bad76af0,0xb62e93210e0,0xb994ac640,0x8b4b448a6,0x98f628c86,0x1bb589e5b2e,0x8b3871830,0x23c0e00,0x8baea245c,0xb9a4f1c4c,0xc8d942574,0x203caf2e46c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelNA s7_T 6 s7_d_6 := levelStepA_fast (nl := 166) (nx := s7_x_5) (decHints s7_P 1234 [0x5a5256563003080a0598d91e01e5934,0x3003088e95c9600ca56c9653e06a557b,0x851d6596593e08831d59083a156596,0x2901609b5b5a39b3a5053d9888d6d596,0xb393395b9a39290a2929513912b61d18,0xa70eab727234d724b8a091a8260ea39f,0xa1d2e6d3006c956314054ea7ab7372b6,0xfaa1d52421410d500d441b5638c1d668,0xe1d40d1d5542f6d0443141fa88d1d7b0,0xd8368840d4020d81b4b1d41010f1d5,0x50795c1d551010181b0be1d030d8a989,0x2b744d09fa64d2fa210d554d20b0b50d,0x890d0f9874d00f909d0580b1bf1d0c6d,0x94d113e0807d1a4d01e132d3b632e088,0xa4da912d80b368c4d1152d94d0011b4d,0x6b2b77272724b90d82062da988b0892b,0x6d4d300615596593240590474962d707,0x1192d0100104e4d590141092d04872d6,0xb474d4a041543248888b2d59f9a2d0d9,0xc2dcb694d4d420442088f4d40b2df3d1,0xf4d0a0d0ba912db900d59593688d0d40,0x390a72d2905df951b0df915285181b1b,0xa4910d82deb2282821b0b1be2d021d3b,0x23d82215632e015d380b0b1bc0d090d1,0x39511501898911d8b08923d0b0b36255,0x9441c913d16243063397911d8039ab3b,0x10825d1aa43d1113131663e4d0433d1c,0x8b126b663d69694b39943d690e194004,0x9490963d309ab733d6b235d73d253d49,0xd231663504283d594459222d63014684,0x999993d4b39945d1919400428255aa45,0x851a2d579792993d329fb3983d511521,0x40c2d04240b3d6a3d655d3135d327b50,0x8b9a0da900d36888c3d18b6955d1965d,0xb5d51b75d1795d2d15256304882bc3d1,0x10d12122c5d51bd3d1a3d5b0d3952121,0x137d4412181d201063881b85d1b3dab7,0x998b69d5d18b697b86940bb0420d1012,0xd1544304898b9d5d18b98937d30d365b,0x9d0da940d0ba98a9194b36847d368229,0x3b3947dfb3969513950d1504408f5d0a,0x799c0d27f0d2704400bf5d039e0d399b,0x449d439d000806d0760d77b2b757dab,0x46987d0469d6941941959d000867d4cb,0xe194998a7d0489d65d41941979d0097d,0x194088826d3cb0198bc3da7da987da93,0x999d393b26d169d3d692bab398b69c7d,0xdab1806993d7ab7d3967d39e7d69d7d6,0x46d29985d5bba9976999f7d194086b36,0x9963dba97d777d718d9908d99a9d75b,0x995db970d294b88a91b363b0b56dfb27,0x295bf2d1e2938db928db92929db26d1b,0xd8903d092bb90ba92b368fbcbf5d18b3,0xb02d1e0958d8948d890909eb46d289a5,0x6c7d12b9d36160462babdb06d25b309f,0x68dab749879b5d279c5d20b155168d13,0xb28d5805c9d8bb118b66d149e3d4980d,0x5d115188d829d7d15e9d5d9d91d5117,0xdfb3979515797be7d182982950ad5f9d,0xa8d791ad797b76d279e3d7901d794998,0x86d16d20b179eae3d88d4978d49b8d79,0x7ab7722298d36f7d3615266046b6de3d,0x2495ad73d74ad34d22bb48d770782ad7,0x49495b18d149ab76ad22b8d090908d]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 102 = s7_d_6.length := by decide +kernel
def s7_d_7 : List (List Nat) := decSt W_tab 334 [0x8ba3febcc,0x8ba2ee7a6,0x97fdbe268,0x8ba2ee77f,0xff01f44308,0x97288a818,0x12a786b75f8,0x8ba3ad080,0xa81505dd28,0x8ba2ee777,0x6b06d8d,0x6b06edd,0x8ba2ee786,0x6ab539e,0x8ba2ee77c,0x8e3dd4c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelNA s7_T 7 s7_d_7 := levelStepA_fast (nl := 102) (nx := s7_x_6) (decHints s7_P 453 [0x330086a0081a1e084a003e30d9000333,0x1d2b1c950410004289a48da34888e900,0x1d011e08871d161dc914d0d6d404d155,0x11a1dc8d1e0834d0011eac8d00301109,0x920091d04d904110d9a4844d348b1d00,0xd288f1d59e1d0f6d42820d25959d1d5,0x80dd8d1e002d82200382270dd8d23e06,0x1112d1e13e37bd1d0174d11133082288,0x22e382a4d2227b51d33832d1e133890d,0x5017d9a5bbaa1e2852d33842d1207d22,0x4d592daa872d2112aa15862d352820d1,0x2211101c2d122104d1abe5db2d2a2d1e,0x1000f4d030112211b0de5d8a0d21e131,0xb42d1990dcb00e1d00014d000cb82000,0xd1922d1905d003d0f2d08888e2d195b5,0x92d4b9b6b61d3e3888801d4b305b5bb4,0xe929211163d13101118883b6be2d335b,0x6bc0d11a2d152dbb11bb14b40d1171d1,0xd294b50d8a2955d193d145d183b33d29,0xb122265d232822287b43d296bd0d31c4,0xe0d22b2d222eb232deb2260d25bab2a8,0x95bab3a09d3d275d2c3d23b1b25d096b,0x3b1b53d096bf0d3284d0]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_x_7 := toC16 s7_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_7 : 16 = s7_d_7.length := by decide +kernel
def s7_d_8 : List (List Nat) := decSt W_tab 334 [0x6b06d88]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_8 : LevelNA s7_T 8 s7_d_8 := levelStepA_fast (nl := 16) (nx := s7_x_7) (decHints s7_P 20 [0x8888da38888ca36a38888d93]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 9 := lowSearchA s7_B s7_l_8 (by decide +kernel)

def s8_T : Nat := 3182967604875373612
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceDA := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32]
def s8_QM : List Nat := [1,2,16,64,128]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4]]
def s8_d_2 : List (List Nat) := decSt W_tab 334 [0x2c5d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelNA s8_T 2 s8_d_2 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_2 : 1 = s8_d_2.length := by decide +kernel
def s8_d_3 : List (List Nat) := decSt W_tab 334 [0x6dd6b,0x6d094,0x6d065,0x6d1b5,0x1b676]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelNA s8_T 3 s8_d_3 := levelStepA_fast (nl := 1) (nx := s8_x_2) (decHints s8_P 1 [0]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 5 = s8_d_3.length := by decide +kernel
def s8_d_4 : List (List Nat) := decSt W_tab 334 [0x6d060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 5) (nx := s8_x_3) (decHints s8_P 5 [0x88880]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 5 := lowSearchA s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 9476562641788044163
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceDA := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[[],[1]],[0,1,7],[2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [1,2,128]
def s9_QM : List Nat := [4,8,16,32,64]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,3,1,5,2]]
def s9_d_3 : List (List Nat) := decSt W_tab 334 [0x6d076,0x6d065,0x1b676]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelNA s9_T 3 s9_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 3 = s9_d_3.length := by decide +kernel
def s9_d_4 : List (List Nat) := decSt W_tab 334 [0x6d060]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelNA s9_T 4 s9_d_4 := levelStepA_fast (nl := 3) (nx := s9_x_3) (decHints s9_P 5 [0x43210]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 5 := lowSearchA s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 11092816620139158001
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (6148914691236517205,4,[2,3,1]) := mkSliceA (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SlicePropA s10_R s10_T (12297829382473034410,4,[1,2,3]) := mkSliceA (w := 1) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SlicePropA s10_R s10_T (17361641481138401520,5,[0,1,3]) := mkSliceA (w := 4) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SlicePropA s10_R s10_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SlicePropA s10_R s10_T (1085102592571150095,5,[3,0,1]) := mkSliceA (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SlicePropA s10_R s10_T (3689348814741910323,4,[2,3,0]) := mkSliceA (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceDA := [(6148914691236517205,4,[2,3,1]),(12297829382473034410,4,[1,2,3]),(17361641481138401520,5,[0,1,3]),(14757395258967641292,4,[0,2,3]),(1085102592571150095,5,[3,0,1]),(3689348814741910323,4,[2,3,0])]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_5
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(2,0,0)]),(2,[(2,1,0)]),(4,[]),(4,[(0,1,0)]),(2,[(2,2,0)]),(5,[]),(4,[(2,2,0)]),(2,[(0,0,2)])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[[],[0]],[0,4,5,6,7,8,11,12,15],[1,2,3,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [1,16,32,64,128,256,2048,4096,32768]
def s10_QM : List Nat := [2,4,8,512,1024,8192,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 12 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[6,2,0,9,1,4,3,8,13,14,15,27,16,17,20,24],[25,10,28,12,21,5,23,26,30,18,19,22,7,43,29,46],[49,47,31,32,33,34,35,36,38,39,41,42,44,45,56,11],[64,68,72,73,76,37,40,66,70,77,80,67,71,81,48,86],[87,50,78,82]]
def s10_d_4 : List (List Nat) := decSt W_tab 334 [0x822c28f4,0x80d45d6e,0x6bc75fa,0x8f4ffa8,0x8f51875,0x80ec2504,0x1b59eebec,0x8e3dd72,0x25c2dbae,0x7faa810,0x8e3de43,0x80d45827,0x80d2a702,0x6b59358,0x8ee1d06,0x4808214,0x4807598,0xa9cbc98,0x23cbd96]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 19 = s10_d_4.length := by decide +kernel
def s10_d_5 : List (List Nat) := decSt W_tab 334 [0x2520462d058,0x6b07aaa,0xa81500c340,0x8b3871ad6,0xb994ac8dc,0x8ba3febd9,0x8ba4a2264,0x8ff1834,0xa81511c784,0x8c9baab8e,0xbaf7e5994,0xff01f44315,0xb9990768f,0xa81500c337,0x8ba30ac33,0x8b3870f18,0xb994abd1e,0xa8d1c9e37c,0xff01f4445d,0xff01ef291e,0xff0427b2cc,0xa81500c331,0x80d451a1,0xa81500c334,0x80d0ea1c,0x8ba30a1c3,0x8b3870744,0xb994ab54a,0x6b07563,0x6ad1084,0x8ba30a462,0x8e59a32,0x8b3871830,0x23c0e00,0x8b3870bb4,0xb994ab9f6,0xb9a4f1c4c,0x23c0184,0x8ba2ee77c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelNA s10_T 5 s10_d_5 := levelStepA_fast (nl := 19) (nx := s10_x_4) (decHints s10_P 87 [0xb098eb648db1eb2888b98bb82ab482b9,0x58d98fb084a88d9db45290b4bab12b2,0x8f9532bcb990b8903998eb32db7795a0,0x70a99a058a0a55586a7397a50751]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 39 = s10_d_5.length := by decide +kernel
def s10_d_6 : List (List Nat) := decSt W_tab 334 [0x8ba2ee788,0x8ba3febcc,0x8ba2ee77f,0xff01f44308,0x80d4504c,0x8ba2ee779,0x6b06edd,0x6ab539e,0x8ba2ee77c,0x8e3dd4c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelNA s10_T 6 s10_d_6 := levelStepA_fast (nl := 39) (nx := s10_x_5) (decHints s10_P 173 [0xfb4100460d2b2b3284b32282b32ab210,0x922894a8e9270ddb1120628c94646948,0xb80d112b3b4bbb4880a4106a43e9288f,0xdc0dca63636338108211888ca8a0d112,0xd991bd0d03dad9992bf9d98363636800,0x1b00d1b11d002bf0d2b4b4b7b4e08820,0x30d51d8ea752b31d2ba91007a638281b,0xd2ba1d091d75754b6b78a5871d81b0b,0x50d52b1]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 10 = s10_d_6.length := by decide +kernel
def s10_d_7 : List (List Nat) := decSt W_tab 334 [0x6b06d88]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelNA s10_T 7 s10_d_7 := levelStepA_fast (nl := 10) (nx := s10_x_6) (decHints s10_P 21 [0x88bb085989bcb10879108ab108b9]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 8 := lowSearchA s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 3242359731213249791
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (12297829382473034410,6,[1,2,3]) := mkSliceA (w := 1) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceDA := [(12297829382473034410,6,[1,2,3])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[0,1,2,3,4,5,6,7,10,11,13],[8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [1,2,4,8,16,32,64,128,1024,2048,8192]
def s11_QM : List Nat := [256,512,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 1 31 11 5 32 1162219258676257 36028797018963967 s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_6 : List (List Nat) := decSt W_tab 334 [0x6b06d88]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelNA s11_T 6 s11_d_6 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x7fe0]) s11_cfg (LevelNA_nil s11_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 7 := lowSearchA s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 9478814475961992075
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (18374966859414961920,5,[0,1,2]) := mkSliceA (w := 8) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SlicePropA s12_R s12_T (71777214294589695,4,[0,1,2]) := mkSliceA (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SlicePropA s12_R s12_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SlicePropA s12_R s12_T (1085102592571150095,4,[0,3,1]) := mkSliceA (w := 0) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceDA := [(18374966859414961920,5,[0,1,2]),(71777214294589695,4,[0,1,2]),(12297829382473034410,5,[1,2,3]),(1085102592571150095,4,[0,3,1])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[(0,0,2)]),(2,[]),(0,[]),(2,[(2,0,0)]),(0,[(2,1,0)]),(3,[]),(2,[(2,1,0)]),(0,[(2,2,0)])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[[]],[0,1,3,7,8,9,15],[2,4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [1,2,8,128,256,512,32768]
def s12_QM : List Nat := [4,16,32,64,1024,2048,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[3,4,11,12,14,15,1,5,6,7,10,0,13,18,19,20],[8,16,17,2,9]]
def s12_d_4 : List (List Nat) := decSt W_tab 334 [0x8e3fa5c,0x73dba14,0x8e412d6,0x6b06e8b,0x6b08b91,0x6ab7052,0x6b06e03,0x245e3c2b0,0x92b5b71,0x281be56,0x6ad1084]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelNA s12_T 4 s12_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelNA_nil s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_4 : 11 = s12_d_4.length := by decide +kernel
def s12_d_5 : List (List Nat) := decSt W_tab 334 [0x6b06d9e,0x97288a818,0x8e412c0,0x8ba2ee779,0x6b06edd,0x6ab539e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelNA s12_T 5 s12_d_5 := levelStepA_fast (nl := 11) (nx := s12_x_4) (decHints s12_P 38 [0x72b4808fb6b93b3663b23988bb398829,0xc9ab3b09b895809db70878]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 6 = s12_d_5.length := by decide +kernel
def s12_d_6 : List (List Nat) := decSt W_tab 334 [0x6b06d88]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelNA s12_T 6 s12_d_6 := levelStepA_fast (nl := 6) (nx := s12_x_5) (decHints s12_P 18 [0x1151988b001e13122b3e05b0]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 7 := lowSearchA s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 12461650318627745008
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (6148914691236517205,5,[1,2,3]) := mkSliceA (w := 0) s13_B s8_B s8_L (by decide +kernel)
def s13_Z : List SliceDA := [(6148914691236517205,5,[1,2,3])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [16,32,64,128,1024,2048,8192,32768]
def s13_QM : List Nat := [1,2,4,8,256,512,4096,16384]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := decSt W_tab 334 [0x6b06d88]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelNA s13_T 5 s13_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x5e0]) s13_cfg (LevelNA_nil s13_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 6 := lowSearchA s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 648246762825255167
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,11,15),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SlicePropA s14_R s14_T (12297829382473034410,4,[1,2,3]) := mkSliceA (w := 1) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceDA := [(12297829382473034410,4,[1,2,3])]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[0,1,2,3,4,5,6,7,11],[8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [1,2,4,8,16,32,64,128,2048]
def s14_QM : List Nat := [256,512,1024,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := decSt W_tab 334 [0x6b06d88]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelNA s14_T 4 s14_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 1 [0]) s14_cfg (LevelNA_nil s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 5 := lowSearchA s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 12304021926451391168
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceDA := [(14757395258967641292,4,[0,2,3])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [64,128,512,2048,8192,32768]
def s15_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 1 1023 6 10 1024 1127000493261825 1152921504606846975 s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := decSt W_tab 334 [0x6b06d88]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelNA s15_T 4 s15_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelNA_nil s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 5 := lowSearchA s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 11077712766343835921
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (11574427654092267680,5,[1,3,4]) := mkSliceA (w := 5) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SlicePropA s16_R s16_T (6124988953138320640,4,[2,4,1]) := mkSliceA (w := 8) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SlicePropA s16_R s16_T (1085086035472220160,5,[0,1,3]) := mkSliceA (w := 16) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SlicePropA s16_R s16_T (17361641481138401520,9,[0,1,3,4]) := mkSliceA (w := 4) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SlicePropA s16_R s16_T (17294086455919964160,5,[0,1,4]) := mkSliceA (w := 12) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SlicePropA s16_R s16_T (2459565876494606882,5,[2,4,3]) := mkSliceA (w := 1) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SlicePropA s16_R s16_T (3472328296227680304,6,[3,4,0]) := mkSliceA (w := 4) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SlicePropA s16_R s16_T (17361376567555522560,5,[0,1,3]) := mkSliceA (w := 20) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SlicePropA s16_R s16_T (13889313184910721216,4,[0,3,4]) := mkSliceA (w := 6) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SlicePropA s16_R s16_T (18374966859414961920,8,[0,1,2,4]) := mkSliceA (w := 8) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SlicePropA s16_R s16_T (5787213827046133840,4,[3,4,1]) := mkSliceA (w := 4) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SlicePropA s16_R s16_T (1080880403494997760,5,[4,0,1]) := mkSliceA (w := 8) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SlicePropA s16_R s16_T (12249977906276641280,4,[1,2,4]) := mkSliceA (w := 9) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_13 : SlicePropA s16_R s16_T (3689348814741910323,7,[2,4,3,0]) := mkSliceA (w := 0) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_14 : SlicePropA s16_R s16_T (4222189076152335,4,[4,0,1]) := mkSliceA (w := 0) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_15 : SlicePropA s16_R s16_T (1085102592571150095,7,[4,0,1,3]) := mkSliceA (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_16 : SlicePropA s16_R s16_T (12297829382473034410,6,[1,2,4,3]) := mkSliceA (w := 1) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_17 : SlicePropA s16_R s16_T (67555025218437360,4,[4,0,1]) := mkSliceA (w := 4) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_18 : SlicePropA s16_R s16_T (6148914691236517205,5,[2,3,4,1]) := mkSliceA (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_19 : SlicePropA s16_R s16_T (3674993371882992384,4,[2,4,0]) := mkSliceA (w := 8) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_20 : SlicePropA s16_R s16_T (14699973487531969536,4,[0,2,4]) := mkSliceA (w := 10) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_21 : SlicePropA s16_R s16_T (14757395258967641292,5,[0,2,3,4]) := mkSliceA (w := 2) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_22 : SlicePropA s16_R s16_T (217020518514230019,4,[4,3,0]) := mkSliceA (w := 0) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceDA := [(11574427654092267680,5,[1,3,4]),(6124988953138320640,4,[2,4,1]),(1085086035472220160,5,[0,1,3]),(17361641481138401520,9,[0,1,3,4]),(17294086455919964160,5,[0,1,4]),(2459565876494606882,5,[2,4,3]),(3472328296227680304,6,[3,4,0]),(17361376567555522560,5,[0,1,3]),(13889313184910721216,4,[0,3,4]),(18374966859414961920,8,[0,1,2,4]),(5787213827046133840,4,[3,4,1]),(1080880403494997760,5,[4,0,1]),(12249977906276641280,4,[1,2,4]),(3689348814741910323,7,[2,4,3,0]),(4222189076152335,4,[4,0,1]),(1085102592571150095,7,[4,0,1,3]),(12297829382473034410,6,[1,2,4,3]),(67555025218437360,4,[4,0,1]),(6148914691236517205,5,[2,3,4,1]),(3674993371882992384,4,[2,4,0]),(14699973487531969536,4,[0,2,4]),(14757395258967641292,5,[0,2,3,4]),(217020518514230019,4,[4,3,0])]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_22
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(1,0,1),(0,0,3),(0,1,3)]),(3,[(1,0,1),(0,0,3),(0,1,3),(2,2,0),(1,7,6)]),(4,[(0,0,2),(0,1,2)]),(5,[(2,2,0)]),(5,[]),(5,[(2,1,0)]),(3,[(1,0,1),(0,0,3),(0,2,3),(0,1,6)]),(4,[(0,0,2)]),(5,[(1,0,1),(0,2,3)]),(2,[(2,1,0)]),(0,[(2,1,0)]),(2,[(2,2,0)]),(6,[]),(7,[]),(8,[]),(0,[(2,2,0)]),(9,[(1,0,1),(1,2,3),(0,4,5)]),(10,[]),(6,[(0,0,2)]),(9,[(1,0,1),(0,4,3),(1,2,3)]),(4,[(2,0,0)]),(4,[(2,2,0)]),(6,[(2,1,0),(0,0,2)]),(9,[(2,3,0)]),(3,[(2,0,0),(2,1,0)]),(3,[(2,0,0),(2,3,0)]),(3,[(2,1,0),(2,3,0)]),(11,[]),(4,[]),(11,[(0,1,0)]),(9,[(0,0,3),(2,3,0),(0,5,2)]),(4,[(2,1,0)]),(9,[(2,3,0),(0,4,2)]),(2,[(0,0,2)]),(9,[(0,1,3),(2,3,0),(0,5,2)]),(2,[(1,1,2),(0,0,3)]),(9,[(2,0,0),(2,3,0),(0,5,2)]),(9,[(2,1,0),(2,3,0),(0,5,2)]),(3,[(2,0,0),(2,1,0),(2,3,0)]),(3,[(2,0,0),(2,2,0)]),(3,[(2,1,0),(2,2,0)]),(9,[(2,3,0),(0,4,0),(1,5,1)]),(2,[(2,0,0)]),(12,[]),(3,[(0,0,1),(2,3,0)]),(3,[(0,0,1),(0,2,3),(1,4,5)]),(9,[]),(13,[(0,0,2),(0,2,1)]),(14,[]),(9,[(2,0,0),(2,3,0)]),(15,[]),(5,[(0,0,2)]),(16,[]),(3,[(1,0,1),(2,2,0)]),(17,[]),(15,[(1,1,2),(0,4,0)]),(3,[(1,0,1),(0,0,3),(0,1,3),(2,5,0)]),(3,[(1,0,1),(0,0,3),(0,1,3),(2,2,0)]),(9,[(1,0,1),(0,0,3),(0,1,3)]),(15,[(1,1,2),(0,1,0)]),(3,[(1,0,1),(0,0,3),(0,2,3)]),(18,[]),(4,[(0,1,2)]),(19,[]),(3,[(1,0,1),(0,1,3),(2,2,0),(1,6,5)]),(13,[]),(3,[(1,0,1),(2,3,0),(1,5,1)]),(3,[(1,0,1),(0,4,2),(1,5,3)]),(3,[(1,0,1),(1,2,3),(0,4,5)]),(20,[]),(3,[(1,0,1),(0,4,2),(2,3,0)]),(3,[(1,0,1),(2,3,0)]),(9,[(1,0,1),(0,4,2),(2,3,0)]),(5,[(1,0,1)]),(15,[(2,2,0),(2,3,0)]),(9,[(1,0,1),(0,4,3)]),(21,[]),(3,[]),(9,[(1,0,1),(1,2,3)]),(3,[(1,0,1),(0,4,2),(1,2,3)]),(9,[(2,1,0)]),(9,[(1,0,1),(2,2,0)]),(9,[(1,0,1),(2,3,0)]),(15,[(0,1,3),(1,4,2)]),(15,[(0,1,3)]),(3,[(1,0,1),(0,4,2),(2,1,0),(2,5,0)]),(3,[(1,0,1),(0,4,2),(2,1,0),(2,3,0)]),(3,[(1,0,1),(0,4,2),(2,5,0),(2,3,0)]),(3,[(1,0,1),(0,4,3),(1,5,2)]),(9,[(1,0,1),(0,0,3)]),(9,[(1,0,1),(0,4,3),(2,5,0)]),(3,[(1,2,3),(1,0,1),(0,5,3)]),(3,[(1,0,1),(0,4,3),(0,2,3)]),(22,[]),(3,[(1,0,1),(0,4,3),(2,1,0),(2,5,0)]),(3,[(1,0,1),(0,4,3),(2,1,0),(2,2,0)]),(3,[(1,0,1),(0,4,3),(2,5,0),(2,2,0)]),(3,[(2,2,0),(2,3,0)]),(3,[(1,0,1),(0,4,3),(0,5,2)]),(9,[(1,0,1),(0,4,3),(1,5,2)]),(9,[(1,0,1),(0,4,3),(2,2,0)]),(3,[(1,0,1),(0,4,3),(2,2,0)]),(3,[(1,0,1),(0,4,3),(2,5,0)]),(3,[(1,0,1),(1,2,3),(0,0,5)]),(9,[(2,1,0),(2,3,0)]),(9,[(1,0,1),(2,3,0),(0,5,4)]),(3,[(0,0,2),(2,1,0)]),(3,[(0,0,2),(2,3,0)]),(15,[(0,1,0),(0,4,3)]),(3,[(0,0,2),(0,4,3),(2,1,0)]),(3,[(0,0,2),(0,4,3),(2,3,0)]),(3,[(0,0,2),(2,3,0),(1,5,4)]),(9,[(0,0,3),(2,1,0)]),(15,[(0,1,3),(0,1,0)]),(15,[(0,1,3),(2,2,0)]),(9,[(1,2,3),(2,0,0)]),(3,[(0,0,2),(1,2,3),(2,0,0)]),(3,[(0,0,2),(1,2,3),(2,1,0)]),(9,[(2,0,0),(2,1,0)]),(9,[(2,0,0),(2,2,0)]),(15,[(0,1,3),(2,1,0)]),(3,[(2,3,0),(1,4,0),(0,5,2)]),(3,[(0,0,3),(0,1,3)]),(3,[(0,0,3),(2,1,0)]),(3,[(0,0,3),(1,0,3),(2,4,0),(0,6,5)]),(3,[(0,0,3),(0,1,3),(2,2,0),(1,6,5)]),(3,[(0,0,3),(0,2,3)]),(3,[(0,2,3),(0,0,3),(1,5,2)]),(9,[(0,0,3),(1,2,3)]),(3,[(0,0,3),(0,2,3),(1,0,5)]),(3,[(0,0,3),(0,2,3),(0,1,5)]),(3,[(0,0,3),(0,2,3),(2,4,0)]),(9,[(2,0,0)]),(3,[(0,0,3),(0,2,3),(2,0,0)]),(3,[(0,0,3),(0,2,3),(2,1,0)]),(3,[(0,0,3),(0,2,3),(2,5,0)]),(15,[(0,1,0),(2,4,0)]),(15,[(0,1,0),(2,1,0)]),(15,[(0,1,0),(2,2,0)]),(15,[(2,1,0),(2,2,0)]),(3,[(2,3,0),(2,0,0),(1,4,5)]),(3,[(2,0,0),(2,1,0),(2,2,0)]),(3,[(2,0,0),(2,2,0),(2,3,0)]),(13,[(2,1,0)]),(3,[(2,1,0),(2,2,0),(2,3,0)]),(3,[(2,1,0),(2,3,0),(1,5,0)]),(3,[(2,2,0),(2,3,0),(1,5,0)]),(3,[(0,0,3),(2,2,0)]),(2,[(1,1,2)]),(13,[(0,0,2),(2,1,0)]),(9,[(0,1,3),(1,2,3)]),(13,[(0,0,2),(1,4,1),(0,2,1)]),(3,[(0,1,3),(2,0,0)]),(3,[(0,1,3),(0,2,3),(1,1,5)]),(3,[(0,1,3),(2,0,0),(2,2,0),(1,6,4)]),(3,[(2,0,0),(2,3,0),(1,5,1)]),(3,[(0,1,3),(2,2,0),(1,5,4),(2,3,0)]),(13,[(2,2,0),(2,1,0)]),(3,[(2,2,0),(2,3,0),(1,5,1)]),(9,[(1,1,3),(2,0,0)]),(3,[(0,2,3),(2,0,0)]),(3,[(0,2,3),(2,1,0)]),(6,[(0,0,1)]),(13,[(0,0,2),(1,4,1)]),(3,[(1,2,3),(0,0,4),(2,1,0)]),(3,[(1,2,3),(0,1,4),(2,0,0)]),(9,[(1,2,3),(1,1,3)]),(9,[(1,2,3),(2,0,0),(2,1,0)]),(3,[(1,2,3),(2,0,0),(2,1,0)]),(9,[(1,2,3),(2,0,0),(2,3,0)]),(3,[(1,2,3),(2,1,0),(0,5,2)]),(9,[(1,2,3),(2,1,0),(2,3,0)]),(9,[(1,2,3),(2,1,0)]),(9,[(0,0,1),(1,4,3)]),(3,[(0,2,3),(1,0,4),(2,1,0)]),(3,[(0,2,3),(0,1,4),(2,0,0)]),(3,[(0,2,3),(0,1,4),(2,3,0)]),(3,[(0,2,3),(1,1,4),(2,0,0)]),(3,[(0,2,3),(1,1,4),(2,3,0)]),(3,[(0,2,3),(2,0,0),(1,5,3)]),(3,[(0,2,3),(2,0,0),(2,1,0)]),(3,[(0,2,3),(2,0,0),(2,4,0)]),(3,[(0,2,3),(2,0,0),(2,3,0)]),(3,[(0,2,3),(2,1,0),(2,4,0)]),(3,[(0,2,3),(2,1,0),(2,3,0)]),(9,[(2,3,0),(0,4,0)]),(9,[(2,3,0),(1,4,1)]),(9,[(2,0,0),(2,1,0),(2,2,0)]),(9,[(2,0,0),(2,1,0),(2,3,0)]),(9,[(2,0,0),(2,2,0),(2,3,0)]),(9,[(2,1,0),(2,2,0),(2,3,0)]),(9,[(2,1,0),(2,2,0)]),(3,[(0,0,3),(2,4,0),(2,3,0)]),(3,[(2,0,0),(1,4,3),(0,1,5),(2,2,0)]),(3,[(2,0,0),(1,4,3),(2,1,0),(0,6,5)]),(3,[(2,0,0),(2,1,0),(2,2,0),(2,3,0)]),(15,[(2,1,0),(2,3,0)]),(6,[(2,1,0)]),(3,[(2,1,0),(2,3,0),(1,5,0),(0,6,2)]),(3,[(0,0,3),(2,2,0),(2,3,0)]),(9,[(2,3,0),(0,4,0),(0,4,2)]),(9,[(2,3,0),(1,4,0),(0,5,2)]),(9,[(2,3,0),(0,4,1),(1,5,0)]),(9,[(2,3,0),(1,4,1),(0,5,2)]),(3,[(2,3,0),(1,4,0),(0,5,2),(2,6,0)]),(3,[(2,3,0),(0,4,0),(1,5,1),(2,6,0)]),(13,[(0,2,1)]),(13,[(2,2,0)]),(3,[(0,0,1),(1,0,1),(2,2,0)]),(3,[(0,0,1),(1,0,1),(2,3,0)]),(9,[(0,0,1),(1,2,3)]),(3,[(0,0,1),(1,2,3)]),(3,[(0,0,1),(0,2,3)]),(3,[(0,0,1),(2,2,0)]),(9,[(0,0,1),(2,3,0)]),(3,[(0,0,1),(2,0,0),(2,2,0)]),(3,[(0,0,1),(2,0,0),(2,3,0)]),(3,[(0,0,1),(2,2,0),(2,3,0)]),(3,[(0,0,1),(2,3,0),(1,5,4)]),(13,[(2,1,0),(0,4,0)]),(15,[(1,1,2)]),(3,[(1,0,1),(0,0,3),(0,1,2)]),(3,[(1,0,1),(0,0,3),(2,5,0)]),(3,[(1,0,1),(0,0,3),(2,1,0)]),(3,[(1,0,1),(0,0,3),(2,2,0)]),(3,[(1,0,1),(0,0,3),(2,3,0)]),(3,[(1,0,1),(0,1,2),(2,3,0)]),(9,[(1,0,1),(0,1,3)]),(3,[(1,0,1),(0,1,3),(2,2,0)]),(3,[(1,0,1),(0,1,3),(2,3,0)]),(3,[(2,3,0),(0,0,3),(1,5,1)]),(3,[(1,0,1),(0,4,2)]),(13,[(0,3,0),(1,4,1)]),(15,[(2,1,0)]),(15,[(2,2,0)]),(9,[(1,0,1)]),(3,[(1,0,1),(0,4,2),(2,1,0)]),(3,[(1,0,1),(0,4,2),(2,5,0)]),(3,[(1,0,1),(0,0,3)]),(3,[(1,0,1),(0,4,3),(2,1,0)]),(3,[(1,0,1),(0,4,3),(2,3,0)]),(3,[(1,0,1),(1,2,3)]),(3,[(1,0,1),(0,2,3)]),(3,[(1,0,1),(2,1,0),(2,2,0)]),(3,[(1,0,1),(2,1,0),(2,3,0)]),(3,[(1,0,1),(2,2,0),(2,3,0)]),(3,[(0,0,2),(1,4,1)]),(3,[(0,0,2),(1,4,1),(0,1,3)]),(3,[(0,0,2),(1,4,1),(0,5,3)]),(3,[(0,0,2),(1,4,1),(2,0,0)]),(3,[(0,0,2),(1,4,1),(2,3,0)]),(3,[(0,0,2)]),(3,[(0,0,2),(0,4,3)]),(9,[(2,3,0),(1,4,0)]),(9,[(0,0,3),(2,3,0)]),(9,[(1,0,3),(2,1,0)]),(9,[(0,0,3)]),(3,[(0,0,3)]),(3,[(0,0,2),(0,1,2),(2,3,0)]),(3,[(0,0,2),(0,1,3),(1,4,5)]),(3,[(0,0,2),(1,2,3)]),(3,[(2,0,0)]),(3,[(2,3,0)]),(3,[(0,0,2),(2,4,0),(0,5,3)]),(3,[(0,0,2),(2,4,0),(2,1,0)]),(3,[(0,0,2),(2,4,0),(2,3,0)]),(3,[(0,0,2),(2,0,0),(2,1,0)]),(3,[(0,0,2),(2,0,0),(2,3,0)]),(3,[(0,0,2),(2,1,0),(2,3,0)]),(3,[(0,0,3),(0,4,1),(2,3,0)]),(3,[(0,0,3),(1,4,1),(0,1,2)]),(3,[(0,0,3),(1,4,1),(0,1,3)]),(3,[(0,0,3),(1,4,1),(2,0,0)]),(3,[(0,0,3),(1,4,1),(2,2,0)]),(3,[(1,0,3),(2,2,0)]),(3,[(0,0,3),(1,0,3),(2,4,0)]),(3,[(0,0,3),(1,0,3),(2,1,0)]),(9,[(0,0,3),(1,0,3)]),(3,[(0,0,3),(1,0,3),(2,2,0)]),(3,[(0,0,3),(0,1,2),(1,4,5)]),(3,[(0,1,2),(2,3,0)]),(3,[(0,0,3),(0,1,3),(2,4,0)]),(3,[(0,1,3),(2,2,0)]),(3,[(0,0,3),(0,1,3),(2,2,0)]),(9,[(0,0,3),(0,1,3)]),(3,[(1,1,3),(2,0,0)]),(3,[(1,1,3),(2,2,0)]),(15,[(0,1,0)]),(3,[(0,0,3),(1,4,2)]),(9,[(0,0,3),(2,2,0)]),(3,[(0,0,3),(2,4,0),(2,1,0)]),(3,[(0,0,3),(2,4,0),(2,2,0)]),(3,[(0,0,3),(2,0,0),(2,1,0)]),(3,[(0,0,3),(2,0,0),(2,2,0)]),(3,[(0,0,3),(2,0,0),(2,3,0)]),(3,[(0,0,3),(2,1,0),(0,5,0)]),(3,[(0,0,3),(2,1,0),(2,2,0)]),(3,[(0,0,3),(2,1,0),(2,3,0)]),(3,[(2,3,0),(1,4,0)]),(3,[(1,0,3),(2,1,0)]),(3,[(1,0,3),(0,2,4),(2,1,0)]),(9,[(1,0,3),(2,3,0)]),(3,[(1,0,3),(2,1,0),(2,2,0)]),(3,[(0,1,2),(2,0,0),(2,3,0)]),(3,[(0,1,2),(2,3,0),(1,5,4)]),(9,[(0,1,3),(1,1,3)]),(9,[(0,1,3),(1,1,2)]),(9,[(0,1,3)]),(3,[(0,1,3),(0,2,3)]),(9,[(0,1,3),(2,0,0)]),(9,[(0,1,3),(2,3,0)]),(3,[(0,1,3),(2,0,0),(2,2,0)]),(3,[(0,1,3),(2,0,0),(2,3,0)]),(3,[(0,1,3),(2,2,0),(1,5,4)]),(3,[(0,1,3),(2,2,0),(2,3,0)]),(3,[(2,3,0),(1,4,1)]),(3,[(1,1,3),(0,0,4),(2,1,0)]),(3,[(1,1,3),(0,0,4),(2,2,0)]),(9,[(1,1,3)]),(3,[(1,1,3),(0,2,4),(2,0,0)]),(3,[(1,1,3),(0,2,4),(2,1,0)]),(9,[(1,1,3),(2,3,0)]),(3,[(1,1,3),(2,0,0),(2,1,0)]),(3,[(1,1,3),(2,0,0),(2,2,0)]),(3,[(1,1,3),(2,1,0),(2,2,0)]),(3,[(0,2,3)]),(3,[(1,2,3),(0,0,4)]),(3,[(1,2,3),(2,0,0)]),(3,[(1,2,3),(2,1,0)]),(9,[(1,2,3),(2,3,0)]),(3,[(0,2,3),(1,0,4)]),(9,[(1,0,3)]),(3,[(0,2,3),(1,1,4)]),(3,[(0,2,3),(2,4,0)]),(3,[(0,2,3),(2,3,0)]),(9,[(2,2,0),(2,3,0)]),(3,[(2,0,0),(1,4,1),(2,2,0)]),(3,[(2,0,0),(1,4,1),(2,3,0)]),(3,[(2,0,0),(1,4,3),(0,1,5)]),(3,[(2,0,0),(1,4,3),(0,2,5)]),(3,[(2,0,0),(1,4,3),(2,1,0)]),(3,[(2,0,0),(1,4,3),(2,2,0)]),(3,[(2,0,0),(2,1,0),(0,5,2)]),(3,[(2,0,0),(2,1,0),(0,5,3)]),(3,[(2,1,0),(0,4,0),(2,2,0)]),(3,[(2,1,0),(0,4,0),(2,3,0)]),(3,[(2,1,0),(0,4,2),(2,3,0)]),(3,[(2,1,0),(0,4,3),(2,2,0)]),(3,[(2,1,0),(0,4,3),(2,3,0)]),(3,[(2,1,0),(2,3,0),(1,5,1)]),(9,[(2,3,0),(0,4,1)]),(3,[(2,3,0),(1,4,1),(0,0,5)]),(3,[(2,3,0),(1,4,1),(0,5,2)]),(9,[(2,3,0),(0,4,2),(1,5,0)]),(9,[(2,3,0),(0,4,2),(1,5,1)]),(3,[(1,1,3),(0,4,0)]),(9,[(0,0,1)]),(3,[(0,0,1),(2,0,0)]),(3,[(0,0,3),(1,4,1)]),(3,[(1,0,1),(0,4,3)]),(3,[(0,0,2),(1,4,3)]),(3,[(0,0,2),(0,1,2)]),(3,[(0,0,2),(0,1,3)]),(3,[(0,0,2),(1,1,3)]),(3,[(0,0,2),(2,4,0)]),(3,[(0,0,2),(2,0,0)]),(3,[(0,0,3),(0,1,2)]),(3,[(0,0,3),(2,4,0)]),(3,[(2,0,0),(1,4,3)]),(3,[(0,0,3),(2,0,0)]),(3,[(2,2,0)]),(3,[(0,0,3),(2,3,0)]),(3,[(1,0,3),(0,2,4)]),(3,[(0,1,2),(2,0,0)]),(3,[(0,1,3),(2,3,0)]),(3,[(1,1,3),(0,2,4)]),(9,[(1,2,3)]),(3,[(1,2,3)]),(9,[(2,2,0)]),(3,[(2,0,0),(1,4,1)]),(3,[(1,0,1)]),(3,[(1,0,3)]),(3,[(1,1,3)]),(3,[(2,1,0)])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[[]],[0,4,8,12,13,14,15,17,19,20,21,23,24,27,28,31],[1,2,3,5,6,7,9,10,11,18,22,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [1,16,256,4096,8192,16384,32768,131072,524288,1048576,2097152,8388608,16777216,134217728,268435456,2147483648]
def s16_QM : List Nat := [2,4,8,32,64,128,512,1024,2048,262144,4194304,33554432,67108864,536870912,1073741824]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 387 32767 16 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[2,7,55,0,46,1,15,8,68,51,45,31,72,20,64,49],[30,12,146,26,54,79,53,17,36,14,96,6,80,66,16,135],[52,83,18,107,28,78,23,29,121,24,34,27,35,13,210,236],[209,259,50,151,222,238,57,260,321,100,42,58,166,163,85,264],[43,160,10,41,92,126,164,189,265,334,73,129,145,152,256,257],[237,74,109,110,147,105,162,223,328,115,387,39,254,400,290,3],[47,125,142,310,62,87,362,406,417,449,144,391,396,403,416,118],[139,335,393,401,415,418,430,453,143,234,361,388,390,392,394,40],[458,475,150,283,389,397,398,399,410,441,442,451,459,464,472,494],[93,395,407,408,411,413,414,56,419,420,433,450,452,461,473,493],[495,511,554,111,158,918,258,318,373,402,404,405,409,429,437,440],[454,456,457,471,477,488,497,499,510,519,558,662,664,775,776,140],[793,794,176,898,919,241,249,280,288,324,359,21,421,424,428,431],[434,436,438,446,460,462,463,465,467,468,469,474,481,482,483,484],[485,486,489,490,492,506,508,521,523,533,534,538,544,548,549,550],[553,555,556,561,566,567,569,643,644,648,651,660,663,122,712,773],[774,141,790,155,815,827,852,175,888,895,896,897,906,908,912,913],[191,914,917,939,942,945,217,33,412,427,432,439,443,444,448,455],[470,476,487,496,498,501,502,504,505,507,86,512,513,514,520,524],[525,531,532,535,542,543,564,568,570,573,574,577,104,584,591,599],[613,637,639,645,649,652,654,656,661,671,672,117,676,685,687,697],[700,701,704,705,706,707,709,710,711,718,761,767,777,778,779,780],[781,782,783,787,789,791,798,803,804,816,825,834,849,851,853,858],[860,864,868,871,873,878,884,886,889,891,892,904,907,188,910,920],[922,923,928,937,941,943,948,955,962,971,216,242,277,302,313,22],[422,426,447,466,479,480,491,500,509,515,516,517,518,527,536,537],[540,541,545,94,557,559,560,562,563,565,572,576,581,589,590,597],[598,600,603,618,628,629,634,638,646,650,653,657,659,112,666,669],[674,684,686,688,689,695,699,702,713,716,768,769,770,771,772,786],[802,806,808,809,810,811,812,817,819,820,824,833,842,848,854,856],[857,859,862,863,865,867,872,885,887,911,924,927,929,934,938,944],[946,949,950,952,956,957,959,961,963,965,968,972,974,975,977,979],[981,982,230,255,1038,285,1246,370]]
def s16_d_3 : List (List Nat) := decSt W_tab 334 [0x831f3b]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelNA s16_T 3 s16_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelNA_nil s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_3 : 1 = s16_d_3.length := by decide +kernel
def s16_d_4 : List (List Nat) := decSt W_tab 334 [0x4517a9ec,0x538c4464,0x6bc6470,0x8f5423b,0x15cba1550,0x1730674e3f,0x11c60f2e,0xb1e24af,0xb8b3fad8,0x45380178,0x23e7efb5,0x23e7f105,0x238a5294,0x7c5fd6e6,0x11f285fc,0xb1c67ff,0x1d13cc3f,0x44da6a45,0x44dc20a5,0x11c60f62,0x12476cd7,0x249ec3d,0x3f9ee8b,0x72cbc7c,0x9654608,0x239182cc,0xcddc7cc,0xb2858ad,0xb9dc53c,0xb9dc563,0x23c7541,0x480e955]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelNA s16_T 4 s16_d_4 := levelStepA_fast (nl := 1) (nx := s16_x_3) (decHints s16_P 2 [0x2e23d]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 32 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := decSt W_tab 334 [0x8ba3ff7cd,0x8c9ca1a1e,0x2e678389f8,0xeb8cc73a4,0x176a177dc6,0xe8382d62e,0x2f317c2570,0x2e67f8fc68,0x2e62e634cd,0xf5213aac5,0xf5207c1c4,0xe8e986b44,0x1163b274a26,0x175618d5e9,0x2e8436465f,0xe7f521ca5f,0x173059756e,0x3429fe4206,0xf3999d6d7,0x17804b0e82,0xec1c804ec,0xea3f3e854,0x6b993a1412,0x31443a8d6a,0x8f6425c90,0x25efdb3ed4,0x8c9ca83cc,0x1746abc019,0x8ca02341e,0x2e62f75068,0x25bcc6f6d0,0xe85c7a880,0x8c9d959be,0x8f63689b8,0x8c3222a3b,0x8c9d959c4,0x8ba4d9619,0x8c9d959f8,0x8ba4da473,0x8c9d96852,0xbaf9d1626,0x8f54230,0x25c3aa5c84,0x1746ca5814,0x2031e0fd14,0xe85d17ef3,0xbbcd19e7f,0x20052b60c6,0x8ba4bd697,0x25efdb3edc,0x25bcc73d44,0x1ccd175b9c0,0x25bcc6df5f,0x25bcc6eb11,0x25bcb5e59c,0x25c35f829c,0x17468d1c4f,0xe8ea97aa9,0x1c6efb22d60,0xb62e93fe09f,0x8ba2ef27e,0x8c9bac450,0x8c9ca068c,0x8b394e7e6,0x1fe1b219c6,0x8c9e5441a,0x2e792cb190,0xbaffc5036,0xf08539b170,0x25d3362084,0x96e2f6960,0x347a3abf7c,0x9153cf604,0x62863950a2,0x31443a88ab,0x8b387207f,0x62863933f4,0xe848c609d,0xc2b0dbd,0xb1c67c9,0x1d28b2e9bfa,0x628641a1e2,0x62887d9322,0xf2e9a6124,0x2e84518144,0xe7f53d0544,0x1753e04c34,0x344d8518cc,0xf39b511bc,0xea295429d,0x1753e04c4f,0xf0a6880f74,0xf6720f6b94,0x344d851937,0x31a5f07ae4,0x31a5f07aff,0x344d8518c6,0xb994aead8,0x344d851909,0x31443aa529,0xb994aeaf3,0xbbd30e6be,0x31443a92cb,0xbbd30e6ef,0x31443ac899,0x2e67948e3c,0xe8ed5b0b9,0xe8ed5b209,0x17804b0e7e,0x2e677282f1,0x2e67728441,0x2e6757482a,0x2e81fdbc9e,0xea295422e,0xea2954882,0x1753e052a4,0xea296fee2,0x1753e20904,0x173059a302,0x31443a9a6e,0x1895e64d56,0x31443a885f,0xf089ba16c4,0xef97d2154,0x4e9f95476e,0x322d694ba6,0xf089cb1c6c,0xf089a91121,0xf089a91271,0xf0898dd65a,0xf0a4344ace,0xea29542f3,0xecf4ae8b1,0xecf4aea01,0x6b993a140e,0xea29548ed,0x31a5f08154,0xea296ff4d,0x31a5f237b4,0x31443b2608,0x8265a1cb52,0x31443a8930,0x1d5c9c611de,0x2695192aeee,0xb99536d96,0xea295487c,0x3144430b06,0xb9b8f5ed6,0xea296fedc,0x31467efc46,0x2ea89e5aa,0x31443a92b7,0xbbcd1d3cc,0x31449ef11e,0xbbe3c25f2,0x339768fbce,0x8d9467035,0x8ba8e3a6c,0xf2ebc6c74,0x2e84738c94,0x265cb98568,0x2e79388470,0x2e63032345,0x2e63032495,0x2e62e634a4,0x8d9466fc6,0x25bcd2c9ad,0x25bcd2cafd,0x25bcb5db0c,0x25d2eb3c34,0x175618d5e7,0x8d9467614,0x8d9482c74,0x8b3872006,0x3429fe3e16,0xe7f55f1094,0xe7df29af64,0x1756561c19,0x1756561d69,0x175618d6a7,0x17804b0e94,0x3479efdb2c,0x96314b8cd,0x96314ba1d,0x962f7ca2c,0x8d946708e,0x8c31114f2,0x8d946761a,0x8c312cb52,0x8d9482c7a,0x8b3872107,0x8b387200c,0x8d9467657,0x8b38fa31d,0xb995350e8,0x8d9482cb7,0x8b5cb945d,0xb9b8f4228,0x3429fe981a,0x8ba2f277a,0xb0d5f142c,0x2ea64d4aa,0x25bcc6df98,0x25bd44d5f4,0xe838f59c2,0xf3b68d5bc,0xe9a42160c,0xe840cb4e1,0xe840cb631,0xe837dbaea,0x96e127aae,0x2e67684dc1,0xfd98c7b98,0x12fe0adb2c7f,0xe8e986b0e,0xe9543e3e2,0x17468eee04,0x181bc0b6ce,0xb99533c33,0xb9b8f2d73,0x8b3886240,0x1360b05b9d2,0x1386dbff176,0xb994c12ec,0x32584bafe82,0x2ed89ab7af,0x17aa7d472a,0xec1d90a94,0x2e6783a010,0xe8eb70eaa,0xeb8e946f4,0x176a345116,0x2e9890bb98,0x10e8cfd208,0x2e6e5e82f0,0x2e67b4e5c8,0x23e7efb0,0xe8ef60845,0xe8ef60995,0xe8e986b24]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelNA s16_T 5 s16_d_5_0 := levelStepA_fast (nl := 32) (nx := s16_x_4) (decHints s16_P 100 [0x80e73d0b23d88323d35d35d323d323d3,0x57400c3a145d0b400c0b400c45d0b73d,0x9965d9b2e308834d55da4da1d834d86b,0x396d310c310c96d8fb3864e31a65dbb3,0x334d8fb338fb38fb38fb38fb38fb38fb,0xd6d5dea888d5d76f44d3ad1ba4d5955d,0x8e5]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := decSt W_tab 334 [0xef9323d04,0x17aa7d4726,0x2e678423d6,0x2e69323148,0x2e67838899,0x2e678389e9,0x2e6757486a,0x2e98331dce,0xeb8caa35e,0xeb8caa9b2,0x176a15b3d4,0xeb8cc6012,0x176a176a34,0xe7f0eec60,0x173059f682,0x4e3ddf670e,0x176a403b72,0x190dd35a26,0x4e3ddf54ff,0x8ba5b694c,0xe8f072564,0x2e67c5eb70,0xe8f070ded,0xf0f679e34,0x17c0b2a856,0xf4d96ae59,0x2e5e93c4f9,0xee308e427,0x2e67574871,0x2e67576601,0x2e675919c7,0xe8e9ab97f,0x173059ffa4,0xe8ec14b5f,0xe7f358762,0x1730809184,0xe816e13b6,0x1732b91dd8,0xec1ae8ebb,0x59d4ee18c8,0x2e682f74e8,0xf9918f8c4,0x184a6402e6,0xf4d96ae66,0x1106015eeb8,0xe8e9ac3ef,0x17305975c5,0xee308f51d,0x855aef79fe,0x855b0728e0,0x2e6933e50c,0x2e683d1308,0x2e6757486c,0x2e67574912,0x2e67592abd,0x2e5e7703da,0xe7f0e896a,0x2e676f233f,0x2e5e8cfc5c,0xe7f2481ec,0x2e67574851,0x2e67590537,0x2e60c588b0,0xe815d0e40,0xe90081684,0x185c2850a6,0xe8e9ab2f9,0xe7f0eeefc,0x173059f91e,0xe818434aa,0x1732cf3ecc,0x2ea758ab6,0x2ea7578a7,0xe9e2e6e46,0x174f797868,0x3071fc452,0x1730c80fac,0x3071fb243,0x173059d5e4,0xe81533fd6,0x17329e49f8,0xfad1794eb,0x5ece6d9ea,0xe8e9a730b,0x1733009c00,0x5ece6c7db,0x17306fc544,0xe8382d63f,0x8b387094c,0xbde9f9c52,0xec258b500,0x25effefde8,0xe85eb678c,0x2e68033300,0xe8f44557d,0x1810a60636,0x17c0d14c22,0xec21b6d70,0x59d50af7e9,0x5a5c6524f9,0xec1ae9bc7,0xe7f0e78e4,0x59d4ee25d4,0x8b3870998,0xe838371bd,0xe85b6e02c,0x9a126e4ae,0x25bd2116e8,0x93f6f390e,0x25efca50a8,0x8ba8e5093,0xc3da0c79d,0x76e96aa4fc,0x25efcbf8b5,0x25ad2bd5d2,0x59d4ee1253,0xebfa74fec,0xe99e62ab9,0xe99e62c09,0xec1acca0f,0x76e96aa4f4,0x25efca971c,0x570a022a44,0x1d13c469,0x25efca3a81,0x1d13c5b9,0x25efca3a8f,0x44da63bf,0xe83b0d15f,0x8f6257464,0xec1acca19,0xec1ae86ff,0x8f6272ac4,0x2611263563,0x2611264115,0x855aef5587,0xe837dbaf5,0x76e9437e6b,0x76e9438a1d,0x76e9379fcc,0x76de1cef37,0x25bcb5e5ea,0x25bdc99bb4,0x25bcb7a787,0x25ad2be38a,0x1730597d3d,0x25bcc53363,0x25ad396f66,0x1730670919,0x25bcc53626,0x25af71fbba,0x17329f956d,0x2ea45e157,0x1730671e29,0x2ea45e565,0x8bab05027,0x8b395076f,0xb9958a46a,0xe8382ee4f,0x8b5dfe880,0x2ea58904a,0x919ae13d6,0x8c78c6188,0x2fc050952,0x8b394d83e,0x8c78ffbf2,0x5e1cc1eea,0x2ea45fa18,0x8b394dc28,0x2ea473c52,0xe8e9a27e1,0x9d202b00e,0x9d202b0da,0x8b387d242,0x2e6843e218,0x18650a7786,0x2e7986d1a8,0xe9a5167f5,0xf4d96ae57,0x9820f58ac,0x2e9ef13e50,0x2e791babed,0x2e5e93c4f7,0xebf8040d1,0xe8eb70e92,0xc3da0ce14,0xc3da0c7ab,0xd9528ff7d2,0xf0d3b0553,0xe8e987183,0x5776ad5fe0,0x2634aed0d5,0x2634aed225,0x25bcb5db63,0xb3b72a2c17,0x340201f1df0,0x34305e2cc00,0xb4e0ce2b65,0xb4e0ce2cb5,0xb3b72a2d21,0x19b84509173,0x8c3111549,0x8c312cba9,0xee308c51d,0xe8e986b42,0x1100ec0830,0xef29490cb,0x99a34ae9ac,0x76e9437ea4,0x25bcb7f1e5,0x173059c79b,0x2e792786a3,0x2e6e00ebbd,0x2e6e02a21d,0x2e67574847,0x2e6788a3e5,0x2e6788a535,0x2e67574852,0x2e67c0d024,0x2e791b95e9,0x2e67c0d029,0x2e791b9c6f,0x2e676bbbb7,0x2e67574e95,0x2e67574844,0x2e6759052a,0x2e675904f5,0x2e6757483f,0x2e6848fd64,0x2e67574e9f,0x2e676187d3,0x2e62f07448,0xe8387f9d8,0x2e5e76fd54,0xe7f0e82e4,0x2e60bb7168,0xe8152f6f8,0xed7ee1485,0xe8e9a82b3,0xe7f0ebeb6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelNA s16_T 5 s16_d_5_1 := levelStepA_fast (nl := 32) (nx := s16_x_4) (decHints s16_P 109 [0x6fb4db9853d2b3ade5db00cd5d76f10d,0x3ac5db4d5b310c76f76f8830d18d5b67,0xaea889398020c45d3938944d7b23d23d,0xd8938d20d54d3920d20d28dea54d6be,0x854d39f3d8ca54d1b10d828d5b10d9b1,0xbeaea0a01bb6db6d1ba6d80bb6d880b8,0x8b10df3df910d10d20d9bea310d20d5c,0xb1d80fd8ebeaea89899beacb10d]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := decSt W_tab 334 [0x173059c8d8,0xebf80312b,0xebf7446da,0xe8e987150,0x56feb4708c,0xebf75fd3a,0x56feb626ec,0xe7f0e7202,0x173059d732,0xf08c9eb5d,0xf08be010c,0xb69cedda16,0x10633dd62d,0xe99c021d7,0xf08c9ea37,0xf08c9f1e3,0xf08be0792,0xb69cede09c,0xe9ae8e719,0x96c8ac00e3,0x96bd8565fd,0xe8e987142,0xe8ea2aa76,0xe99bd5ad6,0xe8ea2aa41,0x25bcc01ab0,0xe7f16f493,0xe8f8a1fe1,0xe7f16f8a1,0x173059c4ee,0xe81532ee0,0x17329e3902,0xe9a9a9b31,0xe8152e5d3,0xe8e9a279d,0xe8152e9e1,0xe7f0e71ef,0xe99bf6740,0xe8f19c8b7,0xe7f0eb46d,0xb28b330,0x173098663c,0xa47b739a4,0xf8e0a3903,0xe8389ab1b,0xe7f170586,0x1730620fa8,0xe8c6da75e,0x173db8b180,0xe84654087,0x8c0e63a3a,0x8c0e6282b,0x8b3a75c59,0x2ea6d07e2,0x173059e58c,0x2ea6cf5d3,0x5dfbc79fa,0x17329e59a0,0x5dfbc67eb,0x9e19030f4,0x1732d0f290,0x189c8fea7e,0x173059d1fa,0xe8382d4f9,0xe83844f82,0xe8382dc7d,0xe83ff185c,0xe8637a1e8,0x8b387d412,0xb994b19ba,0x8c0e63283,0xc15b15c42,0x2f563f1af,0x3b8cac362,0xe7f4d5c14,0x8ba399a00,0x33c6c9b56,0x33d27dad4,0xb99d9aef8,0x4259d17ce,0x8b3906e62,0x919ae2230,0x8b39056e6,0xcaa7d676a,0xe85c0f626,0x96b274ee90,0x96ae03df0a,0x938cfd128,0xe8c6d8bf2,0x145c6b0efa,0x8dffa4c70,0x8c151691c,0x31472f43a,0x2f5ca10e6,0xb9abf81da,0x36d4878f2,0x8b3877f44,0xb994b2d6e,0xb0c420eed2,0x8b5cbf358,0xb9b8fa182,0x5df98b32f,0x69e91d8fa,0xe8185e868,0x62233b0ee,0x622eb8b80,0xb9c123b4c,0x70b642d66,0xb9c24f8a2,0xb9ac1359e,0xe85b67409,0xb9989e764,0x2eac72d3a,0x2ead6e776,0x1de195bba3c,0x2eafc5a4e,0xb994bcc78,0xb9a114148,0xc84b23e7c,0x1360b6a22be,0x2ec2788b6]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelNA s16_T 5 s16_d_5_2 := levelStepA_fast (nl := 32) (nx := s16_x_4) (decHints s16_P 41 [0x6d64d595c4dcbbb6a8cb30d33e6d1bf9,0x4d30dc20cc4df9590fdf9f959b6d7ba,0xd4d804d4bc6d4b06d0be6dfad4d804d]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5 : List (List Nat) := (s16_d_5_0 ++ (s16_d_5_1 ++ s16_d_5_2))
theorem s16_l_5 : LevelNA s16_T 5 s16_d_5 := (LevelNA_append s16_l_5_0 (LevelNA_append s16_l_5_1 s16_l_5_2))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 601 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := decSt W_tab 334 [0x12f17d4bd7f5,0x1ef487c2a04c2,0xb62ff7512c6,0x3c8ad8604d98,0x130c97485d10,0x12efa43df864,0xb6e96762ce6,0xf3ef936dbae,0x12ef94c169bd,0x12efa43df85e,0xb62ff67af5c,0xb7733e9bb02,0xe8ec4ac70,0xb6322f01026,0x3c8ad3dff93a,0x12e9c4cfe5c0,0x1e4114b73052,0x12ef94b234bf,0xb632e0ac0be,0xb62e9320171,0xb5a3a2d3126,0x3ca211876908,0x3c8aee84a920,0x3c8ad84f6493,0x3c850858a8c6,0x12ef8e089766,0x13fd20cf6028,0xf5213aac0,0x130c9737740b,0x130c87ad63d4,0x12fe0adafd87,0x313c3543c476,0x12ef8e2df3de,0xb6e80662860,0xb5a3a45009e,0x12ef9d928af5,0xb6e8041066c,0xb5a3a44ee8f,0x13fd0a932fed,0x12ef94b064a4,0x16af2b7183b76,0xf223050f4da,0x12ef94b0bb41,0x12ef8e2df3d8,0xb62e9a40994,0xb5a6b03d42e,0x12f273cc7ff2,0x12e9c4df27f6,0xf21ffdea882,0x3cdc635d352,0x12ef8e08d1e4,0x12ef8e08d2b7,0x12ef94b064b2,0xb62e9324e49,0xb5a3a9187d6,0xb62e93236b0,0xb5a3a92a588,0xb62e93373ba,0xb63659033b6,0xb5a3a44f8e7,0xb5a3c123ade,0xb62e9331b02,0xb630ef16849,0x12fe210e8e41,0x12fe210e98a7,0xbb9d6206d98,0xf50596ef768,0x12fe309a523f,0x175618d5df,0xb62e93207ce,0x3c8aea1395a7,0x1306bc25fbf6,0x1e5e0c0d4688,0xb62e93207e9,0xb7d465b224a,0x12efd7508775,0x134960ba98d8,0xb633923a0e2,0x12fe2e61c882,0x3130c1bbd742,0x13188071f732,0xf50a9609092,0x12f29753104d,0x12f273cc331e,0xf50596ef0e2,0xb6ea600207a,0xb630ef16845,0xb62e9320148,0xf533f329ef8,0x12efd0b7ee94,0x313c4b775532,0x12ef94b06441,0xb77318bc3aa,0xb62ff757c74,0xb62ff845279,0x12fe210e98b1,0x12ef94c19f0b,0xb62ffad2cc6,0x12ef9da3a690,0xb7d03cc1a90,0x12ef94c17fbb,0x12f28a1e842c,0xb62ff845266,0x8c3222a30,0xb62ff845275,0x8ba40035b,0xbaf9d07cc,0x12efa4870c44,0xb7d137eedb8,0x12efa47452e3,0x1307056e025c,0xb777ad3d096,0xb62ffa2ea74,0x12fe2129c924,0x3130b483d7e4,0x1306dff7b714,0xf3f1a9d0014,0x12f28a1b10ef,0x12f289ffe08a,0xf3f1a5fc43e,0xb6e96914b28,0xb62ff8292f3,0xb62ff65aeb4,0xf3f1c984dfc,0x12efd0b7ee9c,0x3c8ad8604c3c,0x130c97485bb4,0x25bcc6df54,0x12ef9da38f1f,0x12ef9da39ad1,0x12ef9d92955c,0x12efa43c325c,0xb6e967466de,0xb7d03cc6104,0x2591c59134c10,0xb7d03cc031f,0xb7d03cc0ed1,0xb7d03bb095c,0xb62ff65aeaf,0x12ef94b06eb1,0x12efa43c3290,0x12ef94b07d0b,0x12ef94c1689b,0x12efa43c40ea,0x12ef94c1824b,0x12ef94b07cd6,0x12f289ffeebe,0xb62ff65bcf8,0x12ef94c17409,0x12ef94c17412,0x12f28a0f30fa,0xb62ff74ff34,0x12ef94b1e36e,0x12f273da1254,0xb62e93fe08e,0xf3ef6e67d3e,0x12ef94c188d2,0x12efa43c3256,0xb62ff903cc2,0xb62ff65aecf,0xb7731995c92,0x8c9bab5f6,0xb62ff65aec0,0x12efa483a60e,0xb63001d7ade,0xb778ed256a2,0x3c8ad86063b0,0x130c97487328,0x12efa45acbb4,0xb6e96930036,0xe85c7a878,0xf3f1ed28e0e,0x12efa45acbae,0xb7759856d62,0x12ef94c168bb,0xb62ff65fa4a,0x6dad168d653e,0x6daa13eab8ec,0x139d37b8dced4,0x12efb412d044,0x8d99153e4,0x130c9e2bd8dc,0xb779341b10e,0xb88dd69da86,0xec8566752,0x131868040c46,0x318d828fe6,0xb7d230ab1b8,0x12efd750877c,0x131b4dc7ba5c,0xb8bc32d8896,0xb8bca0f50b0,0xb8bc32d88ac,0x8fccf0b1c,0x3473463dfc,0x29f8008930ae,0xb777afe544a,0xb77318bbeeb,0xe848c5f48,0xc2b0c68,0x1d28b304699,0x1d28b2cdf14,0x12efa8e56645,0x12efa8e56795,0xec8566db2,0x8fccf118c,0xec8582412,0x8fcd0c7ec,0x6286391f0e,0x12fe214bd46c,0x12fe30b58d24,0x3130c40f9be4,0xf5362f6c27c,0x17563410c4,0xb630cb8de94,0x3c8aea2ed08c,0x1306dfacd2bc,0x1e5e2f941d4e,0xb630cb8deaf,0x139d38d5c532c,0x13070c62796c,0x131b2851797c,0x344dcffd1c,0x1306dfacd327,0x29c720408c6e,0x12f2998b9a22,0x12f297531054,0xf5362b97c3e,0xbbf0a1dc2,0xf5362b97c54,0xbbcd193f4,0xf3ef6d910b2,0x12f29753106f,0x1306dfacd2b6,0xf3f1a8a47f2,0xf50596eebdb,0xbbcd1940f,0x29c6be8a99d2,0x139d37b98056c,0xb88f5d7c56e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelNA s16_T 6 s16_d_6_0 := levelStepA_fast (nl := 601) (nx := s16_x_5) (decHints s16_P 633 [0x4d845d45959c5d1e459823d656823d29,0xa08a4d39823d0834db945d89c5d3b393,0x798a4d6eb559030c03983d10d96d329e,0xd8aea83df5d19d5d344d88d5da0d44d,0x1e0e91a89292980b44d7bb9096d79e91,0x3353d4b4d3953d590a0ac953d19653d3,0xe9020e0a28d392bb4d54d854dc93418d,0x4b1948d248d19b6d02f3da6d59f3d21b,0xfd62ba6d8550deb031d4b53dc6daa06d,0xe6d73dd6d23d06d35d07e90f3d850fd0,0x7d0c30cd4db30c04d73d188c4d7e6d3,0xcb30c87a1cd30c86fc9c94ad3ec9e6d8,0x6ad3ad30c1fdb30c7814ad2e796f79a1,0x158dc9c30c3a3a1fd83a3ac30cd30c3a,0x7ad17adc958d1e4dc9e4d10c3d3a758d,0x4d9ad317d53ac3d073be4dc9827d3a78,0x8883fdf30c6be4da1d58d89ad8304d36,0x6d86fc3da1d16dc90a1d78d3b3fd4ad8,0xfdc3d83b16d13b83fd7868d900cc3d02,0x1fd72996f1b2fd79a1c696987a1c01b4,0xd31036d1a37d3a5b1214d3b15fd6fd29,0xbd6d0ec3d3c3d047daa27d0c3d047d07,0x40cf4d604d6f4d8c4dc3d8886fd38ad0,0x93a340c3a3a340c3a8bd4d3a5a086f1,0x7fd640c00540c07df988d1a88d340c3a,0x46d31d4938a8d4398d197fd740c3740c,0x9cad19494250d422d022d098d19358d4,0x50df6daae9298d3cad8b77222d57daa1,0x50d4ead8b77246ddadaa31d85d3eb31d,0x890e989193357d00b40c1aead50d4942,0xb6f19fadfb331e0f9193e30891956d3,0xd50de989bb3b990bdc40ce9fadf956d0,0x229291bd5b3a89250d499f92931a1a0b,0xb70699992bdd40c3adb60bd491bd2970,0xdda19da196e4d1a81bd089b40c1a2bd2,0x6d867d449366d33da4385d332298d88f,0xad95ded1c3c8d022d1b3bd82bb8d3cb4,0x4bd4d6f49385dc6f4385d191bfb85d37,0xbd494250d4aa6bdaa1950de0d0b2b9fd,0x2cadb9afdaa7bd7724bd9bdaa8bd50d7,0x7abd757dd8d73b6bd8ad198b727d19d9,0x319319abd57daaafd7725bd78bbd]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := decSt W_tab 334 [0xe8ed5b0b4,0x12ef94edaa19,0x12ef94edab69,0xb633923a0de,0x3c8ae3853364,0x2e677282ec,0xe8eb3a569,0xe8eb3a6b9,0xe8e986aa2,0xea29541fc,0x12fe2e61c87e,0x1753e04c1e,0x130c8e706b69,0x130c8e706cb9,0x3130c1bbd73e,0xb630cb8e504,0xb630cba9b64,0xb62e9323562,0xb644ebedfb6,0xb889421d2d2,0xf50596eebcc,0xeb915877c,0xea347fc00,0x12f2ee0b4634,0xf6d769a9ace,0x139d39adf36ec,0xf089a9111c,0xecf4ae8ac,0xea2e02651,0xea2e027a1,0xea2954267,0xee0c4523a,0x13188071f72e,0x31a5f07ace,0x2bb6c1aaa83b4,0x12f297905681,0x12f2979057d1,0xf50a960908e,0x1055f9edbc,0x2bb6951888dbe,0xe85b64a48,0x12f2975316c4,0xbbcd19a64,0xe85b800a8,0x12f29754cd24,0xbbcd350c4,0xf50596f2512,0x12f273cc6722,0xb994aeac2,0x12f29753105b,0x13181ebc0492,0xea29541f6,0xf50596eebc7,0xf5090f2a5a6,0xf50596eeccd,0x10f4a0cb653e,0x31443a8832,0x12f03d8a4acc,0x3c851ea92830,0x313c4b9443e0,0xb630ef16867,0xb77574b2aae,0x1e5e3209ed44,0xc3f359a3fa0,0xb6e96745c84,0xb77574b2ab4,0xb77574b2af1,0xb63005c7648,0xb62e93218df,0xb77318bdb69,0xf3ef6d8f404,0x12fe30d79874,0x12f03d963528,0x3c8517ff8b08,0x3c8ad86c3690,0x2e63032340,0x130c97544608,0x25bcd2c9a8,0x12ef9daf796d,0x12ef9daf7abd,0x12ef9d928acc,0x12efb3c7ebf4,0xb6ea6002076,0xb7d03d7ed6d,0xb7d03d7eebd,0xb7d03bafecc,0xb630ef16847,0x12ef94b06a72,0x12f2998ba082,0xb630ef16ebc,0x12ef94b220d2,0x12f2998d56e2,0xb630ef3251c,0x12efb3c7ec31,0x12ef8e089ca9,0x12f273cc4a74,0xb62e93218ae,0xf533f32a18e,0x12efb3c7ebee,0xb630ef16853,0xb8b79e580e2,0x8d9466f8e,0xb630ef16858,0xb632e08f05c,0x1756561c14,0xb630f2eae79,0xb630f2eafc9,0xb630ef16907,0xb633923a0f4,0xc3f2ef0a278,0x96314b8c8,0x8c32dfd0d,0x8c32dfe5d,0xb6ea600208c,0x8c3110e6c,0x8d9466f94,0xb630ef16ed2,0x8ba2eee12,0xbbf0a2422,0xb630ef32532,0x8ba30a472,0xbbf0bda82,0xb8b79e59dd9,0x8d9466fd1,0xb630ef16913,0xf533f32b674,0xb62e93218cb,0xb642b36444c,0x8b3872049,0xb62e932198b,0xb994ace14,0xe85b644ba,0x12ef9da38f58,0x12ef9e2185b4,0x3ca211986d4c,0x3c8ad8604c80,0x3c8ad860e776,0x12efa4cb22dc,0x3c8ad8de42dc,0xe840cb4dc,0x3c8aee95ad64,0x3c8ad8604c39,0x3c8ad8604d89,0x3c8ad84f4814,0x3c851e8c397e,0x12efa43c281e,0x130c9748b99c,0x14b3abf73618,0x130c97485bb1,0x130c97485d01,0x130c9737578c,0x130c9de0f48c,0x12fe210e8e3f,0x313c4b77552e,0x12efa43c2e72,0xb6e967462f4,0xe8ea97039,0x12efa43de4d2,0xb6e96761954,0x12ef8e08c62c,0xb6e8040faae,0x12efa43c288d,0xb77318bd0ae,0xb6e967488ca,0xb6e969eea92,0xb6e96745c9f,0xb6f72519e96,0xb77318bbe9f,0x14adca33a9b8,0x18b493fe2287bf,0x12ef94b0646e,0xf3ef6e161f2,0x12ef94c188cf,0x12efa43c2e6c,0xb62ff9038d8,0x8ba2eee2d,0xb7731944146,0xb62ff678064,0xb62ff678c22,0xf3ef91d5332,0x12efa43de4cc,0x8ba30a48d,0xb7733d03286,0x294ab2ae38c,0xf21ffcf569e,0x12ef8e08c626,0xb6320b7b566,0xb5a3a8235f2,0x1306bc25f806,0xf3ef712bf26,0xf3f2e5e5216,0xf3ef6d8df4f,0xb994ab95f,0x105dd1852f4e,0x299864994832,0x12ef94c188ec,0x12efa43c5442,0x12efa466b60a,0x12f080196a0e,0x12f35f337aee,0xb62ffc4f70e,0xb77318bc8f7,0xb62ff905eae,0xb7731c59e7a,0xb62ff65e41c,0xb7731f0275e,0xb62ff903283,0xb776911316a,0xb62ff6797e0,0xb62ff907240,0xb7769759a56,0xb62fffed716,0xb77318bc90b,0xb62ffc4f73f,0xb77318bfed9,0xc960c380ea2,0xb63d499492e,0xc84b1fe8e,0xb77326907fa,0xb7875ca4962,0xeb9adaf9072,0xb630046553e,0xb6322f07886,0x3c8ad3dff98a,0x1e4114b798b2,0x12fe449729c1,0xf6db05a5c38,0x12fe44b5cd7f,0x46e29b9d6e067,0x12f0773907e3,0xc8a75296218,0x12fe84fec38f,0x3c8b0d9c3127,0x12fe4498ee6b,0x13351860dcf6,0x1e8c68482788,0xb636355d98a,0x12fe449729b2,0x12efc87794ec,0xe8ec4c288]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelNA s16_T 6 s16_d_6_1 := levelStepA_fast (nl := 601) (nx := s16_x_5) (decHints s16_P 910 [0x677d387d191988cbd194a4a19f9f3d59,0xfd3250c3cbd19150c393193987d6a76d,0x76d6499af98dfd4c931b77d33438888b,0xf194943cfd44a4597987f1c49c931b,0x2b87d3b4dbd190bdfd319450c8919339,0x8b1ab3229880befd36a22d61db986b,0x94ebd7ebd010f7000f6affd99efd29eb,0x9d130f4f9d94fb397d420ff94807fc98,0x88850f3640c340f1907fd3d319897d30,0x50f43fbd191984b40f193193f948d198,0xf4970fc933b17fc9f90cd4a02cc933b,0x34f989e02c190ba02c31920f89193198,0xcd397d0a85b2b37f41957f19494327f4,0x4640c193489fbdaa60ff919d319880b0,0x1cdaa890f5b3a4250d4212c212c3b449,0xf950c82cd850c3a41eb49aa90f7720cd,0x50c77fa50c1957faa950c2cd78180f67,0x191ba0f306d31919aad9a50c1b90f74a,0x922d8b012cbb8012c97f7883cdd8d22d,0x98dc1d3a8db8d6b50c8fd740c81b1cd1,0xba8d85d3e4d6bd2b31dcb0031dd923da,0xdad4cd74cd8bd2b31d3bdd0fcb46d03d,0x322cb7f3a7f8a7f3ead1a86d9bd0dad0,0x886cd3b7f319222c76fb4d35cdcbd319,0x379da39322cf953d05cd31939822c76f,0xb7cd76d20d2b6cd77dea88888cd3f50c,0x3287d10d431dacd193be92b722c79e92,0x9d50d21daa29c7f31d9cdaaa7d8b18cd,0xe7f360cabaa34afad7f260c81d82aca2,0x3d31d88829d3031d3aaaad93311dbcd0,0x31d18ff9e0f3888888f7f33560cf94b5,0x33b50c660cf7f660c18d308fdcdaaccd,0x1fc9f94811fc93e0fecd43660c888ecd,0x4d86d8bdcdb32c431d498f32cc9318f0,0xf0f760c28d350d31d86d1b0b11f386d5,0x48f8b77211f442caa342c41f0b0b21f3,0x81f32c742c160c642c50d48f3a4250d4,0x1d3aaaa260c51f3a41260c4951f160c7,0xc04cd360c942c31d942cd2d1b342c303,0xc42c86d31f3b1b442cd2dd2d031f8a42,0xf3339e958f1a1949429b4360c1b48f47,0x250ca8d95d3661fa60c868f198958f68,0x152c310ce9a8d33052c310c38d740cab,0x52c6cdbfd152c5cdcbdf4d78f310c888,0x92d78ff8d03390db6352c7cde8d88f32,0xfb38cd77d2979893aad668d822cf6f39,0x1926d3998f316d071feb6a7d76d9978d,0xfdea92d87d0098fc7f194fd952cf9acd,0x488f0ef95fdf9f91bf959efd292921fd,0xfd99a8f9938f7f1ca52c20d8a52cf96b,0x8d000dbd10d0d0f9fd0b10dd2d089e9f,0x96998fbad2794a71fdb1cebd00c52c0c,0x7022e2929da0f29691bd8a2b952ca6fe,0xf14d2a2bdba1ba8f1cd296fd29d52c29,0x3a1a467f9999e52c2b701992b77d7fb0,0xff52c37d0893b8ba50c86d1a1a49426b,0x4c60c1e1ac60c1a1abcd36d898940de7,0x95b19047dc3d00040d0e1aab1a8d52c0,0xd0abd1e087f00b12c1e03cd0d8d00aa1,0x362c2e0aa262c77282bc52c0062c8bb,0x9c9593ad462c462c394590ac9319f90a,0x62c60ec959c981fc9662c595981f23b3,0x88862cc9c97]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2 : List (List Nat) := decSt W_tab 334 [0x12ef94cf080a,0xb63230ce376,0x12f008df1748,0xba676f562e6,0x12fe44f4c778,0xe8ef60840,0x12ef950e01a5,0x12ef950e02f5,0x12ef94b06484,0xb636355d986,0x3c8ae396390c,0x2e67838894,0xe8ec4ab11,0xe8ec4ac61,0xe8e986ae2,0xeb8caa32c,0x12fe449729ae,0x176a15ad4e,0xb6322ee4634,0xb6322effc94,0xb62e93288e2,0x12efc7c4c366,0x12f2ad887190,0xb632318cdd2,0xb64c6abec86,0xba58dc69f72,0xf6d5313b86c,0x12fe9b3424bf,0x117c7c279e9ff,0x3c8ad3dff93b,0x12fe0d29a973,0x1e4114b731a0,0x12fe9b3424c9,0x12ef951f1ec4,0xe8f070de8,0x12ef951f074d,0xb63798b3ab6,0x12fe0af7d0d9,0x136c3570c779,0xee308c4e7,0x13807dca89e9,0x2e67574811,0xe8e986ae9,0xe8e988879,0x12fe0adafec7,0xe8e9a3c3f,0xe7f0e7842,0x1730598264,0x12ef94b2b2df,0xb62e9329204,0x12ef94d944bf,0xb62e95923e4,0xb62eb91b038,0xb5a3a46a226,0x117cd96e35ff3,0x117c7c279d66d,0x117cd8bcc0c73,0x12fe4fb1da4f,0xec1acca07,0x136c3570d1df,0x3c8ad3dff2ab,0x12fe0d211993,0x12e9c4c7572e,0x1e4114aea1c0,0xb5a3a2d2568,0xf21ff7a3e62,0x277603b017dd6,0xf225a7acc9a,0x44461b5f95e,0xe8f709760,0xb64033c9546,0xf4d96ae4f,0x13807de92da7,0x3c8ad3fcd83f,0x12fe0af7d0e6,0x12e9ea7ade46,0x1e413a6228d8,0xe8e986af1,0x12ef94b2bd4f,0xb62e9329c74,0x6dafe8543bf6,0x6dafe8544ccd,0x6dafe8560093,0x13a33a149cad,0x13a33a165073,0xf5c4b1de0df8,0x139a91aba86f,0xb3b72a2c0f,0xadfca433ed98,0xee308c4f4,0xee308d71b,0x855aef5bfc,0x14cdb4b1bb0f,0x13807dca89f6,0x13807dca9acd,0x13807dcc4e93,0xc873094f9bb8,0x3c8ae369f896,0x3c8ae36a096d,0x3c8ae36bbd33,0x3c8ad3e04b63,0x3c8ad4a8c493,0x3c8ad3dff948,0x2e6757481e,0x3c8ad3dff929,0x2e675758f5,0x3c8ad3dff92b,0x2e67590cbb,0x2e5e76e5d8,0xe7f0e6b68,0x12fe0d29ba69,0x1e4114b74296,0xe8f7e3580,0xe8e986ae4,0x12fe0adb0fbd,0xe8e9a4d35,0xe7f0e8938,0x12fe0adb0fba,0x173059935a,0x12e9c4cfcf92,0x1e4114b71a24,0xe8eb045b7,0xe7f2481ba,0x12fe0af1083c,0x17306f8bdc,0xe8e986ac9,0x12fe0adaf1dc,0x12e9c4cfd22e,0x1e4114b71cc0,0x12fe0d2994e3,0xe8e9a27af,0x12fe0d2994b4,0xe815d0e0e,0x12fe0d299490,0x1732a81830,0x2ea4e641a,0xe8e986ab3,0x12fe425e9fff,0x1e41150fa864,0x173059b930,0x1e4160234e10,0x1e8982847978,0x2ea4e520b,0x12ef96200fe4,0xb641500e306,0xf21ffaa53fa,0x12ef94b2ac59,0xb62e9328b7e,0xb62eba7d12c,0xb5a3a5cc31a,0xf21ffa9dc14,0xb6308520ac8,0x12ef8e1ea1f4,0x12f273e2501e,0xb62e9a0a20c,0xb5a5706fcb6,0xf221c5415b0,0xb62e9326844,0xb62eb76dc58,0x12ef96af0d89,0x12ef94b26c6b,0x12ef90572e48,0x12f2761adc72,0xb62ebd92e60,0xb5d3cce124e,0xf25021b2b48,0x12ef8e08cf48,0xb64c23c9dd0,0xb62e9324c6f,0xf21ffdb4506,0xb5a3a36c0b6,0xf21ffab9b74,0xb62e9324bad,0xb5a3a8e204e,0xb5a3a8f4486,0xf21ffdb6434,0xb994adc68,0xb63659027f8,0xb5a3a35a703,0xb5a3a361094,0xb62e9337e2a,0xb62e9f77c88,0xb62e9337f78,0xb62e94857a4,0xb5abd2744a8,0xf22c5148118,0xb5a3c218cc2,0x12ef94b29e6d,0xb632e0b2a6c,0xb5a3a2d9ad4,0x12fe4fb1da59,0xb6ec5364c52,0xb632e27941d,0xb63112bb093,0xf7bf7dfd2c8,0x12feeb27829a,0x12efd0dbada8,0x313c7a1aa14a,0x12efd2df7438,0xbb40a990afa,0xb632e506e6e,0x12ef9dc7659c,0x12ef94cf080f,0x12f2b8c1c5d4,0xb632e27940e,0xe8f445578,0x12ef955c4edd,0xb63c97e9896,0x3c8ad8840b48,0x130c976c1ac0,0x12ef9dc74e25,0x12efd2df7404,0xb6ec517a886,0x12ef94b06acd,0x12f2b8a32892,0xb632e08f6cc,0xb632e0aad2c,0xb62e9328f68,0xf7bcfe6266e,0x12efd2df73fe,0xb632e337e6a,0xbb40a9905c2,0xb6379a9de82,0x12fe9b3424ba,0x1e413a622265,0x1340bef99489,0xec1acca11,0x136c3570d1e9,0x3c8ad3dff2b5,0x12fe0d21269f,0x12e9c4c7643a,0x1e4114aeaecc,0xb5a3a2d3274,0xf21ff7a4b6e,0x12ef94b0644a,0x10aa41891ea,0x8ba2ee7ea,0x12ef94b06eba,0x12ef94b07d14,0xe8382d450]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelNA s16_T 6 s16_d_6_2 := levelStepA_fast (nl := 601) (nx := s16_x_5) (decHints s16_P 843 [0x9b62c09d3adc9897dbbf909df90b862c,0x6072c138888888d62c66c62cf9f981f5,0x5d3add62c39c9c8f8b6a272ce9172c09,0x88772c3ad672c3ad81bb62ccb762c39c,0x91bf9598c72c46b45b072c44c9595988,0x2c4464594798f8ff96b45b172c6f99af,0x8b962c8945d20f3ad398082cf944fb86,0x934d887b4b8bb8f20f4f90b0b0bc72c4,0x2c6aa1f79991f72980b0b91f410d97db,0x2db1f00dd70b9fcd009f20f1920fe918,0xa6782c5959782cf9b2d4a2d0a459b1f2,0x7d38d1f6782cda0bc1f819ff9f981ddd,0x880b29f0a1dd660aa1d19e1f19a1d19b,0x49f19292c5959f82c3b4594a1e590a0a,0x9f0b6f959883dd5959f1f3359c1f0e59,0x195919f0e193981b0b292c591be1f665,0x1b49f590a6a6a170c2dd0a40a0a0b02f,0xc49dfa39dca3dd30d49f0292c2a0a0b,0x69f39992c5959399b5939662c3590a27,0xc69f0a470c419470c89992c13d0a0a19,0x98c92c46b4b92cda6447922d470c2470,0x2cb92c612f39c9c9e92c39d1f6c979fb,0xf912fb8f79f962cc92c89e92c5929f76,0x1222f5940a22f0a1922f59590a19594a,0x40a1a2c39c93439333b7d34393b7d590,0x42fc932f89f3c9e1f3a2c41989f34489,0xd3ea3947b644a39410d0a83a2c30a0a,0x4d39886a2c5bea7b3add8f5a2c39a2d2,0x99f74d39770cf1f772c5bea89889a2c7,0xa0a83b1b9a2c39870c39fb9f872c888,0x90ab72c8939390a2b1baa2c390ae8f89,0x9596a2c3b2c4a0e59b95a0a2b1bba2c3,0x4885b2c447a2c594394f9794b2c191bf,0x988b2c00d9a595b89f5b2c65a00df9f9,0x9f19590b8b2c5dd8b596b2c19890e193,0xf8a4b593a2c6a4b2cb98ae9f49faa2cd,0x2f00d9a399f3ddc920dabc9c9b989872,0xb82f5dd89302fc72c5beab70c9b3988,0xab93ca91f10db98a8fb2c52f39db70c4,0x9359b2f19f9595962f59594a459892f8,0x2fc91bf9b9fc90b6c9a1fb2ff8f19f93,0xb2c899a4ddc2f32f32f81d4c2cc9f98c,0xfb99a42ffad2f803fc9f49d32f87b2b8,0x3944795b2bab2cb989282c1e0a6b2b72,0xddb90e4b8b594f90a0af2f440a44594,0xb1f3e0a0af8fcd0a0a6b6bd9f40a6a0a,0xb0bd9f6a5b2c683b2c4a6b3be9f890a,0x12a0b8a2f78fb2c729b70c2b70c0be9f,0xa700e0adb0a6dd7803f79932f132ff2f,0x9fb900a0a7001e0a77c70c20a0a74e0,0x1af7c953df9d6dfed8ac2c0e0a70a0af,0xf3dc1d13f13ff9c6ddc2cf3ddc2ccb3a,0x2d2c19494980d2c194af959fc2c2b31d,0xd2c5b1931d2cf9da19f9b7f0d2c81d2c,0x2c81f81f3d2c4d2c59593d2c1031d742,0xc594d2cb7db7d1939e6d5d2c53d93d3d,0x7d4b7d197d2cd1d3887d2c59590a85d2,0x5ab77b2540c935559b7d2b7d89d2c6ab,0x29cd2c29bd2c20e29f70c]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3 : List (List Nat) := decSt W_tab 334 [0xa6646cc33477,0xa6646ef6a2e6,0xa6646f05e522,0xb64840bc8f6,0x12ef95668583,0xb63d6d1dd56,0xb5a952d8f3a,0x12ef9dfdc6a8,0xb7d04263aa8,0x12ef951b9fd3,0x12f2ffb4637c,0xb63751a31b6,0x12efd0a70068,0x12f05c90ce8a,0x3c8508757c1a,0x313c356097ca,0x12f3182243f2,0xb5a5fe0a5fa,0xbb124f2427a,0xbf0f34efbe2,0xb6e805d9f15,0xb5a5fe0a600,0xb5a5fe0a634,0xb62e94effad,0xb5a5fe0b48e,0xf22252dcd32,0xc3da0c792,0x317ee9625b7a,0xbb1ac4c6f8a,0x130cca4bb6e2,0x25efca3a82,0x12efd0a8a875,0x12ef8e088592,0xbb124d55ce2,0xe99e62ab4,0x1d13c464,0xe83b0c989,0x12efd0a6ea41,0xe83b0cad9,0x8f6256dde,0x31aa5fd98e6a,0x2611263558,0x12eff202e523,0x12eff202f0d5,0xd3e2a17894a,0x31bea83350da,0x3c8ad84f47ed,0x3c8ad84f524f,0x3c8ad8510615,0x135dc3c4fac0,0x133dd935e66a,0x130c97375765,0x130c973761c7,0x130c9739158d,0x12fe0adaeb43,0x9b24560ed6da,0x76e9437e60,0x313c35bc8322,0x718edbbec53a,0x25bcb5db05,0x25bcb5e567,0x313c3543b235,0x25bcb7992d,0x25ad2bd530,0x313c3543b243,0x1730596ee3,0x12ef9d945747,0x12ef8e08934a,0xb6e8040c7cc,0x12ef9da1e323,0x12ef8e161f26,0xb6e804e53a8,0x12fe0adaeb4d,0x12ef9da1e5e6,0x12fe0d2111d7,0x12ef904eab7a,0xb6e8286dffc,0x135dad88ca8b,0x9b075387edc6,0xb7cfd131fca,0x9b076789d4db,0x9b076789e08d,0x9b075387edd7,0xb7d03bb09aa,0xb7d04cebf74,0xb7d03bccb47,0xb62e9320f9d,0xb7d03ca5723,0xb62e93f9b79,0xb7d03ca59e6,0xb62eb7827cd,0xb7cfd132010,0xb62e93fb089,0xb5a3a2d301e,0xf21ff7a48d2,0x12ef904efda1,0xb5a3a2d2d3c,0x12ef950fb577,0xe83831cfb,0x12ef94d27865,0xb642b364436,0x12ef8e08b806,0x12ef9061b70d,0xb5a3a40292a,0x12ef94b2f17f,0xb62e932d0a4,0x12ef94d275af,0x12ef94d27872,0x12f2762512ee,0xb62eb8ae128,0xf21ff8cf3c2,0x12ef8e089344,0xb5a3a3fd316,0x8b38716e4,0xb62e9320fae,0xb5a3a2d1af8,0xb634f590c7e,0x12f287d18bf6,0xb62fd375a30,0xf2211396cca,0x12ef8e161f20,0xb5a4bec4c1e,0x8b394a2c0,0xb62e93f9b8a,0xb62e932b53e,0xb62e93fd0e6,0xb5a3a2d1d94,0xb62eb772952,0x12f287d52660,0xb62fd3af49a,0x2c2f5d981d14d,0xf24f7008262,0x12ef904eab74,0xb5d31b361b6,0x8b5cd2f14,0xb62eb7827de,0x12e9c4c7533e,0x3cda71e4b42,0x2ea45d6de,0xb5a85a1cb32,0xf21ff7a5d90,0xba2a802f69a,0xb62e93fd4d0,0xb5cdb0a8182,0x101e6528e0,0xf493183e5,0xf49318535,0xe8e986afb,0xa6646cc31aa5,0x2c6bd9ecd2bf6,0xc61eb1dbc2c,0x12ef94b22141,0xc61eb1f728c,0xb62e932a980,0xa66182938282,0xa66184cf73c2,0x12ef94b06474,0xb6407ada8b6,0xb6407ada954,0x8ba2ee814,0x12f07ba8569e,0xc9040b0b282,0x12ef94b0ef71,0x12ef8e4e4b64,0xb62e9e82034,0xb5a95360cd6,0x12ef8ebe9d66,0xb62eb376f82,0xb6365d5e166,0xb5a952d9487,0xb5b27c10b72,0xb62e93384b0,0xb5b29c9e67a,0xb5ce3eca332,0xe8f850490,0xb641de309e6,0x3c8ad8ba83c8,0x130c97a29340,0x12f019f0ab04,0xb6f0c28df86,0xfd8885be86e,0x12f019f0aafe,0xc10c30ec7c2,0x6dafdf90bf4a,0xe9a5167f0,0xe841c06c5,0x9820f5226,0x12f0018ec099,0x2e791babe8,0x3c8ad84f5e0d,0x133de45c9784,0xebf8040cc,0x130c97376d85,0x12fe0af7d0d7,0x12ef8e25710a,0xb6e805da58c,0x133dce206749,0x12ef94cf07f2,0x7171d956757e,0xe863438f1,0xf2225364442,0x12ef8e257104,0xb5a5fe92396,0x12f3182243ee,0xc3da0c78e,0x12e9ea7ada56,0xf22252dc18b,0x3fed7588c92,0x8ba8e5080,0x12ef9d949499,0x12ef94b2d22f,0xb62e932b154,0xb62e9a255d0,0x12f2767513ea,0xb62ebdae224,0xf21ffdcf4be,0x13a342f6b297,0xf0d3afd7d,0xf0d3afecd,0xe8e986afd,0x6dafdd457c23,0x12f01c2e5683,0x12ef94b06ae3,0xc13af7a607c,0xc13af7c16dc,0xb62e932ac1c,0x6dafdd3ead34,0x6dafdf7c54b6,0x6daa13f4f890,0x12ef94baa3ed,0x6dacf30f0d62,0x12f273d4b8bf,0x6dacf54afea2,0x139bbb4fa7c0,0x2634aed0d0,0x12f0158b8095,0x12f0158b81e5,0x12ef9d928b23,0xeda149b0c00,0xb4e0ce2b60]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelNA s16_T 6 s16_d_6_3 := levelStepA_fast (nl := 601) (nx := s16_x_5) (decHints s16_P 778 [0xc639398ed2ced2cc4ddd2cdd2c08bd2c,0x4ded2c0e2cda93d64d29fb7fd1f390e2,0xfed07dfd2c31d080cd4de0dfc2c93d50,0xc5ad31d86f31d04adc993d17d5d2cc6d,0xc080c6ad3a3a080c1af1fd2e2c96f1e2,0xf5593280c6d2c32d06b0080c83a3a2e2,0x7d2c884e2c558280c3e2ca1d9ad39513,0xc7e2c852b6a9d2c0bb8d2c0e94e2cd1d,0xe2c539390fd50ae2c3988e2c2e3900e2,0x5981f2c393988ee2c51e398ce2c3939b,0xd84f2c5ea3f2c394b8e2c529ea33ea5,0x95b9e2c20d9920d6620d992c5bfe2c62,0xb6a6a10d10d69f1e07f2c20d20d3f2c3,0xc6b088f2c2ea1d32d5b10d10d1b4f2cd,0xf1f59bf2c89a1d39323fe1f8f2ce9af2,0xc3598e2c0595979895597e2c3d1d39f3,0xa1d480caad3e2c38ae2c59799b13d9e2,0xd49de2c2b32d68d3afce2cda8888cf2c,0x585884af50680c2b8f2c3fd7939585aa,0xe2c69d78dfe2c5887dd5087aee2cea1e,0x3982b1b4af0980c2b23f9a0f2c20d4,0x3fb91f2c85790b1b1b5af0ef2c26d890,0xaf0af2c4fd2f2c10d6e2c873fb9a80c3,0xf2cb9084d5af8984d394af5a2a81b1b6,0xf95939d4f2c79d8dd02f79d297dd3dd3,0xdd43f4dd9dd2a6f2c6f969d665fd5f2c,0xdd16af84db98880b8cf2c89049d7f2c9,0xb83f0b873f8893f89053f9dd859d79d7,0x113c85595951e2c292969691e2c01b61,0xab3f997afd40ca3d02a84d8b59029559,0x4d413c084d87af05d0596fd02984d291,0x3413c02979d3aaeb0342daddb1dc3f2,0x813c5a5afa14dd3f0d3f6a79d8c3f05d,0xd813c9ddc40c9dd99490c8c2d89da9a9,0x50d590cfed1a590c50d9dd2b1b7af0d1,0x13cb13c47daa99d0a81b1bb3f0a5d36d,0x433b0d4b0df9479b0d643b79c13c1e0b,0x13c99c939a996c99af929829c937a293,0xb0d620c1a19d13c431a4794af97999d,0x6d023caaf13c6ae3faae90b99d13c290,0x1e0292922d00e3f19dd2ce986d8b7728,0xfb7f123c8af8af3b4c93123c194a4379,0x1f031dfd2c8af5b19f3f6da19ed2c6f3,0x29c93c9c90523c39a0d04feb6eb6a0dd,0x2d9af652d6a52d12f009afeaeac9604f,0x723ca90c3939990c29ff4df3f10d10d5,0xa0d723c8bddaafea0bafa90ca90caaf0,0xafbddcaf7a04fb0ddafb0da0dcafb0d6,0x90c3a3ab0d8caf8a9afea292b523cf9a,0xdc7d33dbb42deafeafd90c83a5ad90cd,0xbba991deaf5af90c88d8d23cf90cab33,0x2f49017700496ae23c1a0cd23c49190b,0x99622ff92914f29cdd07a293e2d0e592,0x1a194914f01a794af96b994999cdd09a,0x393930e39fafb7d03930b99298cddcdd,0xe90bfe1d20d233c51d581bf398233c79,0xc3982bf0e393393733c32db7d0b1bf79,0x8a33]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_4 : List (List Nat) := decSt W_tab 334 [0x93b0a0435,0x93b0a0585,0xc0b07117713,0x8c3110ec3,0x133e2da640c0,0x130ceba7b1b5,0x130ceba7b305,0x136c3570c777,0xbdcaad69c2c,0xbdcaad8528c,0x130c9737580d,0xb6e8041a2fc,0x12f100f486c5,0x130cfb3375bd,0x130cfb33770d,0x13807dca89e7,0x12f0018eb0f3,0xbf0f3305e9c,0xef2948a45,0xbf0f33214fc,0x25bcb5db3e,0x12ef9d94a1a5,0x3cf33e150c58,0x3cd35eac91a8,0x3ca2118768f7,0x2e79277ecd,0x3ca2118768f9,0x2e7927801d,0x2e6e00e537,0x3c8ad85b38c3,0x3c8ae369f891,0x3c8ae36bb577,0x3c8ada5ef5e4,0x3c8ad3e04c8c,0x12ef8ed15712,0x3c8ad84f4911,0x3c8ad84fab07,0x3c8ad8515ecd,0x3c8ada641130,0x3c8ad84fe1d3,0x3c8aee84a921,0x3c8b2cc8250c,0x3c8aee8505ac,0x3c8b145a3a24,0x2e6788a3e0,0x3c8aee84a90f,0x2e676bb3e1,0x3c8aee84a911,0x2e676bb531,0x3c8aee84a91f,0x2e6757480f,0x3c8ad89d93c4,0x3c8ad84f4809,0x3c8ad84f48bf,0x3c8ad851022b,0x3c8508589298,0x12ef8e088138,0x3c8ad84f4eb0,0x3c8ad89d93c9,0x3c8ad84f4e8f,0x3c8ad84f4f45,0x3c8ad84f4e67,0x2e675ab60f,0x2e62e63b14,0xe837dc0a4,0x3c8ad84f4808,0x2e67574819,0x3c8ad84f4802,0x3c8ad84f48c0,0x3c8508589534,0x12ef8e0883d4,0x3c8ad85104ee,0x2e675904ff,0x3c8ad85104e8,0x3c8ad85105a6,0x2e62e7f174,0xe837f7704,0x130c97a5fac8,0x135db89e6129,0x133dd935e679,0x130c97377559,0x130c9739291f,0x313c3543c5c4,0x133e228b9028,0x135dc3c4fabd,0x135dc3c4fc0d,0x135dc3b911bc,0x135db89e6127,0x130c973757da,0x9b24560ed6d6,0x130c984b180c,0x130c9737b3f9,0x313c35bc831e,0x130c9737579f,0x133de45c800d,0x133de45c815d,0x133de450970c,0x133dd935e677,0x130c973757aa,0x718edbbec536,0x133dd935e6af,0xe8e986abf,0x133dd935e667,0xebf802955,0xebf802aa5,0xebf744054,0xe8e986aca,0x56feb46a06,0x130c9785a33c,0x139d8295f018,0xf08c9ea08,0x130c97375781,0x130c973911a3,0x130c87ad4da6,0x12fe0adae759,0x313c3543ae48,0x130c97375e28,0x130c9785a341,0x130dd0671abd,0x130c97375e94,0x139d8295f01d,0xf08c9ea0d,0x130c97375e07,0x96c8abf90d,0x130c97375ddf,0xe99bf0bf3,0xe99b321a2,0x130c97375ded,0xe8e98710d,0x25bcb5e17c,0x130c97375780,0xe8e986abc,0x130c9737577a,0x130c87ad5042,0x12fe0adae9f5,0x313c3543b0e4,0x130c97391466,0x130c97391482,0xe8e9a27a2,0x130c97391460,0xe99b4d802,0x130c9739144d,0xe8e9a276d,0x25bcb797dc,0xe7f0e71bf,0x130c97375797,0x12fe0adafc69,0xe8e986ab7,0x12fe0adafd0b,0xe8f8a1fdc,0xe7f0e75cd,0x12eff42f85cc,0xb6ee667ba4e,0x12ef8e08b7d2,0xb6e8040ec54,0x12ef9049902e,0xb6e8281c4b0,0xb5a3a28109a,0xb6e807a9590,0xb5a3a27fe8b,0x12ef8e1165b4,0xb6e80499a36,0x12eff42f8c52,0xb6ee667c0d4,0x12f0d6c24e47,0x12f2476b9b6d,0x12f0d6c255f3,0xd071c91a49c,0xe84b385e9,0x12ef8e113aa6,0xb6e80496f28,0xe838a4367,0xf8e0a312d,0xc4a29732b843,0xe8e987117,0x12ef9d929160,0x12ef8e110676,0xb6e80493af8,0xe8ea2aa4b,0x12ef9d9cca94,0xe8387f9a6,0x12ef9d9cca70,0x8c31b4e10,0x8b38f9862,0x12ef9dbd178d,0xb6e80610d14,0xb6eb7c474bc,0x8b38f8653,0x12ef8e08b684,0xb6e8040eb06,0xe7f0e82b2,0x12fe0adb0934,0x1730598cd4,0x12ef8e08aeb0,0xb6e8040e332,0xb5a3a2b7822,0xb6eb7c62b1c,0xb5a3a2b6613,0x12ef904d2a98,0xb6e82855f1a,0xe8152f6c6,0x12fe0d1f7d48,0x17329e00e8,0xe84653a01,0x12ef904d22c4,0xb6e82855746,0x8b5cb89a2,0xb6ecdfb8c4c,0x8b5cb7793,0xe8e986a97,0x1e4160236d60,0x17305994a8,0xb6e8040eef0,0x135dad88e9cf,0x12ef94b0825c,0x9b0753880158,0x135dad88cac5,0x135dad83b0cc,0x135dad83b086,0x9b074cdfff32,0x133dce20adbd,0x12ef952af34a,0x7171d9b260d6,0x133dce1b361c,0x12ef94b27c13,0xb62e9325b38,0x133dce2057a3,0x12ef94b06ab0,0x7171d937d83c,0x7171d9398e9c,0xb62e9326992,0x133dce1b35d6,0x7171d9625fda,0x7171d28fed92,0x139d6c59c12d,0xee3248280696,0xc49ce1d9e7bd,0xc49ccdd7f507,0x15616f97d19d,0x2d21502b6680d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_4 : LevelNA s16_T 6 s16_d_6_4 := levelStepA_fast (nl := 601) (nx := s16_x_5) (decHints s16_P 1056 [0xdc9324f20dc96b4c33ceac932bfea43,0xc310d1a2c10d84dddd10d39020dd33c2,0xf233c51dea3faf5a0ce33c10d10d8c33,0x29533c10daf2cab0bfe1d20d20d23fe1,0x4a0b66f9eaea5c9b939043cfa42f99ca,0xba34f34f2a2a3bf89fbf90b668ac93bf,0x543c39443c55390343c393958f890e39,0xbea295295ea80e8939343c443ca2d20d,0x8920d443c20d20d993929743c29643c5,0x43c8919543c10d89191999843c99643c,0x40cab250c641d20d62b30d643c1a1987,0xc7a0c870c59770c598961f3ad740cf97,0x1bb0d943c39723c08a0c6b6740cab250,0xd43cb0db0d884bfb0d39399a0cb0db0d,0xc054f2929844f39aaf4bf8f43c29f1f8,0x898999992b44f399939f99edda90cb43,0x1a1a1b253c39baf1a89893b4b10d86bf,0x1bca52f10d30d99f20d3893e43c893eb,0xc8bf30daa0c7bf3ea35bfea3ea3eaa9f,0x874faa0c992930dba0c30d44faa0caa0,0x9329ca0c74f0fbcafbcaca0cca0c1e29,0x8920d62f662f29ea9bf3929290eea0e2,0xf9da0c654f884f41d7bf3988fda0c54f,0x1dda0ceddb9f6b9f20dd53cfaea0c84f,0xfabf2a0e99f9da0c6edd83b8bf41d7b4,0x2cbbf2a9999699ea0c74f099fb99fac9,0xd1beb83f9f9199920d9bf39999920d2b,0xdf2c7a349a9d94f170c6a459fe1d5951,0x3afeb032af059b933f5989ef2c9a1b0c,0x4b0c5994fa9d593b0c6a49db51d6da19,0xce33cf93b6f9f95b0cf9b0df9b0df9f9,0xf97a4bfeacaf0e5988cbf5959943c620,0xc4ff92ba4ff99ab43c6cbf0ef9888a4f,0x9f959b0d0b1b563cf989b0d263cb0d39,0xb9b0db0d8a63cf9663cf9c43cdaf796f,0x59a0d5593595b63cb0d0bb4ff910ddbf,0x43c37939d4f598c63c5979d43c32e590,0xa59598dd02f0d63c30d7dd3dd99c63ce,0xc351d833359329f63cca39dd4f5559d1,0x4f598273c597af43c35959173c559073,0xf0ed50cf29f4f856b0c55bf3173c7a8e,0x7a9b643c30d7b0c30d2b273c05f30da4,0x1ba73c897a563c29373c1e2988a73c9a,0x97a9b743c0cf58a38e73c598b0c52929,0xf07aca9b0c29b4fe4f50e2958a0b15f1,0xedf954ff9f94a4a0ef93b65595b2925,0x9fac4f2edf9f9ebf196f9f9392ed19f9,0x6b05ff9f9edda0da0d660ef9e1d669df,0x99998ba73c899a43f4dd3ed1e996f988,0xf199abb843c53f5aba68583cf9ab0c5a,0x25f09afabb0c9949db9d5a1e99ba7b15,0xc198963f1919891919783c393919ba99,0x95973f4edb9983c595597935f1a5bd73,0x9f91bf955f0b583c59596bf5979345ff,0xed1a0e19f1d19f9f9e73c753c5af94af,0x10d89e9b9eb1a5b1ed891983f8919194,0xf40d2984d5ed29f9f10d92fba82f6b0b,0xc4eac93fbf2933438ac9338aea8aeaa2,0x355929529c9629295598ad83cea29d83,0xed3500d5965ff4f1cf2952965f07a29,0x7edeb0c6ed0edea86edc967a7bf3bfc9,0xd05f889ed6c900d8bfc9c905fc9c98ed,0xdaed24d2a29c9a73ceb0c9eda3d30da3,0xed9929c98ed393c8edd7d25f74f00da3,0x52942daed029290c0c0c0cca0e298eda,0xd0294b33d33d29c9d29295b295b29c9d,0xddb6a52c198919192a2a39b2fab33dd7,0xf6ab9bab2f8993c84f2ed2a5a75f2a6e,0xc0c75f2ed10d19e975fba7ed9b634fa8,0x2c0c62a3edc2f0e2a8c2f75d85fba991,0x52d52dfad2f82cfabfb9d2a5a7b9ed2a,0x3c39383c996620d4c2cf96b393cbaba6,0x95ffb0e99b9de93c3ed2ae93c4920d49,0x996ddd93c1e993cf99c2daed0992ae2f,0x92e0a19c9340a33594a347b75dd7d02a,0x2a3c0afb900a3cf5ed4cf30a6a0aa5fb,0xb0d0b0b80b80bcbfb0d3a3c0898994f,0x29f63c1ab099d4fa9c63cd9b0db0d]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_5 : List (List Nat) := decSt W_tab 334 [0x139d6c59c094,0x12efa8b37307,0x139d6c59c007,0x139d6c59c7b3,0xee3248280d1c,0x12efa8b2f5c7,0xc49ce1d9ee43,0xc49ccdd7fb8d,0x12ef94b06aa2,0x12ef94baa3d6,0x12ef94baa3a1,0xb7d03c53e70,0x12efa8ad4222,0x12ef95a21941,0x12ef8e1118fa,0x12f273d4c6de,0x12efa8ad41dc,0xb7cfd1b9d66,0xb62e932574e,0xb62eb76cb62,0x12efa8aef882,0x12ef94b220fd,0x12ef904d0a3a,0x12f27610b81e,0x12efa8aef83c,0xb7d03bcbbb9,0xb7cff578ea6,0x12efa8b2b870,0x12ef9531c217,0x12ef8e08e5af,0x12f273cc82aa,0xe83833700,0x31309e351fc8,0x31309ecc6ea6,0xfa7465d595e,0x12eff42f85c6,0xbdf811038b2,0xb62e932ccba,0xb5a3ac2e50a,0xe85b643e6,0xf21ffbc9d32,0x12ef8e08b7cc,0xb5a3a6f7c86,0xc49cc7301220,0x12f09cfd83ad,0xe8382d585,0xc4a299610e02,0xf24f056e53a,0x12ef94baa3ad,0x12ef90499028,0xb62f69120c3,0xb5d2b09c48e,0x12e9c4c237f2,0xf220a984abf,0xf224af7697a,0x3cda074ae1a,0x12ef950fb569,0xe83831ced,0x12ef8e426108,0x12f2740b2a5c,0xb5a3a3fd464,0xb5a3a285472,0xb6365901d88,0xb5a3a2808e3,0xb63658e69c4,0x8ba8e40dc,0x8b38f90ab,0xb5a85aa48ce,0x8b42552cc,0xb62e970f89c,0xb9989adfc,0xb62e98565cc,0xb5abd273a38,0xb5a3baa652a,0xb5b5addedce,0xb62e93326c0,0x12f2499d5615,0x2d21aba3bd942,0xf220b0f7a0e,0x12ef94b06b0e,0x12ef94daf8cc,0x12ef8e1165ae,0xb62e93b670a,0xb6320c054ee,0xb5a45c25962,0xfa74665dc32,0x12eff42f8c4c,0xb634f591ad8,0xb642b364abc,0xbdf8118bb86,0x12ef8e117a8e,0xb62e93b4f8e,0xb5a45dd95a2,0xc4a2995f8e6e,0xe85b6b12f,0xf220ad74dca,0x12ef8e113aa0,0xb5a458a2d1e,0xe8687a94e,0x8bb004d28,0x12f09cfd8a33,0xcbbbdcfd01c,0xc4a2972be98b,0xe8382dc0b,0xc4a2996990d6,0xc49ccde234b0,0xc49facfc4982,0x96b26ab55c,0xb62e93aa208,0x12f273d4df8c,0xb62e93aadc6,0xf220a93372a,0x12ef94daf883,0x12ef8e110670,0xb6320bff5b0,0xb5a4546167e,0x2c2fba2d40753,0xb62f69143e0,0x12f2812b8164,0xb62f6914f9e,0x12f2812b5a3a,0xba6a9ddda,0x12ef9b67a45e,0xe8387f9a0,0x12ef94baa3b2,0xb62f6912103,0xb6315a54518,0x8c0e627fe,0xb62f69120c8,0x12f2ab4fee42,0x12e9cfe5638a,0xe7f16ea1a,0xf220a984b46,0xf2229a757b2,0xf220a984b32,0xf6a6d5894e2,0x2f563e72a,0x12ef8e28d88c,0x12efc58c4034,0x12efc58c86a1,0x12ef94b0d7f5,0x12ef95911399,0xb5a645a3706,0x8b3a75c2c,0xb62e95254f6,0xb5a645a8d1a,0x8b38fdc3a,0xb62e93b5378,0x8ba300530,0xba2a80b7436,0xba2a86760d4,0x8b3eb72c4,0xb62e9c97c6c,0xb5c3d64cd1e,0xd014188b9c6,0xb62eabe9aac,0xb640e574c64,0xf21ffbae96e,0x12ef8e08b67e,0xb5a3a6dc8c2,0xb62e93277ec,0xb5a3a544046,0xf21ffa15940,0xf21ffb0b2d6,0x12ef8e08aeaa,0xb5a3a63922a,0x12e9c4c59f7a,0xf6a6f948622,0x3cda4e5c18a,0x12efc58df694,0x12ef94b2578b,0xb6365902024,0xb5a3a2b706b,0xba2aa476576,0xb62ebbdf220,0xba32d433c64,0x938c74e54,0xb63b1126a94,0xd0143c4ab06,0xb640e5902c4,0xf24f50a5b86,0x12ef904d2a92,0xb5d2fbd3ada,0x12ef94b3b297,0x12ef904d1700,0x12f27610c52a,0xb62eb76ec00,0xb5d2fa3b25e,0xf24f4f0cb58,0xf24f50024ee,0x12ef904d22be,0xb5d2fb30442,0x12f27610a9bf,0x12ecba1a250a,0xe8152db5a,0xf24f4cd0c7f,0xf24f4cd0c3f,0xf87693952c2,0x5df98a8aa,0x12efdbc357c4,0x12f27643b6b0,0x8b5cb81eb,0xbbfa3ec3216,0x8b65ddf20,0xb62eba984f0,0xb9bc23a50,0xcd5cd4d7816,0xe8615967c,0x12ea103bff8e,0x1332329d2af6,0xfc4400225fe,0xc15a8d96e,0xf224aeee6c3,0x2ea494117,0x43019571ba2,0x43019e46bfa,0x2ead686ea,0xf23010b0396,0xb9a102dfe,0x624cf41dbd52,0xf21ffc004ba,0x624d77147cde,0x36d3ff61e,0x54642b861a2,0x22bb9358e7f32,0x12ef94b0905f,0x12f2ab4fe7d7,0x12ea103c22c8,0xe7f0e8a80,0xf21ffaba880,0x12f273cc961a,0xe7f0e8ae7,0x12ef8e08ba68,0x12ef8e6ce8cb,0xb62eac047ea,0xb62e93272b4,0xb63659056f0,0xb63671e682a,0xb63659092f4,0x8ba31172c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_5 : LevelNA s16_T 6 s16_d_6_5 := levelStepA_fast (nl := 601) (nx := s16_x_5) (decHints s16_P 553 [0x30cf29f4f2959e4f7273c4a3c8073c59,0xd8e73c2929325fb1d15fa3d05f30d0ed,0x8583c09996b9dfa2ed6a29ca0c29ea1e,0xc93f85a3c35f59599ea0c999920d683c,0x5590edb69013c5cf4eda3f4ed5a3c983,0x7a3c413c00eb00c20c559db6955945f,0xc8b5911d8a3c8a3c193a42e0d547a3c,0x4999498b10f9493b1d99979d40d84d3c,0xfca3c8a86cfadd1ab5f7afb5f7c3f3b1,0xaac5f79dc5f295bb1059570e297bedb3,0x1e2905d29296cf29ced0693e29784d29,0x5f75ed29ca3c72902292972b0bb5f059,0x3c292952908cf292984d298b7ded728d,0x450d459cf299cf29e5f297783b3c293b,0xc0c533d05d05d33d5942ddedded5b3a2,0xc0c2965facf297012929acf4c0c3b514,0x9bced87bced7b3c5c0c1695c0c1cf115,0x3cab3ca3dca21d7ed298bcf031e29acf,0x6c0cba8a73a8edccf6c0cf5fb1d24d39,0xfa3db1df5f2a2930dbcf30da3da3db1d,0x42d7c0cd7dccf9929a3db1ddcfd7d8dc,0x888ecf42df5f891b21d9b3c21d42d33d,0xd59e5fc9d0e29ccf1a2942d42decf33d,0xe290beb3c02969292905dc9d0bdcf884,0xf292905d296bab3c2900e29fcf297010,0xc611d4c3c85fa90df8993ca9080dfd3,0xa813c99991df99ab3c0d90e2b771df8c,0x3cd93ca96c3c82cfa99986c3c2a09992,0x2a81d89d81dc2d75dc2d5a8c0c6c2d7c,0x9c2dc2d2df75d9c3cba2dfbbc2df5f89,0x1b2dfb5f03e999c0cac3c9ddcbccf0b9,0xc7dc3c81816f73cf999c3c78b012b799,0xac0ceb1a1a49501a4949554df99999c0,0xd00e1abc0c1e1a5df6cf851ac20c2e1a,0xc3cca3cab089cc0c1a1acc0c40d2dfbe,0xe1a91d0d3c041adc0cdc0c1e1aab1a9,0xd196df6df040d1a1a1df1a06f089ec0c,0xfc0cdb0aaa0aac3cc5f19399d3191999,0x2b2b70cb000b13c00ac9341933b430a3,0x5df99ced01990d0c993b199]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_6 : List (List Nat) := decSt W_tab 334 [0xb62e9322725,0xb994adc85,0xb62e96c16b8,0xf6a6d503548,0x4301985114e,0xb5a3a5e76de,0x2ea772c3e,0xb5a3a5eeaf4,0x2ea77a054,0x4301985a218,0xf224aef4732,0xb6455687cde,0xb5a3a5f07a8,0xb62e932645a,0x10fd2e8fb7f8,0x2ea77bd08,0xf21ffabf816,0xb994b19ba,0xb62e932d340,0xb994b88a0,0xb62e9f84810,0xb9a10fd70,0x8ba30067e,0xb5a3a72e40e,0xb5affc75c82,0xb63db432644,0xb5abd2773a0,0xb62e933930a,0xc960c9c778e,0x105557bdd746,0xb5b002bc56e,0xb5abd2767e2,0xb5b01e2f0f6,0xb62e93395a6,0x546439912b2,0xb5a3b113242,0x2eb29e7a2,0xb5a3c3e7cc6,0xb5a3c40308a,0xb5d03042b42,0xb5a3c439812,0xb62e9339c2c,0xb62e9339d7a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_6 : LevelNA s16_T 6 s16_d_6_6 := levelStepA_fast (nl := 601) (nx := s16_x_5) (decHints s16_P 117 [0x7dfdb1e0a00a2d3c2d3c00a77520e0a0,0xf704d3cb9774d3c0a20a70a0a016fd5f,0xfaa3df7cf9df0a38df3e0a8df4cf6aa5,0xa70a70a00fc0cdc3cded74fc0c7df59d,0x92970a778d3c270e0a70a00a777d3c20,0x89d3cad3c09d3c0000d3c2970229772,0x984d4df8cfbd3c892e0a00a00a0a6acb,0xcb1e040d2]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := ((s16_d_6_0 ++ (s16_d_6_1 ++ s16_d_6_2)) ++ ((s16_d_6_3 ++ s16_d_6_4) ++ (s16_d_6_5 ++ s16_d_6_6)))
theorem s16_l_6 : LevelNA s16_T 6 s16_d_6 := (LevelNA_append (LevelNA_append s16_l_6_0 (LevelNA_append s16_l_6_1 s16_l_6_2)) (LevelNA_append (LevelNA_append s16_l_6_3 s16_l_6_4) (LevelNA_append s16_l_6_5 s16_l_6_6)))
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 1483 = s16_d_6.length := by decide +kernel
def s16_d_7_0 : List (List Nat) := decSt W_tab 334 [0x286308f1fade09f,0x1ef42b0a2a21a,0x12f17d4bd7f0,0x1ef4879f68e7d,0x1ef487c29fe3c,0x12ef94c17400,0x12ef9da39070,0x18b4ae18bc49b0,0x12f28a01a66c,0x18b4941457b9e6,0xb62ff6774a6,0x12ef94dca5d0,0x16d0e2c642dfe68,0x12fe0adaf1ca,0xedb0c3f462992,0x12ef94e528a4,0xedb0c3f3da6be,0x4efd2646f9cec8,0x3c8ad84f47f0,0x130c97375768,0x12ef9d92a76b,0x12ef8e089734,0x18b49f953110f6,0xb6e8040cbb6,0x1a1423e00a7228,0x13fd0a932fe8,0x18b4ae18ab60ab,0x18b493fe2258c7,0xefd1addf868f6,0x12f273f1a1e6,0x18b493fe47b560,0xb62e9577020,0x18b8531482544e,0xf21ff920f0e,0x18b493fe22936c,0x12ef94b06415,0x18b48b4f3533a2,0x12ef8e08972e,0x18b493fe2258d8,0xb62e9324e2c,0xedb0c3f556417,0xb5a3a44ee62,0xedb0c3f55641c,0x18b4941455e981,0x18b4941455f3e7,0x12efd750876f,0x12f297531047,0x18b49423e1ad7f,0xb630ef1683f,0x12fe210e8e37,0xedb29369c3fc8,0x12efd750876a,0x18b49421a923c2,0x12f297531042,0x18b49423e1ad7a,0xb630ef1683a,0x18b49fab64a1b2,0xefd1af42bf9b2,0x18b4941455e97d,0x18b8700bc921c8,0xedb29369c3942,0x12ef94c17451,0x18b494148aace0,0x18b4941455f3f1,0x12ef94c19f00,0x12ef94c17fb0,0x8ba400350,0x8f1b72a7cc9374,0x12efa47452d8,0x18b49414712464,0x12f28a1b10e4,0x18b4941472d828,0xb62ff8292e8,0x12ef9da38f14,0x18b4ae18bc4854,0xb7d03cc0314,0x18b4941455f3ed,0x12ef94c1683f,0x12ef94c173f1,0x12ef94b06e7c,0x12f289ffe064,0x18b4941455f3de,0xb62ff65ae9e,0x18b494149d6796,0xb62ffad2256,0x12ef9da3a688,0x18b4ae18bc5fc8,0x12f28a1e79bc,0x18b49414748d36,0xb62ff8447f6,0x12ef94c1686e,0x6dafdf8d4fe4,0x8f1b72a7d87dc8,0x6daa1407a788,0x8f13e61270cf6e,0x12efa4870c3c,0x12efb1c78d20,0xea2cd6ce0,0x12efb40016d8,0x8d97e9a78,0x18b4ae286f32f0,0x1307056df7ec,0x18b4a88fc40b66,0xb777ad3c626,0x1d28b304544,0x12efa8e56640,0xe83b5e4d5,0xe83b5e625,0xec856672c,0x8fccf0b06,0x18b49414932fac,0x18b49423fce864,0xb630f0ca324,0x12fe2129c91c,0x18da61c9741d1c,0xedb295a23168e,0x1306dff7b70c,0x18b8702f8d454c,0x12f299a6d4e4,0xbbf255884,0x12f289ffd61a,0x18b8702f4fff0e,0xf3f1a5fb9ce,0x12efb1da468c,0x12ef94edaa14,0xe8eb3a564,0x130c8e706b64,0x12ef94cb9ec9,0x12ef94cba019,0x12ef94b06402,0x18b49421a923be,0xb630cb8de7e,0x12f2ada3ac5c,0xea2e0264c,0x12f29790567c,0x2bb6c1a887864,0xe85d17e89,0xe85d17fd9,0x12f29753106a,0xe85b643c2,0x12f29753103e,0xbbcd193de,0x18b49fab819060,0xefd1af448e860,0x18b4941455e984,0x18b870318888cc,0xedb295c5ba046,0xedb295c98e684,0xb6e96914b20,0xedb295c5ba05c,0xb62ff65a444,0xf3f1c98438c,0x18b49443162438,0x18b494241ef3b4,0x12ef9daf7968,0x18b4ae18c832a8,0xb7d03d7ed68,0x12ef94cd528d,0x12ef94cd53dd,0x18b49423e1ad8c,0x12ef94b063ec,0x12f2998b99fc,0x18b49423e1ad76,0xb630ef16836,0xb632e25def8,0xb630f2eae74,0x8c32dfd08,0x8ba4bd62d,0x8ba4bd77d,0xb630ef1684c,0x8ba2ee78c,0xbbf0a1d9c,0x12f19a2ad648,0x108b30b608,0x383c7f36363dc,0x4efd26470ad30c,0x3c8ad8604c34,0x130c97485bac,0x12ef9da38f11,0x12ef9da39061,0x12ef9d928aec,0x12efa43c27ec,0x18b49fab64a1ae,0xb6e96745c6e,0x18b4ae18bca63c,0x1b024d6e039148,0x18b4ae18bc4851,0x18b4ae18bc49a1,0x18b4ae18ab442c,0x18b4941455e97f,0xefd1af42bf9ae,0x12f289ffdc7a,0x18b4941455eff4,0xb62ff65aab4,0x12ef94c16999,0x12ef94c169a2,0x12f28a0192da,0x18b4941457a654,0xb62ff676114,0x294a8f773c8,0x12f273cc7434,0x18b493fe2287ae,0xb62e932426e,0x18b8700bc9245e,0xf3ef6d8df1e,0x18b4941455e98b,0x18b494145615ca,0x18b49414807792,0x12ef94c188ca,0x18b4941455e99f,0x18b494f0332b96,0x18b4a8467c03b2,0x12efa43c27e6,0x18b4941455e990,0xedb29369c3427,0xb62ff65d08a,0xedb296e1fee06,0xb62ff903252,0xedb29369c343b,0xb62ff65a45f,0x8ba2ee7a7,0xb63db42e656,0xb77318bbe72,0xedb29369c342c,0x64ce5acbadee19f,0x12ef94dca620,0x16d0e2c642dfeb8,0x12fe0adaf21a,0xedb0c3f4691f2,0x18b49437de8501,0x12f2adcfef9f,0x18b49437fd28bf,0x12f07737432f,0x18b49478461ecf,0x12fe449729b7,0x18b49437e049ab,0xedb5792d720c8,0x18b49437de84f2,0x12ef94dcbbe8,0x12efc8777d70]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_0 : LevelNA s16_T 7 s16_d_7_0 := levelStepA_fast (nl := 1483) (nx := s16_x_6) (decHints s16_P 3816 [0x99b0952698501169500226a09bb0a069,0xe2912112101919080d23d009791e04ae,0x5a5a4550b79a9d292935d29109523d30,0x18335222832e10e1a60d35d098eb1a4b,0xa4d555d336845d3338333666c5d83269,0xd2865d3d0c455093d0c443e534d65209,0x7a909a4d777a9e5d77d5d4d0cc5da944,0x559411559f5d5bb14111091165d4d0c7,0x3b6f5dc959eb5988979795959009453d,0x9111b53db9b9a9818dc90e59b4d0ec93,0xe9c5d83d38d0a98838d55928d1159510,0xd0041d41d8895d0c5d0c6b6deb608939,0x1d66d0c648d5d0c5d0cb4d41d45d3941,0xd0a0d8d6da0d198898c6d5d0c41d06d4,0x4da0dc4da0d8b6d67d0c6a0d559a0d34,0x7dc9563b06d52957a555ea5598355886,0xa18d2a55d02a89890e2a62ae93917d50,0xd052db952a86f64ad26f2a07d2a664d2,0x2da4db9b9eedeed10d0eed87a1c05bc6,0x69d6d030ceed4ad52d17d52d6eed54d5,0x79a9d790030c4ae9e6da9d030c9b0952,0x909c4d39a1c1896fa9d030c80d9a1c09,0x2ad0c35d521d5e5d4d83d1fda904d2a1,0xa2e787ad7bd0c297858d16adad0c3b55,0xd0c1a91d827d56adbd0c77a9217d8a7c,0xcba9591d65d11d1aeedeedb983b1c1ac,0x9e9aad0bb269dd0ca9068dcd0c91d6ad,0x8d09dd0c86fa9f3da996d09a979194ae,0x2a60e2ae90c0d68d083da927ddd0ca95,0x3fd0983d8ad2ae4d2a6a6d2a44d02a89,0xd5db95fdcb004fd0a90816da978db92a,0x78d1b26d03b1cdd0ca97ada9a97a1ca9,0x2a83dc0de5d40dc0d3b16d05ada6f04b,0x814d1919609b95ad6fd09adc0d2fdc0d,0x93124893d3d8931220196e91636d1114,0x69f4d3412434d3d347922419331147d8,0x47fd434312233414d114388d793414d4,0xd33d3d893c936d3c9337d64594398d12,0x63e9164b847d7a98885d3c934a8d3888,0x241934690ead312857d33011e289196,0x38fd122bd3380bd11e21e3419118856d,0xbd1286b56d331222414d1e3113323b8d,0x57d1523b5bfad0c936d537d9fd695d33,0xb5f6d552b5bdad769f2ded1c699b0b1b,0x111569111b8d0c5d92da9c6f02abead3,0x3e10e0c184bd3121d6f5bb1691559595,0x917bdc1d0e0c116bdc1d0e0c0e0cc1d,0xd8d73d11afdd30c9bd1e73d8bd5e173d,0x18e6f73dbbd73dae1d30c4bd0e73d118,0xd2223376d1e13612177dd30c73d73d1e,0x228efd1e1311883b76d1118e8d231887,0x22f8d331e13113311dbd3200f1ffd332,0x8bdc9c1dc1d5bd97d6509d3207f1810f,0x1d8888840fc1d30fc3d05bf6fa1d2b3b,0xd160f1c1d2f30c5f30c40f329bd119dc,0xc886b50fc1df30c8c3ddfdfbd2b87dc1,0x2c6909e6f1e0c7b28e02c69c1d80ff30,0xc1e0c17f292b6b2b3bafd76bd278801,0xc18b0f112b6981cd1e0c890f2a02c1e,0x877f2e0c190f20cd2e0c2e0c27f1e12e,0x31a0f270f3337f1e13110022212b12c2,0xe0c1abb2b3bd8d3a3e0c5a51ec1d887f,0xabd4cd0d0f2c0f3e0c1b2b1cd23e0c3,0xa9d6f85cdc3d322c0222c0a7f1274e0c,0xd491c0f4e0c1b2b2cd2bb6bcb7bd4e0c,0x961db9777a9822c7722c75e0ca97bd7c,0xd01ec96663b8bdc9c96661d5e0c7a970,0xdadfa7d61099bdacdadf9cdc96c988c,0x97e0c0e3a60d3bd8d3a5a5adf3ac7f6,0xc778e0c0abdd7f0d9129d7e0c3a60d3a,0x9d8e0c7a9709acd772ea9e7f0708b540,0x49491121f7f498b11bcdf9494e120912,0x949f9bb210b609d908ff949113f9f95b,0xa309e0c08f0f7f05b49f9e0f115b493f,0x2d493f0f38ccd3315d4318f6b4476d32,0x190193315d4365b4e911162262ecd43f,0x43311224191e315d33e15e201f443124,0x21f89191e3ccd636e91116226288b32c,0x11224242c3dcd1e33e15e288f32c3124,0x4894421f19219f0f3687d48f48342c33,0x642c450d494643b38f45b3ae8d494489,0x1e70708742c703b28f8b7cfd20f2dd92,0x30089be0c5e3642c78b77671b01f7ecd,0x300c42c89b42cfb333a42c3942c38903,0x89858f89890089893193e9d9657d2193,0x1f43311e92458f1e370d33e15e208919,0x491bb42cf92af982d2a1e17e6052c296,0x98943a6e89252c99152c4982d2a11e96,0xc4961f4e989c42c8989493a89894ead8,0xb40c700747d00776e0352c1a8989152,0x19609f8d352cb40c00252c7052c7e91e,0x1e2488f378f41934daccd419452cda19,0x43952c412398f43471f33dcd344da1e1,0xc31b78f3315d193452c636b44f6f3493,0x52c388f219192f0f1dfd8a8f34493a52,0x2c38e52c6b44efd3493c52c78ecd7a9d,0x71f19f52c317f1c362c34262c4933806,0x662c38462c125e3471f062c4191e11e2,0x43388762c411221e3162c3471f3e15e2,0x50d41b462c44b32c3b43a00f49441b44,0x2c28f7dbdc62c2b62cd92b8f50d44942,0xf8b7362c777072c7f62c78d62c78b766,0x19019172c449489343ab8b7b8f772711,0x94a4a19e99b0956d2b69272c44194944,0x31b43c9672c0e198c8fda4e0d372c191,0xc194a415d1949c94919d0d4493fad319,0xc72c19b72c4e8f49972c38772c3b4372,0xe0d319319042021908919d91b6f21988,0x2c434c8f370d341e11e2182c0e198a1f,0xd2a491109111091282c434124a1f3397,0x91249082cfe0cf9e8f49fe0c49d8f682,0x94404244a4a4e9db790979fcd49fe0c4,0x4193b400dd41949424199b4b72c43b44,0xa9b961d88b1f061d182c22d91f0672c0,0x61df8fab22dcb00272c61d761db97f4d,0xc1ff9d941ddf94111211ab22d88282c2,0xbd3d3d43193c92ddf9d9411f9d919f3,0xf82c34e1f198d1f1949c91dd44949193,0x331919d911bd21988292c439f19f1f49,0xd91424449d0e19839de0d02f4e1f1919,0x5e2469f640c44943992c419640c02f44,0x8c92c33b92c41122333439d3f82c33e1,0x91121fe0cf9fe0c494ddf9f1ffe0cbe1,0x449443b43344d9124812ffe0cf9e92c4,0xc3b4494441a2c194949b43b4292c3b4,0x40f0c4b19493a493b48fd43b43a3b40f,0x2c419d9128889f0f0c19e92c49b92c42,0x22daa22d0b3b49f08f77b8d36a2c195a,0xa2c22d888a2c777a2c22d1b1bc92c22d,0x7222daa3dd22d8b72dd778b7f4d77aab,0xd452c99fc9610fd9d22daa0b822f779f,0x6909a9f388f2da21f21c1d852f378fcc,0xa60d09dcbda8b7d2d81ff32c707ff2d0,0x1f92da94e0cb9f262fd9250d438ff6d3,0xc44c9310f493c9f71f242c31f8d662c3,0x4b2c33b2c493398f433dcd31d3c9f2b2,0xc0786b2c7862c342c8b707f4b62fd924,0xf8b77723b2c7eb952c77442c8b1e78b2,0xf4942448f50d45b3a09d49444da44472,0xd60da560cab2cdae0d38b18b1150d472,0x2c19ab2c3939e9fe949c94b496366d88,0x39e2fda888b2f48fb2cda8882f7b7937,0x792daebd91214d5daf50cfb2c3797919,0xff50c884ba2fdaf50c3f50c37b79da79,0xc2c124f2f1e3b2f5c8f1e31e11e2da0a,0xc2f5ad8f6636f2a11091110918bc2c3a,0xd28813f36fdc2c124903f36f36ff936f,0x73bd2779194ae9e91d2c6909090d2dd2,0xd1bac2c286d6ddd2dd2daad2dd2fe0f7,0x89493a4b5a495d45da4da0b7982d2cd2,0xc41f2b1bbc2c241f41f50d41f393941f,0xc31d7d2c27d9126d2c3f0c6a5d2c24d2,0xb9672c6a6a3f0c09e0c0a9049d2c38d2,0x493f98b1112114d2c3f0c2b1b1af2e2f,0x60c31dd9156d214d49f9d9ad2c11495b,0xc9da560c8888bd2cda560c4da560c335,0x2c31dda44949c949c937fd4331d366d3,0xa46e2c31d883e2c492e2c34bd2cda80e,0x3387e2c112232e2c34cd2c3333e15e2d,0x1f93e2c36f49dd2c36ff936fbe19e2c4,0xdde2cd9126d2cce2c4936ff98ae2c112,0xd2daad2dd2dad2c773bd4fe2c3ee2cd2,0xd2d2f2c7780f2cd2d1b1b4e2c86dfd2c,0xcab86d78b7798d78b7786d4f2caa3f2c,0x45f2c86dd2daabe2c78e2c72d2daa5e2,0xf493a493a450d495d43adada4da44944,0x941f50d3b2bce2c499e2c42441f50d41,0x4431200079330034ae90e9111792227,0x1b41b4006f2c4331122001e3033e15e2,0xc39e967f2c41a1a49428894eb6b3a1a4,0xcaf2c30fa8d41d45d623f38f2c82f772,0xb52f89872c150ca52cbf2c8cd150c150,0x50c882af64f0c633f150c3988cf2c08e,0x9cba7df97dd840fc8d37da0d34d85af1,0x3f65f0c608fba9f8dd372c19452c3908,0x72c43370d2936b44336336888886b4b2,0x6566593f483f3c965b2af32e2cb2f339,0x2f4b5ae8f0e4982d2a4927fc949a3f49,0x98363113c49013c49c965b3af493e2cc,0x5b4af6b4437f3493003379793339393e,0xa55df2d6f2de939413c39b3f47af4936,0xb2c89c72c19a8f9cd450c450c47f85d2,0x2d30493c3ff6d0b1b83f653f06e2ceb4,0x9d0813c088b7b5af0e2f91f0acd19d4f,0xc52c10d00ecd61d61d46d52da4d61d88,0xfbd7dd6160f61d0b0b1b93f6b9f8f61d,0xcdd959d3f2fa1f2c8f58f1790898dd31,0x70f079b13c23969d603f082c1d8f68f0,0x63f0af191980ff2d2d13cd9c13c43f31,0x4454447a45473f92d182c7672c0a90fb,0x50d43a4250d49e2cbc2c4461f50d43a4,0x8b71afc92c2977023c229f13c1e0ce3f,0x7052c2977a977a9f3f78af729123c2cd,0xe1b0fd91e1e3f8b77a9293f779f282c7,0x1e167fd961e104f496115b496a3f4961,0x54b5a549499b4b5a49523c49611d9649,0x6f0c49ce2c13f4949152c6f0c4977f49,0x93cd523c723c13b1099af6f0c493a409,0x7a9a97baf7aaf72b7a97f0c7fc2c12f9,0xf0c77a909113c722ffcd77252c2b704f,0x900caf4331122001e3034e1204e29af7,0xa87f494caf1a44393948952e40f0c447,0x7f078b6aeafd92d2d2daf50d494425b3,0x776a6b7077a978d23c7d2d73d2c08b79,0xfb9cdd41a494daf8b77a92b3f777b9b9,0x61d888233c1a814f8f0c1a4d2c1aebc0,0x11d352c1a642c91d65d61d61db961db9,0x3c0633c6d2c42f07d98f0c3b6be3fa94,0x69540c0a90a7f2bf0633ceb074e0c073,0x9f13cf94900e9b095b49d90d90d0fdb,0xb062fb62c07222cf2d9b09540c49f99b,0x322c24f08733c92d0aa3f0ca33c024fe,0x4d60ef2de9f2de9f2df2d07d2c5a2cbb,0x2cb9f896a2c19c62c7b0b2b4cdc6f2a4,0x906cdf2d20d9292d1b3b5b023c601b5d,0xa97e33c70d33c7a2c0c33c0ddd9d2c1,0x43c70f33ca9014f8b7772add2e70a9,0x62c742c8543c0ddd08883bf0d33c8a2c,0xbf751fddda9faf540c6b2b123cd9d3fd,0x62cd52c7cb001e78843c7e62c0743c73,0xc7007cad00778e0233c8b7772813c7f,0x7cb0074bf0bfc60c00aaf78af721e0c6,0x43c051f08d43c1bf8b777289db98b43c,0xc822cc0de5d4bf0743c02b0bc33c99df,0x5bf75b3b4bf3ff2d92d40dba2c09f072,0x159514109179590a06969782c0099d70,0x59253c19593b6c959eb5988944f55941,0x149b4111edd19198b10b44f54f19c90e,0x898919898901989e9d92a6bf164f3b41,0x474f79341698bf89897bf4489753cd3d,0x74f39d3d8946bf4379594edd4e9dc959,0xd2b2b44f84f17bf698d53c484f449bf4,0x1cbf1e10918bbf20124f9db691abff4,0x4fadfaf0cdbf11adfaf0c263cadfaf0c,0x563c89c1f4d9f91dd4f9cbf4d9d9894a,0x663c4d9f9d9440]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_1 : List (List Nat) := decSt W_tab 334 [0x18b494383c22b8,0x12ef950e01a0,0xe8ec4ab0c,0x12ef94dca471,0x12ef94dca5c1,0x12ef94b06442,0x18b49437de84ee,0xb6322ee3fae,0x18b4948e7b7fff,0x16d0e2c642dfe69,0x117c7c2781849,0x12fe0adaf1cb,0x18b494007104b3,0xedb0c3f462ae0,0x18b4948e7b8009,0x12ef951f0748,0xd91705e68c5ee9,0x18b493fe3f2c19,0x8f1b72a7bb8f29,0xe8e986a89,0x12ef94b06449,0x12ef94b081d9,0x18b493fe225a07,0x12ef94b2359f,0x18b493fe225a04,0xb62e93214c4,0x16d0e2f438f8d6f,0x117cd96e19b3f,0x16d0e2c642fc313,0x16d069fb8afa238,0x117c7c278183a,0x117cd8bcc049d,0x16d0e2c642dfe59,0x117cd8bcc05ed,0x18b49442f9358f,0xd91705e68c694f,0x12fe0adaeb3b,0x18b494006874d3,0xedb0c3f3d9b00,0xa66477d8b0ff,0xd90f793b0e02b8,0x277603b017dbf,0x12f27411f306,0x18b8536f6af3d8,0xf225a7aae98,0x12ef958890c0,0x8f1b72a7da32e7,0x12fe0af7d0cf,0x18b493fe3f2c26,0xedb0c64f12218,0x8f1b72a7bb8f91,0x12ef94b06451,0x6dafe8543bdf,0x8f1c264d1fb6ff,0x13a33a148bbf,0x8f1b72a7bb8f36,0x8f1b72a7bba00d,0x8f1b72a7bd53d3,0x8f13e5fc3d32f8,0x18b493fe224d55,0x136c3570c76f,0xee308c4dd,0x13807dca89df,0x3c8ae369f87f,0x2e67574807,0x12fe0adaf1d8,0xe8e986a96,0x12fe0adaf1b9,0xe8e987b6d,0x12fe0adaf1bb,0xe8e9a2f33,0xe7f0e6b36,0x12fe0adaf1b8,0x1730597558,0x18b494007115a9,0xedb0c3f463bd6,0x12ef95962ee0,0x12f273cc57d6,0x12ef94b06444,0x18b493fe226afd,0x12ef94b24695,0x18b493fe226afa,0xb62e93225ba,0xedb0c3f461364,0x12ef94c83f17,0x18b493fe38637c,0xb62e9481e3c,0x12ef94b06429,0x18b493fe224d1c,0xedb0c3f461600,0x18b4940070f023,0x12ef94b2210f,0x18b4940070eff4,0x18b4940070efd0,0xb62eb80aa90,0x18b493fe2290d0,0x12ef94b06413,0x18b49435a5fb3f,0x18b48b4f25e1be,0x12ef8e088b70,0x12f273cc399a,0xedb0c3f4612f5,0xedb0c3f9ea1a4,0xb62e9324b90,0xedb0c3f461233,0xedb0c8ab24750,0xedb0c3f4612a6,0xedb54ad1372b8,0xb5a3a359c7e,0xf21ff82b578,0x12ef94e528f5,0xedb0c3f3e106c,0x18b49442f93599,0xd91705e6c12248,0x18b4944340b3b2,0x18b4944317d952,0xb632e279412,0x18b494de6eddda,0xedb663568e79a,0x18b49fda07edca,0xefd1b22cf45ca,0x18b49442f93595,0x18b49442f93ff7,0x18b49442faf3bd,0x18b493fe2246e3,0x18b8ace4d66918,0xedb660fa98092,0x18b49442f935c4,0x12ef94e55e0c,0x12ef94e53ebc,0x12ef955c4ed8,0x12ef9dc74e20,0x18b4ae18e00760,0x12ef94e52745,0x12ef94e52895,0x12ef94b06447,0x12f2b8a3220c,0x18b49442f93586,0xb632e08f046,0x18b4948e7b7ffa,0xd91705e68c6959,0xedb0c64f11ba5,0x12fe0adaeb45,0x18b494006881df,0xedb0c3f3da80c,0xd90f935596f9ba,0x18b593000dfaea,0xd91705e68c5ee5,0xd91708c5a82df8,0xa65eac5154da,0xc61eb1db5aa,0xa65ea36f2e05,0xa661828afd18,0xd91705e68c6955,0xa6646cc31a6b,0xa6646cc3261d,0xa6646ef6948c,0x18b49598fc0e3a,0x12ef95eb4b28,0x12ef95668578,0x18b493fe680675,0xedb0c9a3e04d2,0x12ef951b9fc8,0x18b49f954de44a,0xefd1ade153c4a,0x18b493fe3f2c15,0x18b8533a1e0418,0xedb0c64f11b92,0xb6e805d9f0a,0xedb0c64f11ba1,0xb62e94ee6d5,0xf22252dbed8,0x8f140016c629fa,0x18b544c46a9f3a,0x8f1b72a7bb8f25,0x8f1b72a7bb9987,0x8f1b72a7bd4d4d,0x8f1b7586d75e38,0x18b4e2494fa7fa,0x12efd0a6ea42,0xe83b0c984,0x18b50dbfc6daea,0x12eff202e518,0x18b52208209d5a,0x3c8ad84f47e2,0x130c9737575a,0x25bcb5dafa,0x12ef9d928ac5,0x12ef9d929527,0x18b49f9530feb5,0x12ef9d9448ed,0x12ef8e0884f0,0xb6e8040b972,0x1944387c7a1a10,0x135dad88ca80,0x191aa2ee2816fa,0x18b4ae18ab4405,0x18b4ae18ab4e67,0x18b4ae18ad022d,0x18b493fe224683,0xefd1addf856b2,0xca43a915d39cfa,0x9b076789d4d0,0xefd1ade7127a2,0x9402a3815c9e3a,0xb7d03bafec5,0xb7d03bb0927,0xefd1addf856b5,0xb7d03bcbced,0xefd1addf856c3,0xb62e9320143,0x12ef8e088524,0x18b49400687ca7,0xedb0c3f3da2d4,0x12ef94b07cbd,0x18b493fe22560e,0x12ef95a73488,0x12ef8e08937e,0x12ef94b06479,0x18b493fe2254f7,0xb62e9320fb7,0x12ef94b07ca1,0x18b493fe2254cf,0x12ef94b23067,0x12f273cc4152,0x18b493fe2254cc,0xb62e9320f8c,0xedb0c3f3d9090,0x12ef94feafc4,0x12ef94bfbc43,0x12f273d9cd2e,0x18b493fe2fe0a8,0xb62e93f9b68,0x12ef94b06464,0x12ef94b06e70,0x18b493fe22468d,0x18b493fe224696,0x18b853146a7bb2,0xedb0c3f3d932c,0x18b49400686d8a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_1 : LevelNA s16_T 7 s16_d_7_1 := levelStepA_fast (nl := 1483) (nx := s16_x_6) (decHints s16_P 3242 [0xe9d99b09bbf2b694b4fd919f563c18b1,0xda4bf0cebfdabf0c7979da194a4abf0c,0x94f4e9d41b44f5dc9c63cdabf0c88c4f,0x63c20f48b4f641dd20ff9263cc9f96b4,0x1e12188273c20f173c4073cf9f63c48d,0x4114cf0cf63c4cf0c4c4f1221370d294,0x9111682dfb9b091d91db6911fbf4cf0c,0x79f4f49f9d91149f9073c49f9d9a63c0,0xc4f9dbf4d940d979d924a8d9e9699b09,0x22d0a4f80edd90d90cf4f9d9414f9173,0x9b953d8815f0a73c61ddf0c373c0c63c,0xf61ddf0cb922d61d2ddcb00663c61d7a,0xa6ae73c19191696961ddf0c88fbf1e4,0x43d9b5989e73c5945591ed6969569559,0x2db9d193ed0e592eddbeb591959edd59,0x83c2b2b6969383cf969b9db2d40b1eda,0x9d9683c49f9583c49f909da79494ae94,0x590a635f53b6483c8b090a3783c49f9d,0xb598983c5937d594a4abdf19590b383c,0x98865f59d83c595ed0adb0a35f45fdbe,0x94695694ae9e969692b69699ed0a7ed1,0x83c16969493c559393c6969559d83c55,0xb69d7d559aed696955965f5593369696,0x1b59f6ed1b59f66eb2a09d91cf69b092,0xd0a170c0a6a193b4c9d1b59f0b393c69,0x99ed72d0a6a6a170c0783ca90a75f462,0xc9379594eb2b6a44472d170c80b493c6,0x90a1909a993c1ed40a0a993c448890a4,0x29294417b26985085f697b20012696ab,0x19a85f09d99b0909d982982995f85243,0xdb6919999e7d9995f05a1e7d62a99e7d,0xcf0e59f0d94f7990d595950a02cf2191,0x593cf470cc90a3e93c36dd93c9b59892,0x72d83a3c4a5f9aa2d85f9a13d88a5f0e,0xc9343890a3c90a33c90a342a3cb9b2d0,0x9db0e0a115a3c890a791241b90a30a0a,0xcf193a197a79e0d5a3c3b43b4d94d947,0x92e764f22d7f4d7a3c7501c0a22d1915,0xa7979124ae91109110979501c7775cf7,0x590a0b5f4601c4114601c8a3c4601c0d,0x9c9890ec935935f6263cc96bf8a3c6b4,0xf5592b69098ced0ec98ca3c0ac986cf3,0x2b694ae99b090ad5fb9b2da4fb5fa9c5,0xfeb590a6f98cf559ded69695597cf559,0xd9010e0a883b3c8890a0ac93590a47c,0x3c04bcf19198acf191e0d8979fb20202,0xbcf0a08cf0b9cfd9ded0be5f4bb193b,0xb3c3393c93e93c8933c9983c3340a1b4,0x933988944ed19889419f5f339c934389,0xf9eb3c3b393889dcfc9ccf430e8890ac,0xc3c39ecf39bed89c93593945f669b3b6,0x3943d9b593b0e39d3dd63c0df3939880,0x39884c3cd3d8939c939d3d3593939d3d,0x4d39701c701c0aab2edd4f7b253c393b,0x889c3c392df0aca3c397c3c0a3cfa8db,0x9459594335947979590d3c395df0a888,0xdf594797a592d3c196df599c3c445945,0xf0c3c3b459ccf459459594d3c44a5947,0x887d3c1988df7a5979594b4c3c194bc5,0x5916f359359359593459339359379793,0x9f63c4595939b593593797a598ad3cc9,0x935b1dfb70ce5fc9fcf6b465f5971d45,0x5940e3c1bf988dd3cb70ccd3cc97a597,0x6f1ec91cf6073cf984fc9c91e3c8893,0xe3cc932f0ec98882e3cc96bdc3c9cfc9,0x2fc9a5fdcfc9a2d7bdb3ed6a2da2dc96,0x9887e3c32fcd3cc93b6df799a6b6c3c3,0xd19273cd53c19d3d8988988939889393,0x1b7d3c0b79890aced0a4cf85d18d0a7e,0xace3cc9359be3c4eb59ae3c0a3b3b1b,0xf0a2a3c0a0a9ed0ab9d6a373c39d3d89,0xafe3c0a8de3c0a0a8b4b7b5df1e0ad5,0xd54d02db2d0ae4f9b54f0a1f3c0a0f3c,0x4b2b2b0b5b2d3c79b90df0a1bf5f0a46,0x1694ae9db0e692d3c7b96df15aae3c0a,0x5946953f3c5bb1db695597df55902f3c,0xa4a4e99bbb2794f3ccb3a7b255969695,0x4a01c5f3c1e4a01c4d3c4a01cdb1b424,0x62a5a00d3a09d98df3a9b09509d96f3c,0x900db01c9df00db01c00d3a995f3c83a,0x8d3c06f3c19196907f3c00db01c00d16,0xf3ccb03f3ca9b98a88f3c493c08ac01c,0x1c7f3c8ab9699d3c8ac01c5cf8a8a74,0xc4baed30dd01c5a15a1e1bd3c77b98ac,0xf3c00dd01c00d1200dd01ccd3c00dd01,0x88df3c298ae01ced3c29d7d8bf3c469a,0xc8ab92fd3c8ae01c7ca29fbf7b97b98a,0x95590e3c5bb110694ae91ab8ae01caf3,0x9b9a9004c1e3cd97932469004c5bb116,0x95e3c498b1199d96d94e3c13e3c7f4fa,0xe3c099aa2d1204cd9104c498b115b49f,0x88604c99baf01c8e3c99c9d88304c996,0xb7f3cb919e3cbaf01cba7fb2b7a9104c,0xbb2bb0a270c0a72d0a00a904cbaf01c1,0x1e4270cbe3c40a4694792244ae95b49b,0x2d0ace3c198969db69d962d4270c304c,0x90ed2a389d3d0e89fb0a075f19904c0b,0x219b2d897bbf3c198989193a3c898901,0x79e0d4a3c191905f7919d3d891912192,0x4cde3c888b04c0a8a04cb9197bcf3c0b,0xc62d214ccb00114c15fa90b962d0a8f0,0xb9062d270c7b5b6f3c4ee3c62d0a0314,0x714c0fe3ccdf614c0a0a4bf04cb9414c,0xad14c00f3c88a14c15f914ca73c0a78,0x7a3c40d40d25fc0d0a3b014c01f3c40d,0x3c0a0a770a3bcdf840d7b4b8f3c89b2d,0x110a7b4b9f3c19b9d73c0a0ac04c0a1f,0x72d6a024cf3df14c559e14c115951091,0x1c111111c12124c14d8b1d6f011cf14c,0x4c211c424c118224c4e1211c1211c121,0x124c724c5128b1624c56d2dbe0d16952,0x2b69824c56d1c1d1824c66d2b224cd9d,0x1f9697b21311c106967d324c1e0c924c,0xc195d524cc1d411c5424cf9e14c10091,0x1111c4917911091e14e0c9e0cf14ca24,0xc11211cc24c092e1091b24c49111c491,0xfb194ae9d9d979192b698e24c211cd24,0x685234c49194949134cdbe0d034c4919,0xa4b4979034c494939e9c24c49f9492cf,0x4cf9da1191734c49634c494988334c6d,0x34c11311c534c12215134c3291e12143,0x1115b4962a0911d9db69118934c311c8,0x9d94ae9699b090b34c49f9d911f92b09,0x49f9d9834c1f949d24c5b4928d09d927,0x49da4b49889e24c4945549497949c34c,0x4ce34c209d9d34c411c4949934c1411c,0x24ca9038d044c810f34c19e0c03f0cf2,0x969d34c9e0c88a34c1734cb9234ccb0b,0xd93d144cbbf0a3244cbbf144c2498b16,0xc5959124c59f0df0d59244c344c4bd14,0x4c0e59744cb7d344ceb59644c5bd8444,0xc72d170c6a8b44c4844c1b59fd1d8884,0x59550d46f59d44c08830244693032a44,0xe44c8331122583350c935e44c350c983,0x575ab77b255957f44c76969069543125,0x154c2729611c054c2045b3b5525b3b55,0x99711c12929454c29354c20e29254c29,0x1a8454c21a1a8f9d199554c99354c299,0x2bbb22179494ae911179109122a11c0e,0x1d1e21219309654c49a11c491149a11c,0x754c892b6909854cc1d321754cc1d33c,0x3097bd854cb5db24c654ca9954c176bd,0x4cc24cda68d54c3218b54c33a54c2212,0x9bdb54c1da8164c5064c8bda54c35ff5,0x11c559afdc54c02b6909264c93d5132d,0xc10e11ca5dd8dd54cddfe24cda5364cc,0xc966d72d6aabde54c6af24c3f0ca9464,0xec90c9c9bbd0ec93344c564c49224cda,0x7d964c120f11c864c0ec9764cc9664c0,0xbd1e7b64cd97d970a64ce6fc11c324c6,0x1cd64c3af11cc64cc11c7781764c1e7c,0x83a3a77d0e3a4e11c49524cda3a95df1,0xad0291850249169cb01e11c0e3ac64c,0xc5e64c63df0d63d0a1d444c01a121c16,0x5321c564c5858ba1d97d39544c559724,0x399fd5474c58274c558074c50f64cf0d,0x91e394a4a39390f54c2e398539d93c0e,0x3c39a74c01e3988774c5398574c3939e,0x1d4ed19644ca1de9b74c63df0de93c98,0x390a1d6b088c74c06b063d6b00c9a1da,0xc744c334c41d8f74c5664ca1d45f395,0xf0d0380c164c380c0003cf30f895ed38,0xc39074c89434ca0d00380c88184cf0d0,0x264c584c00484c59040f7990d1959574,0x64c0824c50984c088684c000f0d32d00,0x84c58b74c050fc8d57990d5674c391be,0x4c088f84c5e84c532d32d08ab084c08a,0x9d74c17f35797959539e9e9556858829,0xc58594c506b684c5184c84d764c52955,0x5565f559774cea55534c503595585794,0xc565a94c58894c506b784c5284c79dc9,0x94c649094cc913d27f1cf874c4960b94,0x74c5a6ed13d844c974c20d274c2ac98c,0xb1b594c07b884c13d384c9dd99c9a5fe,0x44c634c2a63d00300e90e939f94c13d4,0x94c0421c864c421c004cf47f897ed199,0x34c52d0063d00030300a5d3b1b694c02,0xd2a3c019db99ed72da44ca74c0474c07,0x9d2193480c484c31972d03b1b794c072,0x84c216949f91a4c2f9d310a4c22f9d3f,0x26951d069680c684c590a4c0b7928955,0x980c884cd1d19a113de1d880c784c37a,0xb972dcb02a4c0a80c984cb9e0d07b279,0xc480cfbdf9d2480ca84c3206a1a4cb9,0x1da6a4cf9d5a4c480c83a4cb84cf9d48,0x5795585d84cfbd49c84c2b32d60f7a4c,0x4c55e84c5680c680c84d73a4c5a02c79,0xc880c79d15527a255258559a4c680c8a,0x4c10cd1155ba4c880caa4c55f84c5880,0x980c9dd4a4c15a13d19a1980c1ca4c09,0x57913dda4c980c0b8a4c5194c13d980c,0xb4c12fa4c2b9394ca80c5a4cb90ea4c,0x494c72da80c80fb972da80c01b4c63d0,0x969924c693004a3072da80c0b0b9a4c5,0x21c12b4c8b852b4c696985964c0057f8,0x64c296969296984b4c693c0c003b4c75,0xe6972a6971e0c295596b4c069559595a,0x7b4c5bb1db695951db7954ae9e969db0,0x64c2969212c8b4c69895692a06959595,0x924ae9e959b09790ab4c59b4c690595b,0x4c2955929cb4c519bb4c5519e0d55db7,0xe695ab77b27570e695559ab7697ab78b,0xdb4c2695595957269698370d59696910,0x7eb4c09d9790ffb9b0976909d905d559,0x94c354c8175abb4c682d2a9b4c996b4c,0x5798fb4c521cdb4c1698a4c521c521c5,0x21c621cc64c454c51cd4588989555a2e,0x93c0c29702c4c691c4c621cfb4c55696,0x4ccb001b7b4ca902984c4c84d3c4c772,0xc221c4c3c0c0c4c05d069794c2cdb9cb,0xc4c5bb11695595950116901691ca06c4,0x94c00daed30d30d721c721c3b13b2e17,0xc7e588c4c721cdb4c12aa4c721c721c8,0x821c8c4c552821c821c3a21d21d55934,0xc4c79dcc4c12720921cca0bc4c22ac4c,0x94c8ad7dcaca921c29a34c77c4c0298d,0x9694aeb9be9169ac4c921c9c4c05d02a,0x696909112109109fc4c5bb1169595117,0xcb0f5a6d900b690d4c5bb16915595951,0x3a77f81d4b5a3b55a567f6d932091b94,0xb1d1d3cdfab34ca90d4ca9fc4c1d4c18,8]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_2 : List (List Nat) := decSt W_tab 334 [0x12ef94b2214a,0x12ef94bfbf06,0x18b49400686d17,0x18b49400686d20,0x12f276125982,0x18b49400686cfc,0xb62eb7827bc,0x18b853146a7f96,0xf21ff7a3a56,0x18b49435a5fb3a,0x12ef8e0884ea,0xedb0c8ab240ca,0xedb54ad136c32,0xb5a3a2d19aa,0x8b387088a,0xb62e9320154,0xf493183e0,0xa6646cc9e96d,0xa6646cc9eabd,0xd917541ffc4ac8,0xd91705fa8e504d,0xd91705fa8e519d,0xd91705e68c5ee7,0x15079ce5bda8,0x12f05824d515,0x12f05824d665,0x12ef94b0645b,0xc61eb1db5a6,0xa6646ef690a2,0xa65ea36f347c,0xa6646ef84702,0xa65ea370eadc,0xa661828affae,0x12f273cc3632,0x12ef958bf848,0x8bb0a7be8,0x18b494ebc21826,0xb63d6d1d2e6,0x12ef94b06519,0x2776038ce0dfd,0x18b493fe680cec,0xb62e977c7ac,0x18b493fe680683,0x18b493fed85eee,0x12ef94b0ef6c,0x18b48baa1dcf42,0x12ef8e4e44de,0xedb0c9a3dffb7,0xb62e9e819ae,0xb5a952d8a02,0x12ef959cfdf0,0x12ef9dfdc6a0,0x18b4ae19167fe0,0x12f2ffb4590c,0x18b4948a0a6c86,0xb63751a2746,0x6dafdd3ebcb9,0x6dafdf90b8c4,0xe841c06c0,0x12f0018ec094,0x3c8ad84f5e08,0x130c97376d80,0x12ef9d92a0e5,0x12ef8e256a84,0xb6e805d9f06,0x191aa3022a1fe4,0x133dce206744,0x18b4ae18ab5a25,0x18b493fe3f2c17,0xefd1ade153c46,0x12f273e91f12,0x18b493fe3f328c,0xb62e94eed4c,0xe863438ec,0x18b8533a1e06ae,0xf22252dc16e,0x12ef8e256a7e,0xb62e94ee6e3,0xb5a5fe0a0c2,0x18b544c46a9f74,0x8f1b72a7bb8fa1,0x8f1b72a7bbe533,0x8f1b72a7bd98f9,0x8f1b7586d7a9e4,0x12ef9d928af4,0x18b4ae18ab4434,0x12ef94b06461,0x12ef94b0b9f3,0x12ef94b26db9,0x12f273cc7ea4,0xb62e9324cde,0xf0d3afd78,0x8f1b72b09db5f7,0x6dafdd45744d,0x6dafdd45759d,0x8f1b72bbbd808d,0x8f1b72bbbd81dd,0x8f1b72a7bb8f27,0x8f1b732f3979ed,0x18b544c46a9f37,0x12f01c2e4ead,0x12f01c2e4ffd,0x12ef94b0645d,0xc13af7a59f6,0x8f1b7586d75a4e,0x8f13e5fc3d2888,0x18b493fe2242e5,0x4df92d8e4e49d,0x6dafdd3ead13,0x6dafdf721b82,0x6daa13eabf5c,0x12ef94b06ab9,0x6dafdd3ea6ae,0x6dafdf73d1e2,0x6daa13ec75bc,0x12ef94b22119,0x6dacf3068a8e,0x12f273cc35eb,0x12f0158b8090,0x93b0a0430,0x130ceba7b1b0,0x12eff202e515,0x12eff202e665,0xbdcaad695a6,0x12ef9d928b6d,0x12f100f486c0,0x130cfb3375b8,0x18b52208209d57,0x12f0018ea91d,0x12f0018eaa6d,0xbf0f3305816,0x12ef9d928afe,0x2e79277ec8,0x4efd2646f9ceb7,0x3c8ad85b30ed,0x4efd2646f9ceb9,0x3c8ad85b323d,0x3c8ad84f4826,0x3c8ad84fe1ce,0x2e676bb3dc,0x3c8ad84f47df,0x2e675aae39,0x3c8ad84f47e1,0x2e675aaf89,0x2e62e6348e,0xe837dba1e,0x130c97375769,0x135dc3c4fab8,0x130c9737b3f4,0x133de45c8008,0xebf802950,0x130c97375757,0xe99bf041d,0x130c97375759,0xe99bf056d,0xe99b31b1c,0x130c97375767,0xe8e986a87,0x25bcb5daf6,0x12ef9de0d69c,0x12ef9d928ae1,0x12ef9d944503,0x12ef8e088106,0x18b49f9530fac8,0xb6e8040b588,0x12ef9d929188,0x12ef9de0d6a1,0x12f0d6c24e1d,0x12ef9d929167,0xc4a29732b06d,0x12ef9d92913f,0xe8389aac3,0xe837dc072,0x12ef9d92913c,0x8c31114dc,0x12ef9d928ae0,0xe8e986a91,0x12ef9d928ada,0x12ef8e0883a2,0x18b49f9530fd64,0xb6e8040b824,0x12ef9d9447c6,0xe8e9a2777,0x12ef9d9447c0,0xe837f76d2,0x12ef9d94479c,0x8c312cb3c,0x8b387158e,0x12ef9d92b70e,0x12ef9dbd1788,0xb6e807a8f0a,0xb6eb7c46e36,0x8b387037f,0x18b4ae1919e768,0x194438687828a9,0x135dad88ca8f,0x191aa2ee281709,0x18b4ae18ab61f9,0x18b4ae18ad15bf,0xefd1addf86a44,0x191b1107007d98,0x1944387c7a1a0d,0x1944387c7a1b5d,0x194438687828a7,0x18b4ae18ab447a,0xca43a915d39cf6,0x19443868782896,0x9b075387e356,0x18b4ae19bf04ac,0x133dce20adb8,0x18b4ae18aba099,0xefd1ade71279e,0x18b4ae18ab443f,0x191aa3022a086d,0x191aa3022a09bd,0x191aa2ee281707,0x18b4ae18ab444a,0x9402a3815c9e36,0x191aa2ee28173f,0x12ef94b0641f,0x191aa2ee2816f7,0x133dce204fcd,0x133dce20511d,0x12ef94b0642a,0x191aa2ee2816f6,0x7171d937d1b6,0x18b4ae18f98fdc,0x199763711a3d48,0x139d6c59bfd8,0x18b4ae18ab4421,0xc49ce1d9e668,0x18b4ae18acfe43,0x18b493fe224299,0xefd1addf852c8,0x18b4ae18ab4ac8,0x18b4ae18f98fe1,0x18b4ae18ab4b34,0x199763711a3d4d,0x139d6c59bfdd,0x18b4ae18ab4aa7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_2 : LevelNA s16_T 7 s16_d_7_2 := levelStepA_fast (nl := 1483) (nx := s16_x_6) (decHints s16_P 4135 [0x91092d4c498b11d9f949115ad966d9d9,0xc11ca4ca21ca21cc94ca21c109109110,0x91d94c5a6095d4c5ad983d4ca21ceb4,0xb21cb21c3a3d4c5a490e13d5a609d1d1,0xb21c7bfb4c51b21cb21c554c3a81d81d,0x9dd8d4c13b181c21c99fa7d4c3b16d4c,0x4cbac9dfafac21c994d4ca92d4c89d4c,0xc0c1a11dbd4c546d4cc21c7b0c4c01f9,0x2d72db9dd4cac0ccd4c3a41a462d72da,0xb7b1c4c85c0f11d11dac0c1ad34c91d7,0x9e34c2a3003301069d0f6a209d9ac0ca,0xf002bab7b2c4c002a4c0464c004cd891,0x2e4c001e4ca7f6b7a9f34c8fd4c06aed,0xf044cc0dfed00e4c0edf000edf00d21c,0x63d0363d63d2bab7b3c4c00322c40d75,0xcdc6fa6dfedb44c8b024c63d63d063d0,0xb2b5b0bfb3b4cf0d0fed954cfed3a3c5,0x4a3c6cdb9c44c6a63d001240dd4cfed6,0x3e44c031b4303c972d0ab7b5c4c0072d,0x5e4cc94e4c30791e04a1e03e4c41900,0xc9334e4c38293292936b42e3006e4c40,0x4cc9e7d99c92a9999c9c9649c9329829,0x932a9db0d80d7e4cc999e7d99c935a5e,0x94ae9d9e93e4c48b111279bb509956f2,0xc43331111e28e4cd948b1101b479212f,0xce7d9962a2e10919e4c44312447a34e4,0xbe4ce7dae4cf21c12e7de7d9af21c5e4,0x24e0d6e4c4193b44079244ae99bbb279,0x4c22e078e4ca977b92e0ce4c419ae4c4,0x42450d50d43a4454454031cce4c00b9e,0x79e4c729291e769292969294de4c5b3a,0xc131c554c3a5a493a5ae7d7de4c29702,0x999a977992b773aee4c131c3a483a131,0xd1ab9031c50ebb57ee4c2b7017be4c79,0xa4454889491e4791a1a8de4c040e1a91,0x9194a4a3e9111bb22bb21a6b3a4241a1,0xa3333e15e20f4cda3fe4c124da1e3da7,0x854c3f4c202da43381f4c11223da34d,0x7a9b961d7a94f4c70707eb00f4c22d,0x4ae910961d8b7a970961db922d61d7cb,0x2d30e292e1218501169500111bb27969,0xc7231c29785f4c12929e2d291095e2de,0x7492beb8a231c77b918a8a7ca2e787f4,0x979494ae9e949079fb269331ca909f4c,0xb5da949331c2b095f4c49331c492b094,0xa954c197cd3f4c2a60e89e90c0d9f4c0,0x9cf4c08af4c0b5d892a2a6f4c6898902,0xf1dcb00ff4c0b9722c7ef4cf1ddf4ca,0xcf4c40d005c0f1d331ca9a97f4c49f1d,0xc89b5d40d40d7a3c822c4f4cc0ddf4c0,0xc430194ae911bb2209cb40dc0dc0d8f4,0x5c433e9666a54c336205c4341243105,0x19b54c605c4505c3638305c3dada3791,0xd4dada488945ad54c45a4479405c6da2,0x3f0ce54c805c202705c50d460d40950,0x709605cb9205ccb0a90a9905c77077eb,0x60d2929a05c291092929111705c8b7a9,0xcf0eeb680e1a60da05c091a60d3a431c,0xcc939b05c39e939eb664a5e60064c396,0x60666e9664cbedc9d05c01eeb66c05,0xd164cca3c8cd305c41d0531c2a06e05c,0x1d015c606f05c0990c00041d88941d41,0xa0d89264c35fa7d405ca0d00990c41d4,0x6731c6008115ca0d07979b3d19b05c39,0xc05cea2ec9830415c0a0da0d2bf05c00,0x515cc9c961b015c29c9c9e05c7a5c9c9,0xcced9cd505c2a0600e90e939615c831c,0x9000ddf2a2a515c60002a89892a2a864,0xf66fd05c052d0d5facd605c52d004904,0xcc90c1966f052d52d615c666f0b9b966,0x9431cc90c215c431cb0d80d1980d1115,0x15c7a7a151d8815c431cc90c80d715c0,0xb9b9a96a415cb9e0d009d979315cbdd7,0xd21d1e3b54831ca15c3a831c506a915c,0xc1c7db15ca31c3a3a5a1a31ca05c3a21,0x7caca2e7d15c777c7d7b31c298acac15,0x95ac7f60d5ab15cb31c7701615c8a8a7,0x31c195a60d7be0d0e5a3a8b364c4b191,0x1c190b5a60d5aa15c3ac31c4b19195ac,0x125cd31c1a11de15c025c5a498e15cc3,0xc91d66ff15c91d66fb9225c491a49f1d,0x1c91d91db15c05a11d11d91d1a29d705,0x89892a2a464cd7f805c2a600f7d2a0d3,0x7cb077325cd90700025c2a2ac15c6000,0x520cc0d0c0d000f7dc0d0125c0778107,0xdc0dd15c0040d40dc0dc0de7f905cc0d,0xcf55939e949649102920149169225cc0,0x7b15169850425c5500c9505904960797,0x5c691595729bcdbb27954ae969090690,0xb1691595112569369120101625c55952,0x1f31c425c10915aded62a11091725c5b,0x1a49a9d588949555798825cf31c1525c,0x9e0ca901000a25c041c825c551041c3a,0x90049a0da25c00b8625c10f7fb98cf00,0x8b25c0791e04a1e001d49491e0497cf1,0xe2db25c35e5f034900e25c4900d25c49,0x9e2d29f25c65c25c29e2d2e29c9e2d83,0xc494999492a9949425c9cf4966496292,0x91a5a0996290ad49994999f25c65ad25,0x9e2de2d1e2d7b2b25cacf2696b7b2292,0x35c241c035c02917a241cc25ce2d2932,0x25c499962a7b3c1ded9b09d9235ce2d1,0x9269335c4949341c035c02b099a341cd,0xdbe0de25c4919491909790494ae9d97,0x1ad1adb9bcf78cf1e0435c491949135c,0x697b27725c0745541ad435c08235c3e0,0x1535c11535c69295bb11698359595112,0x5c541c09100d035c30d541c541cf25c1,0x9121d641c641ca05c3b54e2d5e2d8863,0x29235c1e29817292918935c641c635c4,0x9817529329c7d297b229935c29735c01,0x99496535c06491629a35c29835c010e2,0x49741c741c49825c494b5a494b5a49d9,0x99a909a99909a949b35c741c635c2b09,0xd9a9b35c99735c00999335c0e2b7925c,0x949f9835c009f949d99b09bb5ad96d91,0xb935c0490e1aa25c1ab91ad5a0e1a5aa,0x491a1a494b5a4988949494549791a1a0,0xe90c939496363d9b3ce901a1a49a35c0,0xc398e35c39d35c0397903d39c35c3e39,0x45cc939393ab3c39363d3393c9039045,0x98545c3939445cc9345c339245c4e391,0x45c39a0dc74c0b74c4ed19983c890393,0x398845c39d35c0393903d191e3933937,0x35c3371d43ea43c9333e933e90a45c39,0xdc92ac9c9649b45c4370d8e9845c33be,0x945cc93bf35cc95a66c920de74cdcf20,0xd52deb3c10df5f6e0c45c20dc982d8e9,0x6e9e9610d10d08b45ce9b902d02d0e10,0x392a55d45c39392a59392a85797939eb,0x91eeb6eb6e9039e96f74cecf35e45c39,0x84c45f39d45c0392a392af45c390797,0x398055c3906eb61939eb6eb60f919890,0x5ceaea29c9ea835fcf35893930255c39,0xa70d355ce9055c29f45c7a5ea71deae0,0x20d06f492a49555c496e966e9455ceae,0x5c2e0655c492a2a355ce9155c492a1e6,0x455ce9b90b10d02d10d10d000df10de4,0x2ce907943d9b590e39e949610d10d00b,0x6d03939855c55755c01e39005939397f,0x5c193908939755c39955c193988923fb,0x93939f55c19889888b55c398893939a5,0x2983eaea293b55c351dfeacb3938939e,0x65ce9571d2971dc55c29ea0e29c9eaea,0xc49620d20d99649165c396b2929ea290,0xac9855c6c3c20d99649265c41d996d55,0x99920d99065ce95a6996e55c9920d992,0xe3907c3caf2ce9089701c398365c41d9,0x5c41d3903988665c941c3939039565c0,0x600e39039e908893939565c2dfbf2c96,0xc5edb65c33f48d3903941d41da65c6eb,0x88888075c3900f05c088d65c391e0c65,0x39875c0775c88974d74d675c41d03900,0x74d29765c29284cea3df74d16f2af06d,0xea74d888a75c74d975c3a41c3075c74d,0x65c29015c74dea74d29f75c29e75c74d,0x74d2971da41c71dea29175c74d74d29a,0xb41d41d8385c29285c2974dea8085ce9,0xd41ddc3c3af41d39785c0685c89585c7,0xc6b41c6275cfdd9941d9941dfdd20d41,0x5c99c85c41db85c7b41d88885cfdd085,0xcfddfdd99865c99384c20d4dffdd99d8,0xdd20d6b975ce941d996b41c620d99375,0xd5dfc41c5afc6de97e0f85c99e85c99f,0x75ce90002d002d000c41c10dc41c0010,0xf0fde91e394a2e3900c41c10d4b4b6ba,0x75ce9393903939000e3900390d3c396a,0x5c1903d391989095c190039394b4b6bb,0x98395c19b65c19bdf0e19295c1951919,0xdda0d695c5b484ca84c19195c595c191,0x88795c0797912dc65c955c8893d41c38,0xa0d1903d391989c84c197ddd95c19888,0xb295cf95c198a0d19e95cd65c1961968,0x5ca55c8891e94d115c8a0dd84c8dd8b2,0x987a5c745cb0df9a0d888881a5c079e6,0xd94d6f9b0df9215ca0df9a0db0d584cf,0x9ca5cb0dba5cf989a5cf97901df65cb0,0x880b5c5919889fa5ca0dea5cb0dda5cf,0x84c5795c65f395c59845c2959dc4d085,0x9888883b5c075cb55c351d39a5c296b7,0x15c7b1be95c055c29eb5c2988889b5c2,0x97a175cc55c292971d51d71d51d29293,0xc19f9889a0d84c5c29881c5c298fb5c7,0xd155c99094c1cf69da0d07c5ca0d6c5,0xbfb5c275cd55c6e1d699a0d7b2a5cf9a,0x945c9999ec5ca0d8cc5ca0d99a0d8887,0x9996e1d6e1d99997b884c895c6ed495c,0xd5c9988fc5c99bb3b5c799a375ce55c9,0x7ed1953f64d089393908939889889392,0x5bbb4b5c7989007b3a5c190294c0995c,0x9791939089198a0d194d5c003d5c195b,0xc475c19051c0e194a5c19394ca95c0b7,0x9d5c198d5c197d5c1985d5cb919cb2c5,0x191a9b984ca45c1963f04d79b9b94a19,0xcb5b5c7919575cf55c1a191a415c255c,0xc0073fd4d7900395e0b9b93d5c196b4b,0x9002d151c0006b5bf95c00c95c9ed595,0x59539e955595635b9b9006b4bcb6b5c7,0x9633bd5c5ad5c6495fa5c675c03b7979,0x5cc9332b5c775c42e379793339393e94,0xd99c9fbabc9c920d2a0ec9649dd5c4cd,0x5c33b5c975cc9894cc9cd3c00dc9c9a3,0x9ad5c2a70d370d2970de939fd5c00ded,0xeadd3c5ddad3c83f07d0cd5c89895dd1,0x70d35830e5c21ded5c34b5c5dd29994c,0x9794c06b5ca75c29a94ced3c0dd5cb95,0x3f17db9b98a8a10d0bd5c52d8a81e5c2,0xea38a8fd5c38a8afd3c8abd3cb45c299,0x3e5cc9637b5cc75c6b443c932937a833,0xb5cd75c5c97a55955c95c959c934e5c4,0xea55c9c97e5c5952936e5c55e5c5c958,0x93ae5c5570d9e5c399b5c58e5c7a5595,0xb5ce75c829337e5cc97a833be5cea33c,0x295ee5c5c9c9529359de5c4ce5cc933d,0x29835295290f5c85fe5c55eb5c29550e,0xd00dc9c9355c2ec92f5c51f5c00dc97b,0xc9c94f5c00d3f5c6fb5c085cf25cc900,0xd00dc99e5cc9c96f5cc95f5c00dc9a3d,0xac900d0c5c00d185c065ca3d0f5cc900,0x2970d2970d88f5c00d00d7f5ca3d6c97,0xce5c5ddea5dd0b3e5c70d2929370d70d,0x70d7a29291c5c5dd29515c5ddea5dd29,0x2929bf5cc983af5c1b21d21d2b3f5ce9,0x285c1e29615c5b29de5c8a7a50e2970d,0x9df5c29cf5c295b298f5c0294c5c298a,0xc290e8aae5c290b4e5c8a5b2929ef5c2,0x658a8aaf5c293b4f5c0ca7a290e8a455,0x6555c5c485c65595685790e3c55939e9,0x6c5cf94a66799a65a0e3cf9006c5ff5c,0xc165c2a66555c66c9b94cc92aa3f665a,0x49e96493588106c2a661f5c3b79f9585,0x5c685c4966491e3c49796c5c49f93939,0xf5c2a60e2ae939506c49406c62f5c07c,0x2a2a2e3c013c2a0406c89106c192a2af,0x49660606c81d3f5c68c5c992a2c0c20d,0x9952d0ac5c885c9952dba01b206c5a2a,0x52db9306cba52d52d052d006cba8706c,0x92aba606c4f5c61eba655c993e3c113c,0xbc5ca85cc94cc9666c94b5a5e3c49f9c,0xdc5c0b6665a5e3cf9a06c49906cc9649,0x9669af9b85c265c2ac9d94cc92a5e65a,0x49f9e06c20d492ac94988b06c2a5f5cc,0xf06c6f5c649ec5cc85c6e3c2e65adc5c,0x6c82d2a99682d82d2a82d2a2a016c49,0x4c20d7e3c2c0c2af06c2ab06c2c0c2a9,0x81d7f5ced5ce92a62a99fc5c2c0c99e9,0xcfb5a0e9982d2a99c999649116c9981d,0x92d5c99bae85c1e99f94c8e3c992bc06,0xa9999316c99216c9952d99ba998f5c09,0xcbac45c99bad06cba52d9952da06cbab,0xde0baba116c999f5cfd5c0cb699ba9e3,0x90251c10d251c10dae3c251cc3f4adcb,0x3e9e93362e311d11d9babaf5c0e5c00e,0x9db0ce3c3549040c9330040379416c43,0x490649bf5c006497979f94939e9e9004,0x9616c62d516c1e089d52dfe3c0add2e0,0xd716cd3f1e062d0216cdd5c1e5c362db,0x6c8bdf5c0b9b9f1df1d1e0f1d00f3c89,0xe90001e40d1f3c40d99d5adbe0f1d050,0xc3095cf9d919eb40d40d9b8bef5c2e5c,0x5cf98916c1919816c19f9d4b19195195,0x6c6a4495c59f816ce1d395c5951d6929,0x95c32fb2a9d695c80db16c595c170ca1,0x5a4c69c16c29a895c1b0c4a4c816c7a7,0x95caaa16c0b95c36a4c916c069b9a95c,0x31cb950e16c7506baa1a4c790d16c2c,0x2197a4c197031c8b772b90cb0031c7a9,0x6c51d8026c0e19f16c4b19191d95c6da,0xca9d69f95c3b0c126c6a49e95c2b0cf1,0xcd92a5cf9d91a5c4b0cf16c0a5c59b16,0x5b0c126c5a5cf9026c094a5c09b0d226,0x7e4c9b2bdb79694ae99b097a5cd96a5c,0xc2697b2426c559326c69695598a5c559,0xd4b0c329aa5ce2d4b0c715ce2d7b29a5,0xc1ed98626ce2d4b0c526cd917ae2d1e2,0x26c9b099b2b09490b62aba5c498b1326,0xc2b09797904ae9d9d9269826c5b49f95,0x9926c49f9d9626c5b49f9da5c49f9815,0x26c0b91ad5b0cb0d915c7909b0da26cd,0xb90cb0ea5c1adb0d1ad7426cb90b0d8b,0xd569fa5c36915926c1ad5b0c8726cd9,0x94ae91b5c559692b692b1e6900b5c598,0x327979239e26c69559d26c7b27957905,0x6c185036c0f26c579000cb0018522b5c,0x36c70d2697b23b5c30daa4c1aed0bd2,0x18136c26b5cca7d7de26c7555b5cba4c,0x598336cab5c3336c51d8b5c36917b5c3,0xa52559359cb5c559691691536c55bb5c,0x5c3536c7a7a251d736c69559636c7b27,0xdb]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_3 : List (List Nat) := decSt W_tab 334 [0x1008c214f41f24d,0xc49ce1d9e66d,0x18b4ae18ab4a7f,0x12efa8b25d23,0x18b4ae18ab4a8d,0x12ef94b06a6d,0x18b4ae18ab4a7c,0xb7d03bb053c,0x18b4ae18ab4420,0x12ef94b0641c,0x18b4ae18ab441a,0x18b493fe224535,0xefd1addf85564,0x18b4ae18ad0106,0x18b4ae18ad0122,0x12ef94b22102,0x18b4ae18ad0100,0x18b4ae18ad00ed,0x12ef94b220cd,0x18b4ae18ad00dc,0xb7d03bcbb9c,0x18b4ae18ab4437,0x12efa8ad3b9c,0x18b493fe2257a9,0x12ef94b06417,0x18b493fe22584b,0x12ef95a2193c,0x12ef8e089626,0x12f273cc440a,0x18b4ae18ab704e,0x18b4ae18d5d0c8,0x12efa8ad3b56,0xb7d03bafed3,0xefd1ade322c4a,0xefd1b157c0b76,0xb7cfd131a92,0x12f2d9f333d4,0x18b4946449474e,0xb634f59020e,0x18b493fe22b942,0xb62e9327402,0x12f273cc65da,0x18b493fe227954,0xb62e9323414,0x10084948fc19a48,0x12f09cfd8258,0xc4a2972be2ad,0xc4a2995f511c,0x12f2760d3e36,0x18b494006351b0,0xb62eb730c70,0x18b8531465644a,0xf21ff751f0a,0x12ef94b06a79,0x18b493fe5c2290,0x18b49435a5fb37,0x18b48b4f18439e,0x12ef8e088100,0x18b493fe2242aa,0xedb0c3f5049fc,0xedb0c3f387413,0xb62e93a7eeb,0xb62e96bdd50,0xedb54ad136848,0xb5a3a27fe5e,0xedb0c3f387418,0x2d21ab80862fd,0x12f273d513bc,0x18b493fe2b2736,0xb62e93ae1f6,0x12f2d9f33a5a,0x18b49464494dd4,0xb634f590894,0x4e35a9e31fd7d,0x18b493fe2b3c16,0xb62e93af6d6,0xc4a2972be187,0x12f273d4e8ae,0x18b493fe2afc28,0xb62e93ab6e8,0xc4a2972c81d7,0xe83837457,0x12f09cfd825d,0xc4a2972be933,0xc4a2995f57a2,0xc49ccdd7fb7c,0x12ef94b06a77,0x12ef94b06a80,0x12f273d4b47e,0x18b493fe2ac7f8,0xb62e93a82b8,0x12ef94baa3ab,0x12ef94baa3b4,0xe85c08356,0x12ef94baa390,0x8ba392730,0x12f273d4b862,0xb99533c02,0x18b493fe429a14,0x18b49435a601bc,0x12ef94daf0ad,0x12ef8e110286,0xe837dc06c,0x12ef94b06a7e,0xb62e93a7f72,0xb62e95254d4,0xb62e93a7f5e,0xb6320b5bc7c,0x8b38f8626,0xb62e93a7ef0,0x12f273cc648c,0x18b493fe227806,0xb62e93232c6,0x18b493fe226474,0xb62e9321f34,0x12f273cc5cb8,0x18b493fe227032,0xb62e9322af2,0x18b8531468cbd2,0xf21ff788692,0x18b493fe224541,0x18b49435a7b81c,0x12ef94daf1fd,0x18b48b4f1bab26,0x12ef8e08839c,0x18b493fe224546,0xedb0c3f3bdb9b,0xb6320b772dc,0xb5a3a2b65e6,0xedb0c3f3bdba0,0x12f27610d8a0,0x18b4940066ec1a,0xb62eb76a6da,0x2c2fba2d400cd,0x18b4940066d888,0xb62eb769348,0x12f27610d0cc,0x18b4940066e446,0xb62eb769f06,0x12f27610a9a2,0xb9b8f2d42,0x12ef94b220d9,0x18b4944bdd194c,0x12ef904cf3c6,0xe837f76cc,0x12ef94b220de,0xb62eb76706b,0xb62eb76702b,0xb6336ecd40c,0x8b5cb7766,0xb62eb767030,0x12f273cc35ab,0x18b8535fdf2be6,0x12f274060890,0x18b89b8240574e,0x12f2ab4fe7bc,0x12e9c4cab2f2,0xe7f0e6746,0xf21ff7d9a27,0xf224aeee6a6,0xf21ff7d9a9a,0xf6a6d50120e,0x2ea493692,0x12ef950fb564,0xe83831ce8,0x18b49435a6278e,0x12ef8e425a82,0x18b8535fdf4f20,0x18b493fe226c48,0x12f273cc58c8,0x12ef94b063f7,0xe85b643b7,0x12efc58c39ae,0x18b493fe227bf0,0x18b493feb9bb26,0x18b49435a5fb63,0x12ef94b06403,0x12efc58c869c,0x12ef94b0d7f0,0x12ef95911394,0xb63658e633e,0x8ba8e3a56,0xb62e96bd6e7,0x8b3870dd7,0xedb54ad4d41ca,0xb5a85a1c5fa,0xb5a85a23a10,0x8b3877768,0xedb0c8ab266a0,0xf224aef09e0,0xb62e9322708,0xb994adc68,0xb62e9f76b92,0x8ba2f7ece,0xba2a802f162,0xedb54ad13a1b0,0xb62e93236b0,0xedc4848cc3e36,0xba2a8675a4e,0x8b3eb6c3e,0xedb54adaae0e6,0xb62e9c975e6,0xedb54ad1395f2,0xb5b5ad56afa,0xd01418036f2,0xb62eb63b16a,0xb640e5745de]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_3 : LevelNA s16_T 7 s16_d_7_3 := levelStepA_fast (nl := 1483) (nx := s16_x_6) (decHints s16_P 3322 [0x36c85eb5c5296b0c295126b0c293836c,0xc36cfb5c30d526c11b36c55a36c6b0c9,0xc5c00d7b0c30d7b0c30da3d1b636c11,0x298e36c00dd36c7b0c9acb00d00d7b0c,0x5b29246c370d298046c17b22c5c8b0c5,0xcd36c197a8a8a8b0c3c5c8a8b0ca36c5,0x58a446c5299b0cfbca295346c8a8a8b0,0xa4c5c5bfbca9b0cca29726c7736c7529,0xe9d9d92695c5c651ab8a8a9b0ce36c07,0xc49f9d9b36c5b49f96c5c49f9d94a8d9,0x9c5cfb9b0909d97c5c6d97979d939546,0x1dbc5c6ca4c1d9ac5cfa826ca9a9546c,0xf9dc5c49f980d66d9d91d9cc5cf980de,0x5c609db09d9e1d646c49f9c36cd95b49,0xa946c1846c09d90d5cab0c5a99746cec,0xb0c1d5cbaab0cda4c5aba99a46c682d2,0x9fb995ab46cbabaab0cd36c199ababaa,0x2b7c9da9646c5a995aba8c46c99bb0c9,0xcbababb0ce36c09a2d5cba99fabb0cfb,0x16c1939089894a8894d5c595db792e46,0xb9f46c089196bf36c0e89226c2aea4cc,0x7904ae9256cdb69095d5cfa4c8056c19,0x955f559846c69695596d5c559697b279,0x49f95a5b49d94ae9e9d9269d97d5c2a1,0xd9d5c1919f1d49f9d9d9046c49f98d5c,0xc89191a190b4c8919019192a19056ce0,0xb90e19156cb9199d5c19eb40d196b146,0x350b7969892b9196b246c019e0d1b4c,0xd16c19889089893988906a0b790989d9,0x751b400089196b346c0e89a26c2a2a4c,0x6c06a356cb972d07555f0c46c51e0cb0,0xf890892e0c41cc41c006a456cb9a90b2,0xe5cb40d40d7b446c890c26cc0de16c75,0x656c6912556c351c54952351c53a8894,0xcb97cb07a977756c7b4c07451c077c4c,0x978856c0eb071952556c451ca9772bd5,0x91e4a56c44798a8b77b928a77cb07a9b,0x56c2969b56c5b3a44250d45439394894,0xa6b707a907d56c6929693c0c8b78b6ac,0x921ce56c22b56c8b7702dd5c7b9b9776,0x18550f56c502791e04ae99b2bdb79697,0x125af56cf26c62a1e3b119909066c3b1,0xeb1abb560d55a3b2e579559999166c3b,0xe3a5a4900d3a00d00d5a51a1a166c528,0x66c24d5124d3a8c4c3a24d166c3a81d0,0xc0c4c7b1d79c4c2b7466c1366c521c12,0xfd5c7af3c7b1dba7fa777a97666c7566,0xdde4cac4c1ab56c766c4554266cb1d81,0x11d1a556c91d1e8ab988866c1c4c1a42,0xb66c691696942d266c7542d42de3f6ad,0x29559366c025595957297b2695693698,0xd269f13c7b2a9aa921ce66c290d66c2,0x2970d6b29cc4c0d56cd66c292c4c0ca7,0xc023ce4d000bc56c8919656c2a30e70d,0xd2697b2ca1b466c3290b3b6c4c33dbf3,0x76c3c0c076c29f66c77ec4ccf3c0b970,0x2972975b0e298376c29705d29276c701,0x707676c70866c29566c0690e29576c29,0xa9966c8b77021e5c78876c77776c291e,0xe5cd76c29c76c0b76c7a76c123c7b4c7,0xb756cc0d81b276c294c4cf66c3c4c02,0xe76c02b666c70dca33def3cf3f2fd40d,0x6c1e3293e1222ff3cb9295c4c2e5c729,0x5086c421d1e452929086c31095f76c23,0xc78b729788286c2186c5b3a4425b3a3b,0x1e5186c8b7a9724e5c7778a7ca788586,0x6c69169886c351c53b52351c53b50e3b,0x6e5c8a7ca7778b86c7a86c451c297798,0x52983125581e351111e2886c451c7772,0xb77728a8a7ca7778e86c7aa297d86c52,0x3a44196c4452929096c31232911228a8,0x269296c5b3a44250d096c53a21d21d44,0x7caca1e7496c6976905daa298aca396c,0x55690e595111296c8b7772de5c78a8a7,0x6c551c592959ee5c29be169295bb1169,0x51697b2696c29596c5551cbb11091583,0x96c55651c796c8527a651cfe5c529329,0x36c30da3d751c751c0f5c1118996c118,0x3a096c2e5366c8b96c751c1200d796c9,0x925d96c851cb96c5250e851c5596c53a,0x229896c1e29696c2972729e96c292912,0xd1129b36c329100d1229d96c29c96c0,0xc00d951c109cb00d951c1f5c00d951c0,0xf5c535c115b36c33a51c291535c12f96,0x400d00d3a3b580a6ca51c109c7da51c2,0x24d5a124d635c3a24d1e3a0a6c3a24d5,0x6c772bb1d735c771a6c83a6c11292a6c,0xb1da914f5c8ed7b1d1e7f96c7297785a,0x5c00d951c1117a6cc36c30da3d112a6c,0xca3d118a6c00d951c09100d00d951c5f,0x13a6ca51c6f5c11100dc36c30d30da51,0x3a24d3a3a3e00d3a3a00d89a6ca51c09,0x3a7a3a100d0e24db96c3a24d3a3a9a6c,0x6ca3dda6cdb4c11835c8ba6c24d24d9a,0xc1eb1d8f5cc96c77aa6c00dfa6c30dea,0x2b6cb1d1b6c773bba6cb1da9298ede36,0xb1d8ed7b1d778a6c7b1d778ed3b6cb1d,0xa5ca6c8edb1db1da97ca81b1db1d9f5c,0x5c9b296c0e8b21d6b6c42d84b6c3b548,0x887b6c8a8a42dba6cb9291e42d935cb1,0x8a7a8a1e42d5b186c4e8a42dbb6c42d8,0x5d72929cb6c2942d42d8b2a6cb98aca,0xd29eb6c2977b2386cc7d72929db6c29,0xc7d4b6cc7d13a6c0c7dbf5c175fb6c37,0x15c29496c33d29db6c29cb6cfbca0e29,0xd2970d2970d296bda6c02929446c29d,0xce96c29396c33d2b3b486c370d2970d7,0x4a6ce970d71d2929346c29c15c33d6f4,0x529370d29290c6c17b2ca296b6c33d8b,0x98a729777295b29fa6c07a1e295b298a,0x82c6c05d1c6c77297b6c297027292972,0x9cf5c8a6c6cca5c6c294c6cb86c7a86c,0xa72977c6c7778b6c05d1b6c921c3c0c6,0xc7686c8c6c7299b6c297017292972978,0xa6c0c7ddf5c8abc6ccaac6c299c6cb86,0x3def5c29dc6c29cc6c29ab6cc7d1a6c5,0x4c33d1b3b786c33d298c6c2981c6c4b3,0xc7bb6c33dab6a6c0ca70dfbca4b33d8f,0x290e5b29293c6c29ef5c2929fc6c7ec6,0x9b51c5553b58894555795b293b6c00e,0xc51c0d4c0fc4c1d6c1100d6cb51c4955,0xa97709006c7a9b9004ccb0a972d6c770,0xc0bad51c206c0546c19195a00d6cc51c,0x6cbad51cbaa904fcb0b9ba7004c883d6,0x89494945494979bad51ca9f96cb90930,0x6ce51c490a6c2b09e51c4b5a49393949,0x4c8d6c09a909a9f51c996a7d6c09096d,0x9506c523cb9546c6a6af51c002b7fc,0x1a6d6c9d6c4b5a5a496d6cf51ca91a6c,0xd6c1ebab98ad6c91d91d1ac2db35c91d,0xc2d2a6ca95ac2d91d9af91d11d1a91d0,0xc0d90d9a9061ca98b0cd6c0709b09090,0x9093a6c0f92b09d95b49682dfbd91dd6,0x2e2ae999c0d08d6ccd6c2a2a0faa949f,0xa75d2a1d4c723c2a07d6c89192a1d6c6,0xa9a90ba19fb9b09090fa9d6c4a6c6992,0x92e6c71e6c0a9a90e6ca90fd6c77ed6c,0x6c061ca95a6c0d9706cba4e6cfa3e6c9,0x6c0e6c99fd6cc0d0806c5e6c99c0d0ad,0x6a6c2afa75dc0dbafc0d40d4d6cc0d2d,0x93a0e4b5aba5d6c806c6e6ca9a90bd6c,0x97e6cb51c3b52b09b51c3d4c60d5a3a4,0xc7999e6c7799c51c4d4c72d4c8e6c11d,0x9d9d97e6cc51c7a9709a06ca9a97104,0xa997a6c05a0b5a62a99995a1ae6c5d4c,0x99bad51cc06c99646c8be6c5abb5a995,0xa09d06cbad51c0ea9fb2b7104c88de6c,0xd81d81d49493a0e4b5abad51c8a6ca9b,0xb090f6ce51c9a6c492b09e51c60d5a60,0x2b72d4c2f6c099909a9f51ca9fa1f6c9,0x1caa6ca9a909016ca9ba646cfafaf51c,0xd5f6cc2d4f6c3a3f6c5a49ba5a0f6cf5,0x6cb9a91ec2dee4c6d4c91d0f6c0eba81,0xac2d9f6cc2d87f6c91d6f6cbabac2dba,0x9baa9ba9abac2dc2dbbc2d91d7e6c4eb,0x175a9962a090999d9c2dc2dca6c266cb,0xaf6c99993f6c99366c01c46c0e2b72b8,0x9af6c992a99fb0e99490cc21cbf6c2b7,0xf6cda6c09999d46c998d4c992f6c75d9,0xbe6c2a8e6c682d9982d82d2a82d0e2a4,0x62a99b46c990b7d4c75d404c2a1f6c2a,0x3b19909d9fb995f6c75dea6c466ce92a,0xa6c09a1e99ad4c504cce6c5a99682d2a,0xb6c0d9a99999a9a9ba0e2b79999ba99f,0xf6c992b72b7ba0e99a9a999996f6c990,0x6c2b7a977df6c7997f6c99566c01e99c,0x9c0d998f6c490c7701216c78ff6c77ef,0xc75d998cf6c99c0d9975d316c99107c9,0xfa82d99fb9975d704cc0dee6cc0d9e6,0x99316c992b799a9999f6c75d2b6c666c,0x4955579ba993b6c00e99804cfe6cba1e,0xc0e1a3f6c5851a1a125c1e545889207c,0x8989445a2e41b479590c72d1a1ab9307,0x1a0c66f1a1a407c1a62d5b3a442ab548,0x494b6c01a0c5a49889890e49450e4979,0xc1a307c1a198911d1a1a40df1d1a0c49,0x94f6c5b6c01a1a225c1acd4c1a40d407,0xeeb1a025c1a0bbd4ccdd8ad3e8986e8,0x1a1a55fb911d1a5f6c9d6c6b6c766ce9,0x51a55f807c0e1a707c1a55f1a1a8507c,0x62d62db962db90b707c1a1a7f6c866c8,0xb56c966c0411db07c1aa07c1bf91d14f,0x1a91d1e1a8c07c1a1a161cb9590c8f6c,0xf1db9e07c91d1a1a91d9b6c05a1a161c,0xb6c04911d117c1a017c1bff07cfaff1d,0x17c1a217c1a40d40d1a1a0c6d6cad6ca,0xa533c9ad1e40de07c1a8807c1a40d1a3,0xdb699f6cbd6cbb6ca66c011deb1a11d1,0xd979494ae9e900325c0d95b490002b69,0x5b493e856900db6904901d9b66c00209,0x33c00207c500066cd9c66c696e0325c0,0x24f2a0edf733c3000517c02a9a9417c6,0xaf6cc56cd66c363d0edf89717c19617c,0xa072d04193b40aafd4c0a7617c0a07b,0xa3717cdb0a517c120a4db0a356cc70c,0xbf6ce66c917cc70c1e0a77fd4c0a817c,0x33416c431122279694ae95b41bb2bb0a,0x331e14e24193a17c3112262d43124419,0xc24fb17c2bf000c70c0a331122a56c43,0x407c7d6ccd6cdb6c00c0d89190c0d0e4,0xa904919490261c1e4c0a905b417ca900,0x9694ae90069097c17cd9d90456c361c0,0xd9261c559dd6c69159576969db7b2097,0x69049d9d90eb6c0d989490d900d9c17c,0xb6c19e0d49d979094ae9e94907919fb2,0x79494ae9e900490269d9f1d49194949f,0x9261cddddb1c7e0490d9d90c6c007909,0x7ced6c376c00b9d17c1e0c20cbf4c00a,0x7c000c20c414c00dddf17c8e0507c0e1,0x70607cc20c008127c1b176c2e0c20c02,0x4cc33cbadde0707c07697208327c7000,0xccf6cfd6c1b276c1e0bc0ccf4cbc0c51,0xe33c1e0627c07a9a9527cd33c807cbc0,0xabdf6cd56c676c0040d88727c4bfc0d,0xc77614c77ee0a07c7770278a27c1e71e,0x7a27c0b07ccc0cef6c7776c700e90cc0,0xb777d27c27b27c0a1e73b727c70a516c,0xdfcb008e27ca90b962d0a3b327c62d08,0xcff6c876c037c262d616c62d0a62d77c,0xa927c0a627c77427c0a214c0a62dc70,0x337c20a8b770a77aa237c0a137c77cdf,0x97814c00a9a96e0c70c0a007c7976c78,0x9a98e0c07c0a977090b98537c71e0a9a,0xa9a9937c7091e0a9a90078737c000a,0x6c0040db37c4bfa37c34f1e0d07cdc0c,0x7527ca908c37c443c0e07c8d6c0e6c8c,0x14cf33c343cb9914ccb000f17ca9a37c,0xbc37cf07c261c1e6ca76ce37c69716ca,0xc6c0ec0c147c00bd37c543c000047c01,0xec0cb14c043cc0d8e0017c247c2e6c09,0xc3e6cc0d00ac6cb76ce90ec0cc0d2e0,0x43c7914cf1db37ca90f1d147c0117cec,0x447cbc6c49f1df1dcb00347c0b9c14c6,0xd461cd43c7e0247ccb0a9f1d361c4e6c,0xfb107c847cd76ce9040d88547cf43cc0,0xc6ce9040da47c561cf43c947ce43c4e0,0x62d71e07a962d7074e0317cb47c5e6cd,0xe0f1d07c47c5bf1e062d077720b9c70c,0xf1d0d47c6e6cfc6c00b9f1d1]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7 : List (List Nat) := ((s16_d_7_0 ++ s16_d_7_1) ++ (s16_d_7_2 ++ s16_d_7_3))
theorem s16_l_7 : LevelNA s16_T 7 s16_d_7 := (LevelNA_append (LevelNA_append s16_l_7_0 s16_l_7_1) (LevelNA_append s16_l_7_2 s16_l_7_3))
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 927 = s16_d_7.length := by decide +kernel
def s16_d_8_0 : List (List Nat) := decSt W_tab 334 [0x1ef4879f68e78,0x12ef94c16990,0x18b493fe224d0a,0x18b493fe224684,0x12ef9d928ac8,0x18b4ae18ab4408,0x12ef94b0808b,0x12f273cc453c,0x18b493fe2258b6,0xb62e9321376,0x18b4941455e977,0x18b4941455e972,0x12ef94c16834,0x12ef94c19ef8,0x12ef94c17fa8,0x8f1b72a7cc936c,0x12efa47452d0,0xe83b5e4d0,0x18b4941471245c,0x12f28a1b10dc,0x12ef94cb9ec4,0xe85d17e84,0x18b4941472d820,0xb62ff8292e0,0x12ef94cd5288,0x8ba4bd628,0x383c7f12ff418,0x12ef9da38f0c,0x18b4ae18bc484c,0x12ef94c16831,0x12ef94c16981,0x12ef94b0640c,0x12f289ffd5f4,0x18b4941455e96e,0xb62ff65a42e,0x18b493fe224d5a,0x18b49437de84f7,0x12ef94dca46c,0x18b493fe224d0b,0x12ef94b063e9,0x16d0e2c642dfe5f,0x117cd8bcc0498,0x18b493fe22467b,0xd91705e68c5edf,0x12f27411f2ef,0x18b493fe3f2c0f,0x8f1b72a7bb8f1f,0xe8e986a7f,0x18b493fe224d18,0x12ef94b063f6,0x18b493fe224cf9,0x12ef94b074cd,0x18b493fe224cfb,0x12ef94b22893,0x18b493fe224cf8,0xb62e93207b8,0x18b493fe2246d5,0x18b49442f9358a,0x12ef94e52740,0x18b493fe224685,0xd91705e68c5eda,0xa65ea36f2dfa,0xa6646cc31a60,0x18b493fe68066a,0x18b493fe3f2c0a,0xb62e94ee6ca,0x8f1b72a7bb8f1a,0x12ef9d928aba,0x18b4ae18ab43fa,0xb7d03bafeba,0x18b493fe224681,0x12ef94b063e5,0x18b493fe224673,0x12ef94b06e47,0x18b493fe224675,0x12ef94b2220d,0x12f273cc32f8,0x18b493fe224672,0xb62e9320132,0xa6646cc9e968,0xd91705fa8e5048,0xd91706aa00d010,0x12f05824d510,0xa6646cc31a5d,0xa6646cc31bad,0xa6646ef68a1c,0xa65ea36f2df6,0x12ef94b0647a,0x12ef95668570,0x2776038ce0df8,0x12ef94b09955,0x18b493fe680666,0xb62e977c126,0x12ef951b9fc0,0x6dafdd3ebcb4,0x12ef9d92a0e0,0x18b4ae18ab5a20,0x12ef94b07a05,0x12f273e9188c,0x18b493fe3f2c06,0xb62e94ee6c6,0x8f1b72a7bb8f54]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_0 : LevelNA s16_T 8 s16_d_8_0 := levelStepA_fast (nl := 927) (nx := s16_x_7) (decHints s16_P 4268 [0x92e6068ebb21661c0135d0123d660909,0x1e034da9d66090945d1790c5d0004a6e,0x9565d1e6a4d63e2626255d1e2665e09,0x17979113179791091098896d5661e209,0x953d5bb111212f5d69669e5d1690923d,0x115131661c69109109b4d5bb1169155,0x959511255d1256966696918d1690935d,0xd6066679791e6eb6e9654d5bb1169155,0x665f3d2ad828d2a4e6c95553d5c956a4,0xd80dfb1909889848d2ad5b6d2a66a6d5,0xd0c62a80d09526980d65d080d79198c6,0xd4b80dd6d80d2ad57d0cf3d2ad7d0c67,0x1117a11131e1212121122111c4d2ade6,0xe1bb25d6d861c3861c3a6d861c3e145d,0x52ad2ad55a5552ad57958864d5861c31,0xf560d96d60d34d60d60d53926f8952ad,0x5a64d560d50950e4b60d5a26f5a3b526,0xa9bb26986fa94ad09090807d26f4b60d,0x944d001ea9b9a9cb859a1c65ad2a7a1c,0x3da904da9eedc4d1e83d48da9a9754da,0xed58d83d6ad83da9a97896fa90a907d8,0xea97b4d783da9d5da9b90ea96aa90a9e,0x83d83da9a9d4d7a9a909a983d06d83d1,0xfd321e17ad22124e4d6310909117deed,0x168d432124439ad43288ad27927d4222,0xd321e12227ad2355d124e4d663310909,0x8bad321285fd334fd2816d2283fd22aa,0x1c1d36d131c1d37dd9d3d9d14d096fd1,0xd9d3cadd9d02885d2898d27fd38847d1,0x1dd9d3b6f2fad18eadc1d857dd9d3d9d,0x1791116162e09136d1e1660e09880bdc,0x988fdd0d466110909114d0d1e6d0d611,0x7d1e666d64e16164e091847d1e1661e0,0xd9188d0909883bdadf6611090911adf6,0x25dd9118c6f11ed1c49160610ebb2c8d,0xfd2e2626d94bd49610915b49666fb212,0x2288bd1e286bd221e35bd31161161627,0x2aad22fde9e92688d8d4223316224afd,0x9e9e976d677d2898e6f2ee906db6e9e9,0x65bd343e10910998d22bb212bfd087d8,0x24124dfd33f6f4328cfd2e26bd324e8d,0xd3224ffd37f1c35e12a8d2e2122efd43,0x218ebd332210f4112233322800f1e27b,0xd41131d0d479123fd2227d423bb21b4,0xf2b15d190497d194a3e9e909d19491d,0xd327f417f150f2d0d440f1915d319333,0xd1c13119d1278d23227d21837fd0d415,0x5d38870f10cd215d315d8fbd360f15de,0x333e1091bb2885d209d9d85d212857f1,0x212c1e3112c1e25bcfd228bd324e8d66,0x42cd3335e12e246d21228a0f3290f124,0x322867f11223b0f3225bf8d1e29bd322,0xc09122816d28ad23bb2f0d16d213cd43,0x7f4a4ae3d3e9e3d8c6f11da13125db12,0xc0fe3de3d33e3de3d397fe3d79da97d8,0x226d21885cddae3d388a7f14cd2dada8,0x3dda822ce3d3e3dda131722c123b1c23,0x4e1204e229ddae3d3889cd1a7d238cde,0x31122792e7f2d7f2004a2e92e921e303,0x4963fb4fd39ad43f2d6a4d62200bcd43,0xdf6f4393e9e95bdf2d4966d6d0d4d0d6,0xfd0d8f7ff2d03ab4b4b112c79330fd0,0xd65d8ecdd0d4f0ff2ddcd3ccd618f34e,0x89cb67dd0d9b09b32c098fb5fd2e4d80,0x212c7940f19dfd228f297d19e8d39cbd,0xfd0d45f0ce0fd0d5f0c65f0c6f2d08ab,0x25e14e2bb1e2bb231fd0d38f5f0c8811,0x1f1e318f3228b4cd1e27b50f1e277d32,0x8f0e0911e0910988242c4332211bb241,0x7f116676d6161fad1116609642c09094,0x1e109094921f1e6ccd6118ba7f1e17b1,0x9791e24a4a22e92122bb2288742c4966,0x32c1e3dcd35e12b6f3e2122a42c01e27,0xd0d1b4d0d4944488b42c4331122bb24f,0xad4f6d60d96d60dd0d4d0dd0d4d0d479,0x39487d89d8df6d493bd60d4960d40bdb,0x742c49242c40940ef6dbcd48b8b4ba0f,0x352cd9252cbb2288868ff6df6db42c4,0xa6fa944d498f671ff2d88f2278f0452c,0xdb98b7bebdcb006b3b895da98fd781bd,0x2d2b3b342c61d31f1e92decd0078eb1c,0x92d062c78e52c088a8fa9a52c79b68f9,0xda9768d792da9d5da961d262c92d162c,0x8b7b5befd6b7bfd0bbd92d61db8da992,0x58f7942ca9442c70992d92d01f92db97,0x1f69669462c169362c13161f9b92d92d,0x62c169762c5bb11691559662c5bb1e18,0x3b62c8948962c4141279694862c4e9d4,0xd4e62c444e9dd62c4e9d4c62c7927d44,0xd911072c141e9d0911b41e5d1f62c4e9,0xd19d48d9e9e9272cf9d9172c1d9d0d11,0xe9d4d8fd0d9bd0d0d98372c79d915dd0,0x9df9872cd9772c1672c1d0d4d0de9df9,0x969862c6943d36989b72c18972cd0d4e,0x559a1f0e69559f8f559195698c72c695,0x9e4d694a4abdf59e9698182c2b69082c,0x9f2bbdf1980dd5195919fcd69569596,0xdf59881dd69782c6990d519bdf591959,0x9f27969448c72c69cb0481f82dd90d5b,0xf82c441b41b444389b61ce1f4b61c412,0x12d0020790039f044004f5d4f1f4b61c,0x8292c479012d0012d04a0e96e0090004,0x6930072c179db7990d69691e012d4008,0x2527ad7979696943d3698902f139f069,0x1992c55949d0e695559594dd5bb1139d,0x7921b4423369f4321139d22210fcd331,0x9f0e191962c1115d127d112b92c43124,0x193e179f19c61c4b191e1c92cae12112,0xd60172c1b8f0922f14090918e92cc61c,0xfb3dd61c1a2c1179791143d33e12100d,0x609b0942fb3dd61c1113a2cb3dd61c89,0x1de61c1a2c1126949100485a2c690b1f,0x1c88aa2c7988a2c1901d389e61c7a2c0,0x6b6bf8f4a43d43d6b5b662c852f01de6,0xd3d3b89fc9fd3d1b4dd862f43d9ad53d,0x38969179796988ab2cd3d88888882b2c,0x5594b2c5591956946959694696942269,0x9be959fb2c69094797a69f9f55992f69,0xb4697a7a5695969469069b2f42a2f5eb,0x919595b2c7af61c195b3a2c579f19593,0xc7a5f61c598c2f7adb79697a519f61c5,0x232146933117b27922232127979284c2,0x3212797a69f2f83169836b2c83127b1e,0x2c41dd6933071c69672c4117b2797b22,0x71c3071c3d9f7a071c7aba2c15113129,0x69186dd7a5071c303f17adb7927a57a0,0xc090911bc2c79791191892109109ac2c,0xd99f19a111a2d2e18bc1f62a772c1e62,0x11091881af9aa2d1c2f9aa2d8b2c9aa2,0x1a2d3b3b9ba1f60ea2d1fc2c119a1a2d,0x7910e9a0ea2d9a72f9aa2d9a149d9a11,0x2d2c069080d2c9a9aa2da2d03f14b92f,0x9797d2cdb0a36d2c8984d2c12693d2c4,0xb1b0b992cb9b9002b89b082ccb0972ca,0xb9b2d6b2b4c2c1eb91eb2de9fb90a7b4,0xb90e2cb9b2dfd2cb2d888889d2c08d2c,0x2db2d68db4d6ab2d0b2d9bf62ca9762c,0xb9b982fb9b2db9b912fb9b2db2d0eb9b,0x11f0d311b9b9b2db2d3b1b1b85bf9f79,0x95951116fd115696669691e2c16990d5,0x25df925d25d1e2c1692e2c5bb1169155,0x86e2c184e2c1d9d14d26914d69493e2c,0x88be2c25d25dae2c0816d9e2c58e2c30,0x2f125d091661c2f2c118d180f2c25d88,0x98d9e9f9d94f2c11d93f2c1d91125d10,0x6f2c25d09d9e3de3dabb12c79d95f2c4,0x9af2cd923f18f2c1497f2c25df925df9,0x693e2c69f0d3690ef2c188bf2c4925df,0x59593af559833f6937d90d569bdf5969,0x239d23214fcd1e3115af5594af0e6955,0x33112059d3128dd27dd06af22e302111,0x253f7b243f2232369d32121e13e25693,0xf9d131f9d33feb304e2c12263f833112,0x3ff9d0393f1873f20002303030002101,0x893f2c15e2c09113c1013c090910200a,0x151011131e136d117af121791966171c,0x1413c90d171c111b3f90d171c171c90d,0xa0dd6693d04f2c16e2c09e3d116d0909,0x3dadd0190d511f0d31e147d11c3f1215,0x3d126d11889d93d111813cf11cd3f1e9,0xde1f4d2e1211f11c2af0e93d17e2c11e,0x9e3ff11c93d93d3e18c13c93db13c93d,0xf13c32e01002690188d49b1f66cb09b0,0x398523ce90abae2c650004f088123c08,0x4dd58aaf0fb4fd579509f90d3af5723c,0xddaf063d003badd90d590dcaf0069d85,0xf090d5233c088cdd5e23c508eaf90d90,0x97990d90d196903d3932d897f2c80d0b,0xd3f633c106af81bf26957d797990d0b7,0x2d88733c851e32deaf90d0f0d32d306b,0x7990d90d532d32d5be2c5ddd90da33c3,0x55d33c2c33c532d5dad5fd57990d5579,0xd32d32d63d32d590df33c1e33c32d32d,0x3c32d32d883bf5043c55d23c90d32d90,0xc7b22696983643c069691006990d5844,0x9559595eb73f69ead569fdf596969ce2,0x59b43c69094bf0943c69843c559743c6,0xb1c7b28e43c7969d43c5eb9be9e9c43c,0x13c5b3f59fdf1b2b8dd69569596956dd,0x57b733cfdf59fdffdf59e23cfdf2b3b8,0xb232120028854f5fdf59885bf69f0d69,0x83169833511e27b23215691e31102227,0xde2c1107b227b232753c120371c696bf,0xf1151317a51dd6971d3471c3471c699b,0xd257b2bf471c3471c471c3cdd471c8a,0x910984f691888bf5471c37bf15bf69f,0xa23f1ee2c09091e1bbf1abf102d53c11,0x3f11113d1d1d111fad1115ac1f66d1d2,0x1a4f109188894fd1d1db34fd1dd1dbbf,0xa13d19f4af661ed1d11663c1563c1d1d,0x3d8b24f2ed1dfafd1d93f11149d1d1d9,0x79588b4f13dd1dd1d7bf19b743cf0d11,0xf2c60d590d90d590d90d590d55590d5,0x2b59da5d50bdbad508d39a5da5d8959b,0x8bf554f5f0d51ea5d4b3b89da5da5d2b,0x63c00c63c120002208a63ca5da5d5b5b,0xe099d0001bdb92ddcb0cb0cf2ca9503d,0x4f002d21c2ba63c0cb4bedd0ddd671c2,0xe2c72d273c00173c63d073c0f63c102d,0x972dd1f5af02d6a671ccb00ab1f2ca92,0xf072d413ccb072d992ccb02bda6f54db,0x63c72d671c06b4b3b8bb843cf0d06a0b,0xe03600012d412d00069d0369f4303c9b,0x400fbfc9e4f3793373c012d1e0393e92,0x91e03eb30080df4f106af2fcd030012d,0x33321e101e20012d05f080cf79190088,0x7dd224221b423212044311e200023300,0x73c12d004a3e9001411a73c40913122b,0x4771c325f115f20019007919771c3033,0x321e3e4f322123e1ae2e73c012d4d73c,0x98e1222ed291ed433111e215f240cf22,0xf1e7d0ed6156f11e56ffbf56f93f3e10,0x2d44411b9d993ede7d56f56f11211125,0xb2b59d446f43a12d41b412d412d12d41,0x424394891e46fbcd460d3a6b3a46f3a2,0x77be0483c4383c1a46f46f3ed3a1ed,0xd72ed72000e73c7e0a90031c7007b92c,0x792224a2e9212bb1e200383c031c00b9,0x483c433111e2001e3033e1205e2022,0x6e9e9265e0979bb27af22d0d22660e09,0xd0d1e6d0d6228583c2279215dd0d224a,0x92c01d6609098783cd0d4662209bb224,0x4a6e92e6060909796ebb21983c0101c,0x1211e001d496609094ed179001d0001d,0x917a7a0e871c0e7a117a1e14ed1113ce,0x4965f0909018845f7a7a871c871c1e17,0x92c8fd783ca9791967ed896ed2b091cf,0xb91eb5db9a9a9b9b9001ea9cb07413ce,0xda9a9393ca90a979edb9b5da9a945fb9,0x97b5db8da9a935f0ea9b9b9b5d493cb5,0xd1ea95ed7794eb9a9a96aa90a9b912fb,0x4a6e967ebb2c3f1e2660e09b9b9b5db5,0xbb224c9d1e6d7d622e3de3d22792aed2,0x3e091101011a2c6609098875f4662209,0xd6661e02cf431c66090995f11e03e606,0xceb66e9603badd5a89fb3dc9066d66d7,0xa5fb3d3cf0002e6e93c6679791e6d93,0x67dc9d80d3a3c0b3d5a2a3c01e64cfc9,0xb7979b3dfb190903d3980d89d3f10dd,0xb3d06731c60080d84a3c80d097979b3d,0x3cb3d7a3c731c80d80d5cf05a731ca5f,0xdd4cfbdd95f3e17a7a1e171d3de1218a,0xa88b5f831cbddbdd1e1091831c5cf1eb,0x5ab3db3d0e5aca3c60db3dfb795ab3d5,0x3b89d3addf3bd60d5a75f60d60d5ab3d,0xeddf2cf0e60d5a08d3960d60d895a3a,0x108c5fddfddf60d5a60d5ab5f3a0b5a,0x9d95d993ca95a06d5f00a909090f7da9,0x96cf08a3c971c4e0b9b9a9a9cb0cb009,0xf00ded0a9a900a9f7da977cf0c5f0a9a,0xd6aa9cb00742fcb09fda9a985f0ea966,0x9bed70906a3a3c0a9a9cb0b9b91ea902,0x9b090495a2c609b09ced66f971c01ea,0xacf0883b3c08cf2e01001]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_1 : List (List Nat) := decSt W_tab 334 [0x12ef94b06414,0x6dafdd457448,0x8f1b72bbbd8088,0x8f1b732f3979e8,0x12f01c2e4ea8,0x8f1b72a7bb8f17,0x6dafdd3ea53d,0x6dafdd3ea68d,0x6dafdf7214fc,0x6daa13eab8d6,0x12ef94b06433,0x12eff202e510,0x12f0018ea918,0x3c8ad85b30e8,0x2e675aae34,0xe99bf0418,0x12ef9d928ab7,0xe8389a2ed,0x12ef9d928ab9,0xe8389a43d,0xe837db9ec,0x12ef9d928ab6,0x8c3110e56,0x18b4ae18ab4409,0x1944387c7a1a08,0x135dad88ca78,0x18b4ae18aba094,0x191aa3022a0868,0x133dce204fc8,0x18b4ae18ab43f7,0x12efa8b2554d,0x18b4ae18ab43f9,0x12efa8b2569d,0x18b4ae18ab4407,0x12ef94b063e7,0x18b4ae18ab43f6,0xb7d03bafeb6,0x12ef94feafbc,0x12ef94b06432,0x12ef94b06401,0x1008c213b4000d7,0xc4a2972be158,0x12ef94b21e23,0x12f273cc2f0e,0x18b493fe224288,0xb62e931fd48,0x12ef94b06aa8,0x12ef94feafc1,0x12ef94b06ab8,0x12ef94b06a87,0xc4a2972be15d,0x12ef94b06a5f,0xe8382dbb3,0xe85b64a22,0x12ef94b06a5c,0x8ba2eedfc,0x12ef94b06400,0x12ef94b063f1,0x12ef94b063fa,0x12f273cc31aa,0x18b493fe224524,0xb62e931ffe4,0x12ef94b220e6,0x12ef94b220d7,0x12ef94b220e0,0xe85b80082,0x12ef94b220bc,0x8ba30a45c,0x12f273cc358e,0xb994ab92e,0x12ef94b063f3,0x18b493fe5c1c0a,0x12ef94b0902e,0x18b49435a5fb36,0x12ef94daf0a8,0x12ef8e087fb2,0xe837db9e6,0x12ef94b063f8,0xb62e931fc17,0xb62e96bd6ca,0xb62e931fc8a,0xb6320b5b5f6,0x8b3870352,0xb62e931fc1c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_1 : LevelNA s16_T 8 s16_d_8_1 := levelStepA_fast (nl := 927) (nx := s16_x_7) (decHints s16_P 3470 [0xf0ddb7956a2c694a6ae9025d2f2c091,0x6a7b3c0011517b1016916910c8d1109,0xcf5661c0f5f1ab3c19b3c690bcf661c0,0x9606007b3c000497a2c01d00496dcf0c,0x8ecf790eb3c001d1e0390e92e06601d4,0xd9b090bcff13c1b1f1e001d4900fcf6,0x1d4c3c0806f7919008891e0686008,0x1e0094e060049d99b0908cf8a2c15a2c,0xc192496a2c19cb04980d0049490491df,0x80d01d494901d497949cb00023c499a2,0x907919a71c006aeb3c01d004a6ae900,0xc001d499c3c49a71c02df4986c3c0019,0x8af1ba2c129110012120149161109ac3,0xf0ad156c3c30ad0adecf112124be5f11,0xe2d10ad14df2921291e2d10ad1118816,0x6f3290ad290ad29290ad0c3c2995f11,0x290d3ce2d0ad295df10917a290b1df29,0xf3f199f667df1e097df4e092d3c296df,0x9092bd92df49490df5e6fcf6114b9cf1,0xe4901d499dfd98df994d3c49665df10,0xf121c1a4960d01d49794901d4901d01d,0x1a1a2cf60d60d4960dbcd494bacf1a04,0x21c1a4d3c493b16f09493949eb1a121c,0x2f004bda9096e0090008d3c497d3c1a1,0xb3df09000ac3c5e01ada91e0dcf01ad5,0x4a0e90f7d0022e07d3c1ad008dfa93,0x98e0a905b491e049a9f00d9a90900790,0xf390ee93c9008d3c49009dfd93bdc3c0,0x90c988939393639e9e938aaf3b9f3962,0xbd3c3939389d3c39397934a4a0e39e9e,0x9496ed3c0889393e9e9dd3cc9cd3c389,0x889eb60ee90caf89c9f0e39fd3c39e9e,0xe390e3c3979798894a3939e9e90e93c6,0xe3c08893939e9e94e3c682e3c891e3c0,0x9396e3c3900892b2c39390ee9f7f28d5,0x3c039390ee939eb6390088939390ee93,0x900889e9e98888e3c79894a394a8897e,0x71c39ce3c0daf393b2cb71c08f38d393,0x939ee3cb71cb71c39de3c03cfb71c39b,0xc393f3c0b71c39888fe3c394ac71c4a3,0xc008eaf6f3c09f5f3cbd3c0e0ff3d4f3,0x5b7e3c004a03d4a03d00a5f887f3c1e3,0xa3395e93204c563104c088ef3c0888ab,0xcd3c370d518f3a6d585304c379797a57,0x7a57a2e3cc9e4f3cdd57a3d9f7a6b2c5,0x4c70d404cc95af3c7a5b8e3c70decfc9,0xc70d8b04c0e7aa04c70d888604c7a550,0xa7abf3c7a5b9e3c70d0c3c4cf0e7a3e3,0x666214c68014c7a7af04c70d8d04c4a7,0xc9ac92accd2e6414c6796314c9a1e6e9,0x2afcf6669a9a1e64e3c666c914f5a8b2,0x4cfb5a514c2ad04cc95acf3c9a5bae3c,0x2f9add3c82d6a14c6914c9a682d68861,0x4c4a69adf3c9a5bbe3c82dfbffaf9a7,0xb6d0ee94a3ee98c14c9a9ab14c82d8b4,0x2a3cd71c89d71c0233c89ab2cd71cf0f,0xc008d894b4b8b504c4ae989ef3cd71c0,0x9791e0390e9e900024c060f14c000e14,0x3a3c00eb91e00bf0b9e9fb900ecd48d7,0x9b9004b4b8b604c00104c0b903f3c4e0,0xd3c001f06db9b900324c0224c0124c0b,0xc04b4b8b704c4a00eb95e3c0b982fb9e,0x624c19524c03d391989424c19b9b9e14,0x990d5e0d5f3c1919bdf195919724c195,0xbfc33c19624c19524ca24c0e198824c1,0xf3c8d41c3d41c3d41c28f80db24c17b1,0x41c8c24c0797912d12d47919d41c8896,0xb21e12533c22212d2e28f24c12de24cd,0x22412d79212d23334a2e92312d31122b,0xb32c334c198134c2212d433111e27979,0x961962a434c1980d03d391989e33c119,0x634c0e1980d19534cb3d7be0d7f3c191,0x4d4a3c19434c1980df33c28fab2b724c,0x7901d49791994d8898f3c01d0e94df99,0xdf994dd980d8b34c01da34c94d8834c0,0xdd901d49d9f9f4f633c2d98d34c4901,0x994d8d9e9f9f99f3c01dcb01dd95a3c8,0x4c09d97901d01d4901d79d901d4994df,0x4c80d88244cd901d4994df9144cd98f3,0x6d944c85844c79198644c7b219288954,0xbf57a7a2c24c21dd824c6951d51d11fd,0x551daf3c7a51d351d370df34c10cf7b2,0x2f44c51d51d88c44c7ab44c51da44c7a,0x6b834c1534c51d51d88254c7a7a8054c,0xa51d7a71d51d351d70d51d06f5cf7a7a,0x54c51d51d8554c791e7a0e51d7abf3c7,0x980d09c54c19d988980d88954c7a7a87,0xd09e1d80d34f1c1f21f80d0d54c79190,0xe1d6e1d62a0df80d9a9a6b934c9b0980,0xd8f54c9ae54ce1d554cfb5ae1dcf3c9a,0xe1d80d364c9adb0980d8164c80de1d80,0x2de1d0ed8b24f9a9a1d24c19f924ce1d,0x91e9a0ee1d9adf3c9ae1d9a6e1d6e1d8,0xd1988664c9a9a8464ce1de1daba44c7,0x43ce24c0b797919001939964c8919198,0x4cb919e0dff3c1919051c0e19a34c194,0x19d64c1909c64c2198a64cb91919bb75,0x938fe6d79b9b90f64c194a19e9e9e64c,0x4c3c7a3cb9194b1905f9ba33cb9194b1,0x79190eb919051c4b1919004cb9051c19,0x174c0074c00eb919051c195b4bbbb44c,0xa90ddd134c2dd790007979039274c890,0xbb954c000151c3e06acb0008a3c344c,0x9b90079b9b90674c0574c08374c0b9b9,0x4ccb0b9b90b034cd1fa24ccb031fc4d7,0xcb90002d151c6acb00b9b96bc34ca963,0x122111eb9151c06b3bcbc44c7906a104,0x1c0111791114a1e94e12753c12121109,0xe71c3091e125544ce71c3e71c3204ce7,0x3e17e202224a2e9212bb2792288774c5,0x2bb1e28a74c7a83311227925191e37a3,0xc1e3304c33e18e279791e24a4a22e921,0x23212227b2321288c74c433111e24844,0xf74c83169581e352e1471c7b1e27b27b,0x9009101151310f0d0220027b232169,0x371c2790084c00944c04a3e90030031e,0x1119a1116ae1091111e0284c503184c1,0x30d404c30d117bf11103f11130d1184c,0x7a579588384c00d30d30d2100da44c1e,0x395894774c560d47a57a7a57a57a57a5,0x48bf521d421d5242c464d5284c5c74c4,0x21d21d384c3a250e21d16f3a21d3a1ed,0xa84c1228884c6929fdf69edd2208684c,0x4c7b9a74ccb0874ca95d84c3c84c70d8,0xd29782b6bf8a6ddca29342c04d0088d7,0x7684cca484c8ac44c1eca604c3df72e,0x4cca394cca294c7194c78f84c64fe84c,0x7d4d7b98ab74c76aca07974c7a978a49,0xa704cca8a7ca78a71bf2fca7caca442c,0xc2227a2223222784c8acaca584c72cac,0x11bb2224d44c1e3804c35e13e2122594,0x4df1117a11138e12121212288694c433,0xe71c32e125e44ce71c3e71c3904ce71c,0x3e1227a3e2c94c2223222122288994c5,0x31e212228d94c7a833111e257a1e37a3,0xc1e3b04c33e1f94c3e21227a7a1e271d,0x1f94c227b23212880a4c433111e24254,0x371c3c04c371c4df6983a4c112911513,0x7a695a4c558354c33371c59371c3371c,0x121884c698a4c297a4c5371c36a4c102,0x100d11130dce1aa4c1119a4c11170d11,0xd30d09100d554c1e30dd04c30d5df11,0xd130d11fa4c1ea4c130d1188ba4c00d3,0xd0917a100d654c1e30dcdf30d6a4c100,0x4c21d21d1b694c6e7a880b4c00d30d30,0xba4c790e7a0e21d0d3cb5f21d21d5b0a,0x986b4c1295bf5b4c22983b4c21d21d3b,0x91b794c7a8aab4c293299b4c70d8b4c2,0x6cf8a45fca298a4c2981a4c8ad94cca2,0xb298954c0ecafbcafbca014c296df298,0xafb4cca8886b3b4c8aca293bca4c0ca5,0x8a5edcaca8ae94ccaca1b894c8a0c4cc,0x4b4c8acaca3bda4cb9ca7acaca114cca,0x6610e091184f1791ac2c14a6e9609109,0x9091e15b54c1e6214c63e091d53c111,0xcd94a6e9679dbbb21ac2cd9881c4c566,0x909db2e091abf1196648f090905ac54,0x6609099a4c179d9fbdb191e6314c9a66,0x4a4a66e96097dfbb2184fd984c4cfb5a,0xe091bbf1bc2c66642c09097949c54cd9,0x909aa4c1f7d5b49d54c1e6414c67df4,0x5afb5afb5afb5afbfb795a886c4c4966,0xc4c49395a894960d5a1c4c49fb5a9afb,0x60d5a3a94f3a81d742c4960d5a60d5a6,0xdba4c3a0b5a0e81d4d3c4960d5a81d49,0xc0909a91bc4c0909a90d9089c4c81d81,0xcb0a92c4c5a0d4c6fc4c2a8dc4cd9cc4,0xa9faa97cbf51fa900a987c4ca9b94c4c,0xcfaca4cbaf54c1efa614c8df991ea9ba,0xcfa3d4cfa2d4c0ea971d4ca9a90a99c4,0xa9b9a95c4ca96aa900ea93c4ca9ba4d4,0xa714cfaba0ea9fa0ea971af7fa942c0e,0xbf11113f11e6ac4cbafafada4c709a9f,0x1149064c1e6814c61a4f111666e0911d,0x264cd91e61113fd9885d4c4966110909,0xa1e6914c9a661563c19a667e098d4c5a,0xfd989d4cfb5a66ea4c109092bd9fb5a9,0x663c1fc2c667e099b49264cd93e611db,0x66fa4c10909dc4c5b49364c1e6a14c61,0x60dbd4c60d81d60d5d4c6e9a88bd4c49,0xb4c384c79db099a0e81d3edb4f81d81d,0x4c3b180e4c9909a99df998edf81d81d0,0xa999a96d4c9aba4e4c996993e4c82d2e,0xd998ebfba0d2cfb99a9a98cd4ca99d4c,0xa9ba998664c0efb99fb99fac14c99b9,0x8e4cfa86e4ca95bedfbafb991b4c484c,0x1d2cfafaa9ad4ca9faa97d4cba9e4cfa,0xbafafa2b4c584cb9a909fafad14cfaba,0x1a8de4c60d1a88ae4c1ab9b979b9fd4c,0x63c11d1a68f07d8eb9fb1a0f4c89fe4c,0x1d1a11d1a7d3c1a8c5f11d1a383c1a8a,0x4cb9b911d1aedf9c4c3b4c684c0b90e1,0xb91e11d61f17d4eb911d5f4c11d8881f,0x9011d11dfd4cac4c4b4c784cb9b979,0x856900052c7b200790004a0e9086f4c0,0xcbc4c884c69000374c6e07cf85d83c3e,0xf152c4039f4c008f4c12e0ae4c5000e4,0xe07671c0d4fb988af4c1e078fa9000d4,0xbb9e2be4c01e4cd74c984c0474cd21c2,0x14c33e1f0d227928df4c224a2e9e91e2,0x8f4c0d21c0ce4c433111e20074c1e3f,0xc4e0a90f63c78f005c252c4900ff4c2e,0xc4ccc4c6b4c0574cf7d1e0a90a9b9105,0xc494d2ccb02d98205c352cd9a9de4c07,0x494a6ae9e9405c000a9a95b49cb00c63,0xc0174cf7d006a024c009a9a979d9505c,0xf7d0ee4c49f7d009d9dc4cd97b4ca84,0xc88f7a1c89000ff4c0009f4c00002d7e,0xe0674c000ded040d6ed00073c040d5d2,0xad4a6ee9fe4c40d2e4cec4c8b4cb84c1,0x89274c0d5f897ed02bd63c896d2c71f5,0x2d00f4c893e4cfc4c9b4cc84c4ae9,0x98f9a1c79004a0e9e900605c009020,0xcd84c79ae0b9b919000273c0b97d2c19,0xb94e08705c3e0b919004e4c0d4cab4,0x55fbd2c00952c1fd1e0a05c3e0905c,0x1f4c55f006e4c1d4c8f84c4e055f9ed,0xd2ccb0a52c7762d00c05c0b05c0905c0,0x7888f05c6a6ae05c0d05c0062c7a977c,0xe4c7e74c7194c7206a124c062d7cb0b9,0xa92e0b94e08315c1e02f4c62dd21c07,0x9a9db4c7093e0a9a9007dd2c00a9a92e,0xa9f1d00515c0a900b05c03f4c161c00a,0xf1da9cb0f1ded2ccb0062c88615c8a8f,0x6a224c0b9f1d8b15c6a6aa15c0915c0,0xf1df7d08c4cd15c2d4ca9eb4c294cf7d,0x5c00ba05c040d324c0f15c0e15c04f4c,0x2d040d493c40dfd2c162c6ad40d051,0x25c0005f4c40d8e4c3d4cfb4c394ce9,0x2cb900262c58db99e0324c000125c000,0x9009e4c4d4c0c4c494c4e00eb900b90e,0xb9b]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8 : List (List Nat) := (s16_d_8_0 ++ s16_d_8_1)
theorem s16_l_8 : LevelNA s16_T 8 s16_d_8 := (LevelNA_append s16_l_8_0 s16_l_8_1)
def s16_x_8 := toC16 s16_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_8 : 186 = s16_d_8.length := by decide +kernel
def s16_d_9 : List (List Nat) := decSt W_tab 334 [0x12ef94b063e8,0x12ef94c1682c,0x12ef94b063df,0x12ef94b063da,0xa6646cc31a58,0x12ef94b09950,0x12ef94b07a00,0x6dafdd3ea538,0xe8389a2e8,0x12efa8b25548,0x12ef94b063d7,0xe8382d3dd,0x12ef94b063d9,0xe8382d52d,0xe85b6439c,0x12ef94b063d6,0x8ba2ee776]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9 : LevelNA s16_T 9 s16_d_9 := levelStepA_fast (nl := 186) (nx := s16_x_8) (decHints s16_P 723 [0x1c5d660935d0923d0e09790e09ab0e09,0x909a4d109092ad55d1e634d63e09145d,0x6bb28e5d2d5d630935d098865d2ad660,0x88838d4a628de954d38b4d09d0d53d09,0x4df71c6f71c6e6df71cd6d288848d792,0x988807dd0df71c6d4d204d0964d2d0dc,0xd43d6bc5d8889a1c4a43de943d87a1c0,0x43d7982fd797ad7943d43d858d0e7943,0x943d43d888883b1c0e790e43d798ad79,0xbad4a4af0df0de9f0d85fd098816d797,0xd88a6f90d58df0df0d86b45d7990d96f,0xd87fd2ef0d88df0d8836d90d37df0df0,0x2e4d232188ead90df0df0d88888a8d90,0x3081c303b6f0d6d20910112d13188a6f,0x12d081c3b8d18fd279281bd00bd4a2e9,0x7ad796653d090995d0e093bd267d066d,0x909090e7909099fd0e09ab0e09137d79,0xe098ed1c7979661e09c8d179796660e7,0x94aab1e091836d12fd66b4d0909d6f0,0x97bd1b3d6bd1e65bd64bd3e0979791e,0xd8d0f4d01d27d6018d09888bdb3d661e,0x181c606bbd04bd090901d09609d6d08,0x1d181c6bfd09876d7908cbd0e6f4a6e9,0x8d798ad79f6fe9e6d34df8d0cfd0e8d0,0xf79ffd798efde96b5bd0e79dfde9ab8,0x30f03d03dc4d55d809d797907fe98880,0x827f0917f03d03d9b87fd7979840f96f,0xd7903d794a03d4a03de903d6b6bd7979,0x798a02c03d03d88847f0e790e03d79ff,0x12c2797a57f24a3e92e02c1bb2870f79,0xd2846d7a2868d71d271d364d2a4d1880,0xf17a47f71d371d300f71d76d17a1318f,0x1d83cd7a77f71d71d8888a0f7a71d390,0x7a19d0e71d7adbd71d9b7bd7ac8d71d7,0x90e09a7f0988c0f7a71d71d887f4a71d,0xfd6604d2e09322c097909222c09abdbe,0xf1e610f6bfd0e09db0e0960e09157d13,0x8cd09822c096098885cd9a6687f19a60,0x1c6281c6ebd281c7bdad9a78d6281c09,0x6e7988a7d9a281c68b90fab099afbd28,0xe08dab8bd08d08d7bead08d08d07d65d,0x9088d7f08c7f08d08d4b4b8ba0f4a790,0x17d96d79b9ccd04a018fe9e0f08f7f0,0xcfd089bdb9ed1ccb067d0856db916dcb,0x4b4b8b1cdb90870f0e02d002d06a09d0,0x44db928f02db32c02d8888bc7fb902d0,0x997d02db9c6f02d02db926d02d02d4ad,0x29db902d02d4b4b8b2cd4a02db]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
def s16_x_9 := toC16 s16_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_9 : 17 = s16_d_9.length := by decide +kernel
def s16_d_10 : List (List Nat) := decSt W_tab 334 [0xe8382d3d8]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_10 : LevelNA s16_T 10 s16_d_10 := levelStepA_fast (nl := 17) (nx := s16_x_9) (decHints s16_P 30 [0x4a8a4d7955d4a4a845d79c5d4a4a823d,0x88b4d794a4a888d5d7944d1e4a96d]) s16_cfg s16_l_9 s16_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 11 := lowSearchA s16_B s16_l_10 (by decide +kernel)

def s17_T : Nat := 17525700800004082693
def s17_R : List Nat := [0,1,2,3,4,5]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,10,26),(5,17,49)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOKA s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SlicePropA s17_R s17_T (6148914691236517205,11,[3,2,5,4,1]) := mkSliceA (w := 0) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceDA := [(6148914691236517205,11,[3,2,5,4,1])]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SlicePropA s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : TabsA := (s17_C.map (mkCutA s17_Z),[],[0,10,18,30,47,49,50,52,61,63],[1,4,8,17,20,26,29,33,39,45,51,59])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsPA s17_R s17_T s17_t := mkTabsPA (cutsGoodA s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [1,1024,262144,1073741824,140737488355328,562949953421312,1125899906842624,4503599627370496,2305843009213693952,9223372036854775808]
def s17_QM : List Nat := [2,16,256,131072,1048576,67108864,536870912,8589934592,549755813888,35184372088832,2251799813685248,576460752303423488]
def s17_C16 := toC16 s17_t.cuts
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfgA s17_R s17_T s17_E s17_t 1 4095 10 12 4096 (ofL [281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975]) s17_PM s17_QM s17_C16 := mkDagCfgA s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_11 : List (List Nat) := decSt W_tab 334 [0x4eaea28cc2f38]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_11 : LevelNA s17_T 11 s17_d_11 := levelStepA_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x1cfe0]) s17_cfg (LevelNA_nil s17_T 10) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowNA s17_R s17_T 12 := lowSearchA s17_B s17_l_11 (by decide +kernel)

def T_raw : Nat := 17525700800004082693
def wit : Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s17_B (by change LowNA s17_R s17_T 12; exact s17_L) h hlt

end PEqualNP.Outside.V_meta_130884__k12

theorem PEqualNP.Outside.V_meta_130884__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17525700800004082693 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17525700800004082693 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130884__k12.upper, PEqualNP.Outside.V_meta_130884__k12.lower⟩
