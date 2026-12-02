import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130621__k12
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
def W_tab : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffffffff00000000,0x3333333333333333,0xff00ff00ff00ff,0xffffffff,0x5555555555555555,0xcccccccc00000000,0xeeeeeeeeeeeeeeee,0xff000000ff000000,0xf0f0f0f0f0f0f0f,0xfcfcfcfcfcfcfcfc,0xffff0000],[0xfff0fff0fff0fff0,0xc0c0c0c0c0c0c0c0,0xffaaffaaffaaffaa,0x3333333300000000,0xffffffffcccccccc,0xbbbbbbbbbbbbbbbb,0x33333333ffffffff,0xffccffccffccffcc,0x8888888888888888,0xffff0000ffff,0xf000f000f000f000,0xa0a0a0a0a0a0a0a0,0xffffff00ffffff,0xccccccccffffffff,0x1111111111111111,0x4444444444444444],[0xb0b0b0b0b0b0b0b0,0xf0f0f0f000000000,0xffffffff33333333,0xeeeeeeeeaaaaaaaa,0xcc00cc00cc00cc00,0xeeeeeeee00000000,0xfafafafafafafafa,0xffff00ffffff00ff,0xaaaaaaaaffffffff,0xf3f3f3f3f3f3f3f3,0x3030303030303030,0xaaffaaffaaffaaff,0xffaa0000ffaa0000,0xbbbbbbbb00000000,0xaaaaaaaa00000000,0x55005500550055],[0xccc0ccc0ccc0ccc0,0xff44ff44ff44ff44,0xffffffffaaaaaaaa,0xaaa0aaa0aaa0aaa0,0xfffffffff0f0f0f0,0xaa00aa00aa00aa00,0xfcfcfcfc00000000,0xffaaaaaaffaaaaaa,0x5500550055005500,0xfcfcfcfcf0f0f0f0,0x5555555500000000,0xf333f333f333f333,0xffcc0000ffcc0000,0x33330000ffff0000,0xccccccccc0c0c0c0,0x88888888cccccccc],[0x2222222222222222,0xcccc0000cccc0000,0xaaaa0000aaaa0000,0xcccccccc88888888,0xc0c0c0c000000000,0x88cc88cc88cc88cc,0xff33ff33ff33ff33,0x8888888800000000,0xfcfcfcfccccccccc,0x3330333033303330,0xf0f0f0f0ffffffff,0xff00ff0000000000,0xfff0fff000000000,0xffccccccffcccccc,0xf3f3f3f300000000,0x5550555055505550],[0xa2a2a2a2a2a2a2a2,0xf030f030f030f030,0x11111111ffffffff,0xecececececececec,0xbbbbbbbbaaaaaaaa,0xff000000ff0000,0xa8a8a8a8a8a8a8a8,0xaa000000aa000000,0xff30ff30ff30ff30,0xb3b3b3b3b3b3b3b3,0xbbbbbbbbffffffff,0xeeeeeeeeffffffff,0xc0c0c0c0ffffffff,0xf3f3f3f333333333,0xffffffffff00ff00,0xf5f0f5f0f5f0f5f0],[0xcc00cc00cc00cc,0xaa00aa00aa00aa,0xccffccffccffccff,0xbb00bb00bb00bb00,0xf000f000ffffffff,0xff22ff22ff22ff22,0xfcccfcccfcccfccc,0xfc00fc00fc00fc00,0xcc000000cc000000,0x3333333330303030,0x1111111155555555,0xbbbbbbbb33333333,0x4444444400000000,0xccc0ccc000000000,0xddddddddcccccccc,0xff88ff88ff88ff88],[0x5555000055550000,0x55ffff0055ffff,0x88888888ffffffff,0xf4f4f4f4f4f4f4f4,0xfefefefefefefefe,0xa0a0a0a0ffffffff,0xeeeeeeeecccccccc,0xf0f0f0f030303030,0xbb00bb00bb00bb,0x44444444ffffffff,0x3333333322222222,0x330033ffffffff,0xfc00fc00fc00fc,0xc0ffc0ffc0ffc0ff,0xffaaff00ffaaff00,0xfffff000fffff],[0xf0faf0faf0faf0fa,0x88aa88aa88aa88aa,0xf330f330f330f330,0xf3f0f3f0f3f0f3f0,0xffffffffeeeeeeee,0xff33ff3333333333,0xfffcfffccccccccc,0xffffffff44444444,0xffeeffeeffeeffee,0x5500000055000000,0xaaffffffaaffffff,0xf0fcf0fcf0fcf0fc,0xc0ccc0ccc0ccc0cc,0xffc0ffc0ffc0ffc0,0xffccff00ffccff00,0x33333333cccccccc],[0x5555555511111111,0x3333333377777777,0xeee0eee0eee0eee0,0x1111111100000000,0x3333333333ff33ff,0xcccccccccc00cc00,0xffccffcccccccccc,0xfefefefeaaaaaaaa,0xeeeaeeeaeeeaeeea,0x333f333f333f333f,0xc0c0c0c0cccccccc,0xf000fffffffff,0x7777777733333333,0xffccffcc00000000,0xff880000ff880000,0xaaffaa00aaffaa],[0xff550055ff550055,0xffc00000ffc00000,0x5454545454545454,0xfcfc0000fcfc0000,0x30303030f0f0f0f0,0xf333f33300000000,0xf333f333f000f000,0xc000c000cccccccc,0x5151515151515151,0xf300f300f300f300,0x22222222eeeeeeee,0xdddddddd11111111,0xeeeeeeeee0e0e0e0,0x88888888aaaaaaaa,0xecececec00000000,0xececececa0a0a0a0],[0xffccffccff00ff00,0xfcccfcccf000f000,0x33003333333333,0x5555555544444444,0xfcccfccc00000000,0xfffafffaaaaaaaaa,0xeeeeeeeeeaeaeaea,0xa0f0a0f0a0f0a0f0,0x88ff88ff88ff88ff,0xaaff00ffaaff00ff,0xccff00ffccff00ff,0xfff0fff033303330,0xb0b0b0b0f0f0f0f0,0x1133113311331133,0x1111111133333333,0xfcfcfcfca8a8a8a8],[0xfcf0fcf0cc00cc00,0xff00ff0033003300,0xfcfcfcfcfc00fc00,0xffffffffccc0ccc0,0x22222222aaaaaaaa,0xf3f3f3f3ffffffff,0xfff0fff0ccc0ccc0,0x4444444455555555,0x2222222233333333,0xffffffffbbbbbbbb,0xc0c0c0c0f0f0f0f0,0x88cccccc88cccccc,0xc0fcc0fcc0fcc0fc,0x5f005f005f005f,0xfca8fca8fca8fca8,0x5500ff005500ff],[0xfeaafeaafeaafeaa,0x3ff03ff03ff03ff,0xddccddccddccddcc,0xccfcccfcccfcccfc,0xf0fff0fff0fff0ff,0xc0f0c0f0c0f0c0f0,0xff888888ff888888,0xfff00000fff00000,0xffc0c0c0ffc0c0c0,0xf0f00000f0f00000,0xfc000000fc000000,0xffeeaaaaffeeaaaa,0x55555500555555,0xff55ff00ff55ff00,0xaaff0000aaff0000,0xaaffaaaaaaffaaaa],[0xf0f00000f0f0,0x9999999999999999,0xf333f333ffffffff,0x33303330fff0fff0,0xff22ff22ffaaffaa,0xff30ff30fff0fff0,0xa2a2a2a2aaaaaaaa,0xf030f030f0f0f0f0,0xff30ff3033303330,0xff33ff3300000000,0xbbbbbbbb88888888,0xb1b1b1b1b1b1b1b1,0xbbbbbbbb11111111,0xb3b3b3b300000000,0xb3b3b3b3a0a0a0a0,0x80808080cccccccc],[0xfff0fff0aaa0aaa0,0xfcfcfcfcfcf0fcf0,0xf0c0f0c000000000,0xa8a8a8a8fcfcfcfc,0xcc00cc0000000000,0x333033303330333,0xccc0ccc0ffffffff,0xfff3fff333333333,0xbbb0bbb0bbb0bbb0,0xaaa0aaa0fff0fff0,0xccc0ccc0fff0fff0,0xf030f03030303030,0xc0c0c0c0c000c000,0xbbbbbbbbb0b0b0b0,0x3030303033333333,0x22222222ffffffff],[0x30303030ffffffff,0xfcfcfcfcffffffff,0xf3f3f3f3f0f0f0f0,0xaaaaaaaa22222222,0xfff0fff0fff0fff,0xaa550055aa550055,0x5fffff005fffff,0xaa55aa55aa55aa55,0xffaa00aaffaa00aa,0x3fffff003fffff,0xffcc00ccffcc00cc,0xf5f0f0f0f5f0f0f0,0xf0fafafaf0fafafa,0xaa00ff00aa00ff00,0xf0fcfcfcf0fcfcfc,0x88aaaaaa88aaaaaa],[0xc0ccccccc0cccccc,0xcc00ff00cc00ff00,0x4455445544554455,0xaaffff00aaffff,0xccffff00ccffff,0xffee0000ffee0000,0xffeeccccffeecccc,0x55000000550000,0xffff0055ffff0055,0x3f003f003f003f,0xfff0f0f0fff0f0f0,0xfefeaaaafefeaaaa,0xfffcff00fffcff00,0x303ffff0303ffff,0xfcccf000fcccf000,0xfffcf0f0fffcf0f0],[0xf00ff000f00ff,0xaaaaaa00aaaaaa,0xcccccc00cccccc,0xccffffffccffffff,0xccff0000ccff0000,0x303030303030303,0xfcf0fcf0fcf0fcf0,0xccccffffccccffff,0xf330f330fff0fff0,0xccf0ccf0ccf0ccf,0x99999999dddddddd,0x9999999911111111,0x11111111eeeeeeee,0x9999999955555555,0xf3f0f3f0fff0fff0,0xff33ff33ffffffff],[0xf300f300ff00ff00,0xcccccccc44404440,0xeee0eee000000000,0x11110000ffff0000,0x111f111f111f111f,0x1111111111ff11ff,0xeeeeeeee22222222,0xe0e0e0e0eeeeeeee,0x11331133ffffffff,0xececececffffffff,0x1133113355ff55ff,0xb3b3b3b3ffffffff,0x33003355775577,0xccc0ccc088808880,0xf000f555f555f,0xf3f3f3f3a2a2a2a2],[0x3f003f3f3f3f3f,0xf3c0f3c0f3c0f3c0,0xf3f3f3f3c0c0c0c0,0x30303030fcfcfcfc,0xfffcfffcf0f0f0f0,0x330000ffff0000,0x3300330f3f0f3f,0xfcfcfcfc30303030,0xf0c0f0c0ffccffcc,0xeee0eee0aaa0aaa0,0x33303330fff0fff,0x333f333fffffffff,0xff44ff44ff00ff00,0xf000f333f333f,0x3330333ffffffff,0xfcccfcccffffffff],[0xeeeaeeea00000000,0x333f333f00000000,0xccc8ccc888888888,0xc000ccccccccc,0xf0000ffff0000,0xdddcdddcdddcdddc,0xffffffff55505550,0xbbbabbbabbbabbba,0xf3f0f3f033003300,0x333333333f3f3f3f,0xf3f3f3f3f300f300,0xbbbbbbbbbabababa,0xffbbffbbffbbffbb,0xfbfbfbfbaaaaaaaa,0xcc00ccffffffff,0xeaeaeaeaeeeeeeee],[0x33ff33ff33333333,0xfefefefe00000000,0xfefefefef0f0f0f0,0xf1f1f1f1f1f1f1f1,0xffffffff11111111,0xfcfcfcfcf8f8f8f8,0xff00ff00ffffffff,0xfffcfffcff00ff00,0xf0c0f0c0c0c0c0c0,0xffccffccffc0ffc0,0xfbfbfbfbfbfbfbfb,0xfafafafaffffffff]]

def s0_T : Nat := 1953184666628070171
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOKA s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceDA := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SlicePropA s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : TabsA := (s0_C.map (mkCutA s0_Z),[[]],[0,1,3,4],[2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsPA s0_R s0_T s0_t := mkTabsPA (cutsGoodA s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [1,2,8,16]
def s0_QM : List Nat := [4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfgA s0_R s0_T s0_E s0_t 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 := mkDagCfgA s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3,4]]
def s0_d_3 : List (List Nat) := decSt W_tab 365 [0x21988,0xa2e70,0x20f94,0x20cb7,0xa2e62]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelNA s0_T 3 s0_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelNA_nil s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 5 = s0_d_3.length := by decide +kernel
def s0_d_4 : List (List Nat) := decSt W_tab 365 [0x20f8d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelNA s0_T 4 s0_d_4 := levelStepA_fast (nl := 5) (nx := s0_x_3) (decHints s0_P 5 [0x88880]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowNA s0_R s0_T 5 := lowSearchA s0_B s0_l_4 (by decide +kernel)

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
def s1_d_3 : List (List Nat) := decSt W_tab 365 [0x20f8d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelNA s1_T 3 s1_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelNA_nil s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowNA s1_R s1_T 4 := lowSearchA s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 9271645731958784171
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOKA s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SlicePropA s2_R s2_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SlicePropA s2_R s2_T (1085102592571150095,4,[0,1,3]) := mkSliceA (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceDA := [(3689348814741910323,4,[0,2,3]),(1085102592571150095,4,[0,1,3])]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SlicePropA s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s2_t : TabsA := (s2_C.map (mkCutA s2_Z),[[],[1]],[0,1,3,5,7,15],[2,4,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsPA s2_R s2_T s2_t := mkTabsPA (cutsGoodA s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [1,2,8,32,128,32768]
def s2_QM : List Nat := [4,16,64,256,512,1024,2048,4096,8192,16384]
def s2_C16 := toC16 s2_t.cuts
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfgA s2_R s2_T s2_E s2_t 2 1023 6 10 1024 1127000493261825 1152921504606846975 s2_PM s2_QM s2_C16 := mkDagCfgA s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,4,6,1,2,8,5,11,12,16,7,19,9,10]]
def s2_d_4 : List (List Nat) := decSt W_tab 365 [0xb9a06b5,0xba22f31,0x2f0360c,0xb9e1a18,0xe8421c2]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelNA s2_T 4 s2_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelNA_nil s2_T 3) rfl rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 5 = s2_d_4.length := by decide +kernel
def s2_d_5 : List (List Nat) := decSt W_tab 365 [0x108aa95609,0x108a9b1883,0x4e9005e8a4,0x10b326d96c,0x63399b8ff9,0x108a9b1857,0xb9a0668,0xba22536,0x108a9b1855,0x2f02c11]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelNA s2_T 5 s2_d_5 := levelStepA_fast (nl := 5) (nx := s2_x_4) (decHints s2_P 14 [0x35b208710816005]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 10 = s2_d_5.length := by decide +kernel
def s2_d_6 : List (List Nat) := decSt W_tab 365 [0xb9a0661]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelNA s2_T 6 s2_d_6 := levelStepA_fast (nl := 10) (nx := s2_x_5) (decHints s2_P 20 [0x886b4490839db43070819b450]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowNA s2_R s2_T 7 := lowSearchA s2_B s2_l_6 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOKA s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceDA := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SlicePropA s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : TabsA := (s3_C.map (mkCutA s3_Z),[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsPA s3_R s3_T s3_t := mkTabsPA (cutsGoodA s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfgA s3_R s3_T s3_E s3_t 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 := mkDagCfgA s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := decSt W_tab 365 [0x20f8d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelNA s3_T 3 s3_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelNA_nil s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowNA s3_R s3_T 4 := lowSearchA s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 10014469530089851642
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOKA s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SlicePropA s4_R s4_T (3689348814741910323,4,[0,2,3]) := mkSliceA (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceDA := [(3689348814741910323,4,[0,2,3])]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SlicePropA s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : TabsA := (s4_C.map (mkCutA s4_Z),[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsPA s4_R s4_T s4_t := mkTabsPA (cutsGoodA s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,16,32,64,128,512,2048,32768]
def s4_QM : List Nat := [1,4,256,1024,4096,8192,16384]
def s4_C16 := toC16 s4_t.cuts
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfgA s4_R s4_T s4_E s4_t 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 := mkDagCfgA s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3,4]]
def s4_d_3 : List (List Nat) := decSt W_tab 365 [0x2f02d0e]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelNA s4_T 3 s4_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelNA_nil s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 1 = s4_d_3.length := by decide +kernel
def s4_d_4 : List (List Nat) := decSt W_tab 365 [0x31ce7ec,0xb9a0668,0xba22536,0x2f02c11]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelNA s4_T 4 s4_d_4 := levelStepA_fast (nl := 1) (nx := s4_x_3) (decHints s4_P 1 [1]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 4 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := decSt W_tab 365 [0xb9a0661]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelNA s4_T 5 s4_d_5 := levelStepA_fast (nl := 4) (nx := s4_x_4) (decHints s4_P 8 [0x83088000]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowNA s4_R s4_T 6 := lowSearchA s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 120191649034469803
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOKA s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SlicePropA s5_R s5_T (3689348814741910323,5,[0,2,3]) := mkSliceA (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceDA := [(3689348814741910323,5,[0,2,3])]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SlicePropA s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : TabsA := (s5_C.map (mkCutA s5_Z),[],[0,1,3,5,7,8],[2,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsPA s5_R s5_T s5_t := mkTabsPA (cutsGoodA s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [1,2,8,32,128,256]
def s5_QM : List Nat := [4,16,64,512,1024,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfgA s5_R s5_T s5_E s5_t 1 1023 6 10 1024 1127000493261825 1152921504606846975 s5_PM s5_QM s5_C16 := mkDagCfgA s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := decSt W_tab 365 [0xb9a0661]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelNA s5_T 5 s5_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s5_P 2 [0x7e0]) s5_cfg (LevelNA_nil s5_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowNA s5_R s5_T 6 := lowSearchA s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 863296926437280763
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOKA s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SlicePropA s6_R s6_T (6148914691236517205,5,[2,1,3]) := mkSliceA (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceDA := [(6148914691236517205,5,[2,1,3])]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SlicePropA s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : TabsA := (s6_C.map (mkCutA s6_Z),[],[0,1,3,4,5,6,7,8,9,11],[2,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsPA s6_R s6_T s6_t := mkTabsPA (cutsGoodA s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [1,2,8,16,32,64,128,256,512,2048]
def s6_QM : List Nat := [4,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfgA s6_R s6_T s6_E s6_t 1 63 10 6 64 18300341342965825 1152921504606846975 s6_PM s6_QM s6_C16 := mkDagCfgA s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := decSt W_tab 365 [0xb9a0661]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelNA s6_T 5 s6_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s6_P 2 [0x6e0]) s6_cfg (LevelNA_nil s6_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowNA s6_R s6_T 6 := lowSearchA s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 9271785369935544235
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,2,10),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOKA s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SlicePropA s7_R s7_T (1229782938247303441,5,[3,2,4]) := mkSliceA (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SlicePropA s7_R s7_T (361700864190383365,5,[3,1,4]) := mkSliceA (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SlicePropA s7_R s7_T (18446462603027742720,7,[0,1,2,3]) := mkSliceA (w := 16) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SlicePropA s7_R s7_T (14757395258967641292,6,[0,2,3,4]) := mkSliceA (w := 2) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SlicePropA s7_R s7_T (6148914691236517205,6,[3,1,2,4]) := mkSliceA (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SlicePropA s7_R s7_T (3689348814741910323,6,[0,2,3,4]) := mkSliceA (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SlicePropA s7_R s7_T (1085102592571150095,6,[0,1,3,4]) := mkSliceA (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_7 : SlicePropA s7_R s7_T (1085086035472220160,4,[0,1,3]) := mkSliceA (w := 16) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_8 : SlicePropA s7_R s7_T (3689292520605548544,4,[0,2,3]) := mkSliceA (w := 16) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_9 : SlicePropA s7_R s7_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_10 : SlicePropA s7_R s7_T (868082074056920076,4,[0,3,4]) := mkSliceA (w := 2) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_11 : SlicePropA s7_R s7_T (3472328296227680304,4,[0,3,4]) := mkSliceA (w := 4) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceDA := [(1229782938247303441,5,[3,2,4]),(361700864190383365,5,[3,1,4]),(18446462603027742720,7,[0,1,2,3]),(14757395258967641292,6,[0,2,3,4]),(6148914691236517205,6,[3,1,2,4]),(3689348814741910323,6,[0,2,3,4]),(1085102592571150095,6,[0,1,3,4]),(1085086035472220160,4,[0,1,3]),(3689292520605548544,4,[0,2,3]),(17361641481138401520,6,[0,1,3,4]),(868082074056920076,4,[0,3,4]),(3472328296227680304,4,[0,3,4])]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_11
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[(0,0,2)]),(2,[]),(2,[(2,3,0)]),(3,[(0,2,3),(2,4,0)]),(0,[]),(1,[(2,0,0)]),(1,[(2,2,0)]),(1,[]),(4,[(0,0,3)]),(2,[(1,0,3)]),(5,[(0,2,3)]),(4,[]),(5,[]),(6,[]),(4,[(2,0,0)]),(5,[(2,2,0)]),(2,[(2,0,0)]),(2,[(2,2,0)]),(7,[]),(8,[]),(3,[]),(9,[(0,2,3)]),(9,[(2,2,0)]),(9,[(2,3,0)]),(2,[(1,1,2),(0,0,4)]),(0,[(2,0,0)]),(4,[(2,3,0)]),(0,[(2,2,0)]),(3,[(0,2,3)]),(10,[]),(3,[(2,2,0)]),(9,[]),(3,[(2,0,0)]),(9,[(2,0,0)]),(2,[(2,0,0),(2,3,0)]),(2,[(2,2,0),(2,3,0)]),(2,[(0,0,3)]),(3,[(2,3,0)]),(0,[(1,0,1)]),(2,[(2,0,0),(2,2,0)]),(2,[(2,2,0),(2,1,0)]),(11,[]),(1,[(1,1,0)]),(0,[(2,1,0)]),(2,[(1,0,1)]),(2,[(1,1,2)]),(2,[(1,1,3)])]
def s7_t : TabsA := (s7_C.map (mkCutA s7_Z),[[],[1]],[0,3,5,8,9,10,11,12,13,14,16,17,19,21,31],[2,4,6,18,20,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsPA s7_R s7_T s7_t := mkTabsPA (cutsGoodA s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [1,8,32,256,512,1024,2048,4096,8192,16384,65536,131072,524288,2097152,2147483648]
def s7_QM : List Nat := [4,16,64,262144,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s7_C16 := toC16 s7_t.cuts
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfgA s7_R s7_T s7_E s7_t 48 4095 15 12 4096 (ofL [281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975]) s7_PM s7_QM s7_C16 := mkDagCfgA s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[12,13,2,21,5,3,9,8,1,14,15,32,0,6,16,17],[20,10,23,19,11,22,30,26,42,31,24,7,18,27,28,29],[44,47,35,36,52,54,61,65,46,53,67,89,102,57,50,58],[59,63,74,75,88,99,117,33,160,174,49,55,62,90,106,107],[119,147,148,38,173,48,51,56,60,64,66,68,70,73,76,81],[83,93,103,109,111,113,118,120,122,126,127,128,129,131,134,135],[140,151,163,164,169,171,179,196,45,69,82,84,85,87,91,92],[94,95,96,97,98,101,104,105,110,112,114,115,116,121,123,125],[133,142,143,145,146,37,162,165,168,170,172,175,178,180,181,271],[71,72,77,78,79,100,108,124,130,132,136,137,293,138,139,141],[144,150,152,153,154,155,156,161,324,40,328,41,182,340,186,166],[188,189,193,195,198,199,201,200,243,204,80,231,86,248,251,253],[25,288,34,297,149,157,159,306,316,317,321,167,176,177,183,184],[187,191,349,197,202,209,221,262,263,264,266,267,268,292,305,322],[327,206,210,211,285,287,296,298,302,309,313,318,325,338,341,335],[336,343,190,344,346,192,348,352,357,185,203,213,220,222,223,224],[225,227,245,247,252,254,255,256,260,269,272,273,274,275,276,278],[279,284,291,294,295,300,303,304,319,323,326,332,333,354,358,361],[362,365,369,370,377,378,385,387,392,395,403,404,405,408,414,418],[425,432,4,232,249,301,308,307,329,355,43,158,194,205,629,624],[207,208,625,212,626,214,215,216,217,218,219,228,229,230,233,234],[237,238,240,241,244,250,257,259,261,265,270,277,280,283,286,299],[311,312,315,320,331,334,337,339,342,345,347,351,353,356,359,360],[364,363,366,367,368,372,379,380,381,382,383,384,388,390,393,394],[398,399,401,402,406,407,410,411,412,413,415,416,417,419,420,421],[422,423,424,426,427,428,429,430,431,434,435,436,437,441,443,444],[448,451,452,453,454,455,459,461,462,463,464,468,39,477,481,533],[542,482,549,483,554,536,556,484,537,564,569,534,574,577,485,588],[486,589,487,590,642,226,235,236,239,646,663,643,242,246,644,647],[645,680,692,703,502,282,711,712,723,492,310,734,314,744,330,726],[748,727,749,494,760,350,768,695,780,785,371,766,770,789,373,374],[375,376,797,798,496,504,683,697,786,790,684,698,791,805,806,497],[505,767,771,787,792,808,386,389]]
def s7_d_4 : List (List Nat) := decSt W_tab 365 [0x25aff2c1,0x3714ffd1,0x25b04e98,0x25d27e57,0x5d5415a,0x740ed618,0x76cbbce,0x25b5020a]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelNA s7_T 4 s7_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelNA_nil s7_T 3) rfl rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 8 = s7_d_4.length := by decide +kernel
def s7_d_5 : List (List Nat) := decSt W_tab 365 [0x1ced9a20396,0x35bbdbacb4,0x29113ba5ba0,0x108a9b1954,0x63652dcce2,0x2365dca5f63,0x1428cb14278,0x4e875c2dc7,0x35bbdbcb74,0x35bbdbac9f,0x4e875c5720,0x35bbdbf4cd,0x84f6f7d88,0x35bbdbe65e,0x4e875c69a9,0x35bbdc0756,0x3810e5b4c5,0x4eaa1bd437,0x108a9b18ed,0x4eaa1bd42a,0x2996039ac12,0x4eaa1bd46f,0x4e875c879a,0x35bbdc2547,0x4eaa1bd488,0x4e875c1864,0x35bbdbb611,0x4eaa1fe7b8,0x4e92f0041a,0x35c76fa1c7,0x4eaa1bd489,0x35bbdbac86,0x4e875cd051,0x4306ef2ce,0x4e875c0eec,0x4306ef25e,0x50571280a5,0x35bbdbe68b,0x299578fd1ea,0x2997a4f976f,0x4e875c0e69,0x35bbdbac16,0xb9f9331809,0x108a9b22ba,0xba01e0fc15,0xba04c703bf,0x10962f0e70,0x4306ed4af,0x87ae9b6d0,0x4471eebd0aa,0x84f6fd95d,0x108a9b18bf,0x20cd662f995,0x35bbdbacb6,0xb9f9330e0e,0x35bbdcb0d4,0x29d797a8cd3,0x108a9b1957,0x10b34965a5,0x35e489f929,0x84f8c9ec6,0x84f92091c,0x8704f7bba,0x8780771fc,0xa5784bb3f4,0x3e30f2f176,0xa54f9e1613,0x108a9b902e,0x35bbdc23b2,0xa54f9dde7d,0x4311996cb,0x35e49c754f,0x3816b1b02f,0x36e65ca0f9,0x35bbdbacb8,0x1adca4c2b0e,0x10ad5adea2,0x35bbdbac63,0x846c68653,0x108a9bfc87,0xfc2090c23e,0xfc17dec919,0x108a9b22c8,0xfc2372b4cf,0x108a970daf,0x4306ed4bd,0x44f62c146cc,0x35bd4da969,0xe79108ddac,0xe79108dd9f,0x36cf34d24a,0x4306f1a37,0x35bbdbe665,0x10af79a38c,0x10ae1bfd00,0x36cf34dc45,0x4307d5516,0x10ad6d2c98,0x10963d48fa,0x35c77ddc7e,0x4307d2d15,0x10906b3455,0x35c1abc7d9,0x14b2643f93,0x35c7c2eac7,0x139360b1e6,0x108a98262d,0x4307049e8,0x13992cad50,0x108a9c97f3,0x108cbbe656,0x43295b460,0x430c2260a,0x372eda866e,0x35bbd7faa3,0x35bc2af42b,0x374ebc6d35,0x35bbdc6101,0x35bcf023b6,0x85031c130,0x85031c137,0x95a1ed259,0x119df4488d,0x860dfae11,0x10a4b52445,0xa55b3f9749,0x14c6ae11a7,0x35bbdbb5e9,0x108a9b2265,0x846c72603,0xa5556d82a4,0xc7a26a266,0x35c76fa19f,0x10962f0e1b,0x84d15cff5,0xa5594b7589,0x84f748ccf,0x8511f9a9a,0x851207964,0xa558474188,0xa6c29c4139,0x21525cc5cd7,0x4306ed551,0xa54f99b56e,0x84dfdde8f,0x42b2b0c68,0xaaee088fe,0xa6e27e2800,0x2429ae26692,0xab01db074,0x4306ed552,0xa54f9e1bcc,0xa550b1de81,0x43171006e,0x5ba9d9c7f]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelNA s7_T 5 s7_d_5 := levelStepA_fast (nl := 8) (nx := s7_x_4) (decHints s7_P 40 [0xe1da0f60d6b60d556b21d28849d1d849,0x1d859e1d0910d10ddada590be1dcaca4,0xdada59caca731d31d52]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 155 = s7_d_5.length := by decide +kernel
def s7_d_6_0 : List (List Nat) := decSt W_tab 365 [0x293f8c8eb08b2,0xd97b3bb37a8,0x1cefc61c92e,0x2967937f460a0,0xe59d3bda46a,0x2911c6435f0,0xd9790fb71fb,0xbd941f48795,0x293f8a62b4317,0xc2c1c74efab,0xdff1511822c,0x70037b2c779f,0xc1761754291,0x4eaa1bd417,0x70accfae81fb,0xc173eb59c2c,0xbd941f4a655,0x7003586cd14c,0x8d79458c08f6,0xc2be84732af,0x8d7922c854ab,0xf413f169022,0xcb02e4c60a9,0x4f2d9ab68c23d,0x14a04bb22f370,0x1cba49bfaafd4,0x17959f21c98b,0x4c9cd8343a9b,0xbd941f48780,0xbcce7c93f1c,0xebb2836b8e0a,0x5f90e273574,0x4f8bde463f181,0x17c74a706faf,0x1795b36faaf2,0x4c9cec821c02,0xbfa5cde5508,0x17c31437c394,0xebb297b96f71,0x6160131954f,0x70037b2c77bc,0xc17617542ae,0x4eaa1bd434,0x70accfae8218,0xc173eb5c585,0xbd941f4cfae,0x7003586cfaa5,0xcb02e4c60c6,0x14a04bb22f38d,0x17959f21f2e4,0x4c9cd83463f4,0xbd941f4c13f,0xbcce81b946f,0xebb2836bb763,0x5f90e622959,0x70037b2c77c9,0x4eaa1bd441,0x70accfae8225,0xc173eb5d80e,0xbd941f4e237,0xbdb96fe8fa6,0x7028b239068c,0x10934d0830f25,0x8db7424d01b9,0x8e229a0e1616,0x167b8682d922d,0x32783b989e3a6,0x327ef114af803,0x6664a1d94e4e2,0x10934cab713bb,0x70037b2c77de,0x70037b2c7790,0x70037b34965e,0x7003586cb1f1,0x702889ad4575,0x17c72a8e890a,0xc17617542d0,0x70ace9c46d42,0xc1761754282,0xc17617d6150,0xc173eb57ce3,0xbfe73351a90,0x4eaa1bd456,0x70da5eda76fd,0x1cbe298bba897,0x4eaa1bd408,0x4eaa23f2d6,0x702889ad458a,0x4e875c0e69,0x702889ad459d,0x35bbdbac16,0x70037b2c7789,0x4eaa1bd401,0x70accfae81ec,0x70accfb6a0ba,0x70acc704a795,0x7003586cb246,0x10934a7f74e36,0xc82b93656df,0xc82b93e75ad,0xc82b08c7c88,0xbd941f48739,0x70accfae81e5,0x14aae0fa4fdb6,0x66c99eb189bd9,0x2ed037c8bcfa1,0xba01dce865,0xba01e50733,0x10934a7f74e0e,0xb9f9330e0e,0x10934a7f74e78,0x108a9b18bf,0xc17475f5754,0xc17475f578c,0xc173eb586c9,0xbd941f490f2,0x7003586cbbe9,0xc1747636ad5,0xc174a49727f,0xbd94d887ca8,0x70036400a79f,0xc17475f5747,0xc173eb5b743,0xc173eb57d1c,0xebfcda58afdc,0xbcce7c842e7,0x6ff6fe406dde,0xbd941f4c16c,0xbd941f487df,0x677b92b303a72,0x17959f21ea53,0x2ec5a2809c545,0x20cf922bf2d,0xba01dce85e,0xdd58dbc67fa,0xbd941f48797,0x14a04bb22f39a,0x17959f22056d,0x4c9cd834767d,0xbd941f58bb5,0xbcce93c3ead,0x344bb872881d8,0x347485bf20af9,0xe66397dd59d,0x29d82246723,0xe138a7d5df9,0xbd941f487e1,0x344bb6468bc3d,0xbd964d0d4c3,0x10ad776649,0xbd96aa2d40a,0x86f73ef6e,0x10b34965a2,0xc0f3d87dee4,0x643ac3db3d3c,0xc0f06926ad5,0x643aacc5a79d,0xf4982ec0644,0x4fea262c230b7,0x683820551a29e,0x17959f402854,0x4c9cd8529964,0xbd941f53629,0xbcce8c24611,0xebb28389ecd3,0x5f939745a09,0xbd964b44cd0,0x10ad5ade56,0xbd941f4fe93,0x846c619f7,0x108a9b902b,0xbd96ab55030,0xbd96c399687,0x17c7531a7799,0xc06b74b9daa,0x17cf6ea50c36,0x17c7531aa0f2,0xc06b786918f,0xbdb9cca8b10,0xbdbb9c67422,0x17c8550f7de6,0xbff9db60f6c,0x36e65ca0f2,0xbda6c757bda,0xbd941f48799,0xd7681a59973,0x193f38ff07ff,0xbdc762bdf17,0x10628545b6c8,0x17c902f6f452,0xbdb1a5cf246,0xbd941f487e5,0xe6e74a9716f,0x17c7531ad88d,0x17c9a2607635,0x17c7531a4a00,0x17cf6e63ff19,0x4cd6a7767029,0x84f6f7d23,0xc06b70a9a85,0x17cf6e640911,0xbd941f48744,0xbcce7c84334,0xebec52adc398,0x58658f8d90ea,0x8d79458c395a,0xc2bf13e2a68,0xc2be88c3143,0x8d79230d533f,0x4c9d17fc2a12,0xbdc7eddd836,0x1cba49bfae038,0x17c736678cdc,0x17959f66c81f,0x4c9cd879392f,0xbddcc32ee31,0x17a6838c5cbd,0xebb283b08c9e,0x5f970862e78,0x8d79458c62b3,0xc2bf1791e4d,0xc2be8c72528,0x65263700c47b,0x1677a8582878b,0x8d79458c9a4e,0x8d79458c0bc1,0x8d7945942a8f,0x8d7922cc4622,0x8d9e540cd9a6,0xf55e8ac3777,0xcc4d7e207ef,0xcc4d7ea26bd,0xcc4cf382d98,0xbd941f48747,0x5113ae8f611da,0x6a1e342d6be0e,0x34b8b5602f481,0xfc20889975,0xfc2090b843,0x1677a62c2c1de]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_0 : LevelNA s7_T 6 s7_d_6_0 := levelStepA_fast (nl := 155) (nx := s7_x_5) (decHints s7_P 435 [0x1d260d9bd60d090b62619dd1d090b686,0xcaf1d6831d849610dda09666ca68ca22,0x70d8492e65982950d8800b5bd1dda666,0x841d8492e65969ea811b70d680d02d68,0xd68666ca09612d096490912d090d299,0x241d0914d9980d87b70d22d09fa0e991,0x2d84999fa696d8496da842d84966690d,0x99abd31d888b42d8888b0d097b0e0985,0x86dbbdf1d849dea8fb20d5b62d39d52d,0x930d280968c0d8492e64ba6db0fa0d99,0x1d5b5828874d09994a851d849995b999,0xd7951d2bfa884dc0f64d6b20b92d59d5,0x4d569da4d20d274b9a6db98fbb0d79a0,0x9628d6d8496998b2b44d79dc4d5c0d5b,0x281240da2d41dd6d99d4d21bd0d40d84,0x92e4d898e4d098b097b8091559bb5a2d,0x861d9b8b090e9bc98b09d99bc93c9128,0x2d5b8b59169a95b69881b71d5b698988,0xd9bc98883d2d2bbb3a12b892a2b0e89d,0xdd94966815d2b05d598294be6d380861,0xe2d2a8db089de2da99b1b0845d89d835,0x97a55d2f2d2f2d3bc92b6981dc9181d1,0xa0ffb61d35d55d09f6dc933855d803dd,0x3d5913d813d743f6d773e4771d45d75d,0xdd9d2d4b15d4bc2d58b59ebb2d2133a2,0xbd53de933d34acbd833d4937987bc981,0x82d]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_1 : List (List Nat) := decSt W_tab 365 [0xfc17debf1e,0x4f8bde455b445,0x108a9b18cd,0xc2bf0fd2743,0xc2be84b2e1e,0x8d7922cc501a,0xc2bf3df19d4,0x8d792e603bd0,0xec1183ee5731,0x8d6cc8a0020f,0x34a9fe2d53915,0xe17b51a122f,0xe17ac68190a,0xbd941f487e8,0x1cba49bfb0991,0x17c736a280c1,0x17959fa1bc04,0x4c9cd8b42d14,0xbde2040abb2,0xbd94366844a,0xbcef74eab1e,0xcb02e4c60e8,0x14a04bb22f35a,0xcb02e4c609a,0xcb02e547f68,0xcb025a28643,0xbd941f487a4,0xd0b1879029d,0xbd941f48751,0xbfe73351a99,0x17c72a8e894b,0xbd941f4914c,0xbfe73352494,0x17c72a8e9346,0xbd964bc754c,0xbd941f490df,0xbfe73352463,0xbd964b86033,0xbd94d887c95,0xbfe7ec91019,0x17c72a8e8930,0xbd941f548b2,0x17959f21cf78,0x17c72a8e88f7,0xbfe733554d8,0x4c9cd83422ac,0x14a04bb22f3af,0x17959f22235e,0x4c9cd834946e,0x14a04bb22f361,0x14a04bb2b122f,0x14a0498632dc2,0x14a29c9a3c146,0x17c72a8e89b7,0x1cba49bfb412c,0x17c736f1c8c0,0x17959ff10403,0x4c9cd9037513,0x1cba49bfab29f,0x1cba49c02d16d,0x1cba4793aed00,0x1cbc9aa7b8084,0x17c72a8e8964,0x17c72a8e8913,0x35bbdbac1f,0x17959f21b428,0x4c9cd8342538,0x17c72a8e935f,0x17c72a8e930e,0x35bbdbb61a,0x10ad6306d2,0x17c72a8e92f2,0x108a9b2265,0x17c72a8e92dd,0x35bbdbb5e9,0x17c73622749e,0x17959f21b9dc,0x4c9cd8342aec,0x10ad5ef1b9,0x17c736227ea8,0x10962f0e1b,0x17c736227e93,0x35c76fa19f,0x17c72a8f4ac5,0x4c9cd834404f,0x17959f21d044,0x1795a03621f5,0x17959f21d045,0x1798defd28ea,0x17959f21cf2a,0x4306ef236,0x17c72a8ec352,0x4c9cd83422b8,0x4c9cd887740e,0x35bbdbe65e,0x4c9cd83422b7,0x4c9de8ab5485,0x17c72a8e88e2,0xbda554dad2b,0xbcce7c8889c,0x17959f21f728,0xf5e2c81ad99,0xbcce7c8d874,0xbd941f486f7,0xbd941f4c146,0xbcce81b9e6a,0xebb2836b78a7,0x5f90e08b74d,0xbda554db726,0x850309b81,0xbcce7d6c37b,0x17959f303207,0xf5e2c81ada0,0xbcce7d71353,0x84f81cb19,0xbd94d96b75f,0x85267d2c3,0x10963d48f7,0xbd941f49118,0xebbedd97c3d8,0x17959f2fec2a,0xbcce7d67dc6,0xbcdf83f7ee1,0xbcce7d67dec,0xa54f9d70b4,0xbd941f490ca,0x4307d0f36,0xbdd69af5dcb,0x17a62108cc57,0xebb2836b7e5b,0x5f90e10d8f1,0xbd947c4a2ba,0x84c95be1e,0x10906b3452,0xbd94ddbc5a8,0xbd94d887cce,0xebbee92baf8e,0x17a62116fea8,0xbdde07cde24,0xbdd69bd9075,0xd61e3a3e7cf,0xbdd69bd906a,0xa55b315c6a,0xbd94d887c80,0x14b26421b4,0xbdab4f3614f,0xc173eb57cce,0xbd941f4c19e,0xebbedd97ba37,0xebbedd97f44d,0xbd941f0d584,0xbd94243cf0c,0xbd941f5c076,0x17959f7502fb,0xbdad4d54816,0xbd942b39db6,0xebbede56d340,0xbd941f53be2,0xbd94308fe97,0xbd941f5c1e3,0x35bbdbabee,0x108a9b186a,0x9b9c47cb3,0xbcce81b9bea,0xebb2836b7627,0x5f90e0526cd,0xbcce81b94bd,0xebb283bec77d,0xbcd58d241b8,0x846c1f0e8,0xbcce98775da,0x5f984d01e6b,0x9d9a6637a,0xbcdf83b6b8e,0xebb2836b7626,0x5f90e052560,0xebb393e2a7f4,0x846c65746,0x847da19fb,0xbd02a89b810,0x77d87f72816,0xbcce9897e43]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_1 : LevelNA s7_T 6 s7_d_6_1 := levelStepA_fast (nl := 155) (nx := s7_x_5) (decHints s7_P 419 [0x79833d85d2a0b07d39299d53d1a43d35,0xb52973d2ab201a73de928e9563db953d,0x28120b3b008f0d14d029b340d0965b51,0x6dd97a73d2237dc0d09627da2d42d682,0x7d67d8496ea27d257d47d99fafad97a9,0x3d679a5dfbd95db9d77debd83deb52d6,0xf57987d79aa7988b5d8eb0987d84968,0x5bc9b0d891d0cd57979aaa0d790bc5dd,0xbaa7db90b1bc5d54a62db9fbb982bb5d,0xdc0db7de0f5d5d09c9b6d81b91d54ab9,0xdf9da1d5501d5e9d2cd88d7d1cdc7d29,0xcda3d37d1ade5db4df7d0ad09c920d93,0x57d3ad22adf5d63d2b6ba7df0f683d23,0x995da5d06d59f983d7430d202adba91a,0x3de974b5d016d4cdc3d08d8c3da9d5b3,0x26d0b7b718d1bd3d6b5b7c1d91d18d8d,0x6d79aac1d28d5790eaa595adaaaa880b,0x3d5b69e946d97d38d11d01f50b29a1d3,0xa9ba856da7d8b395b26db989e938d6bd,0x3d56db9ba3bc1d5b90eba59a9ba5948d,0xab9896ad5cd7440df7d2b3b11d5b9a99,0x8db3d698958db989a3d7ade5da4ddb4e,0x225ea78d1b896cdf5d1a8ad4b9868d45,0x2988d566d8cd4ad2c0d25556d7cd36d,0xccd0b98dbcd0b88d9cd59f998da99b1b,0x9b8d8ecda8d01d9b48d8b1b19adf9dcd,0x3d1bb8dbadf9aadf3d5b69bb169695b6,0x9f8dfcde8d599b1b05929d8df911f1bf,0xdde8dcad5b69bb169a]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6 : List (List Nat) := (s7_d_6_0 ++ s7_d_6_1)
theorem s7_l_6 : LevelNA s7_T 6 s7_d_6 := (LevelNA_append s7_l_6_0 s7_l_6_1)
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 422 = s7_d_6.length := by decide +kernel
def s7_d_7 : List (List Nat) := decSt W_tab 365 [0xd9799a54c4b,0xc17475f5734,0xc2bf0f4fbaf,0x10e4f495110ce5,0x17c72a8e88f3,0x10e4c309a44d68,0xbcce7c85afc,0x17959f21c988,0x1131680ba40508,0x10e4f4951f4a88,0x17c72a9cc696,0xbd961d66d9c,0x10e4c31df22ecf,0xbccfc163c63,0x1795b36faaef,0xc17475f5751,0x10e4f495110d02,0x17c72a8e8910,0x10e4c309a476c1,0xbcce7c88455,0x17959f21f2e1,0xc17475f575e,0x113d30eb7af6e5,0x115ae492b99a4e,0x13f4b109f67c3b,0x113d30e5aefb7b,0x70037b2c7789,0xc176175427b,0x4eaa1bd401,0x113dda3a3105d7,0x70accfae81e5,0xc82b93656d8,0xba01dce85e,0xc17475f5725,0xc17476775f3,0x113d30c2ef35ce,0xc173eb57cce,0x113d30c2ef35f6,0xbd941f486f7,0x7003586cb1ee,0xdd59666424a,0x17c72a8e891d,0x10e4c309a4894a,0xbcce7c896de,0xe1393273849,0x84f8c04ca,0xc0f03921529,0x10e4f495112232,0x17c72a8e9e40,0x10e4c309c2ac31,0xbcce7e6b9c5,0x17959f402851,0x84f6f7cd7,0xbd96a807586,0xbd96a809edf,0xbda6c757bd3,0xbdb1a5cf23f,0x10e4f4bd9ccdeb,0x17c7531a49f9,0xbd96a8047ed,0x10e4fcd8e682f6,0xc06b70a908a,0x17cf6e63ff16,0xc2bf0f52c13,0x10e4c3496c3cdf,0x10e4c5730486ea,0x10e4f495113d49,0x17c72a8eb957,0xbd94dcd8ac9,0x10e4c309e94bfc,0xbcce80d5990,0x17959f66c81c,0xc2bf0f5556c,0x1131baba963ef8,0x115aa6b00e8fac,0x8d79458c0bba,0xcc4d7e207e8,0xfc2088996e,0xc2bf0f4fe7a,0xc2bf0fd1d48,0x115aa68d4ec9ff,0xc2be84b2423,0x8d7922cc461f,0xe17b511f35a,0x17c72a8ee2b0,0xbd94e087eae,0x10e4c30a243fe1,0xbcce8484d75,0x10e4f495110d24,0x12173225a5774c,0xcb02e4c6093,0x10e4f495119e3d,0x1298d2067d368a,0x10e4f495110cd6,0xbd964b44c83,0x10e4f495110cda,0xbd964bc6b51,0x10e4f495110ce9,0xbd941f486e4,0x10e4f495110cd4,0xbfe73351a68,0x17c72a8e8932,0x14a04bb22f35a,0x17c72a8f1a4b,0x1cba49bfab298,0x17c72a8e88e4,0x10ad5ade09,0x17c72a8e88e8,0x10ad62fcd7,0x17c72a8e88f7,0x108a9b186a,0x17c72a8e88e2,0x35bbdbabee,0xbd941f48700,0xbd941f48738,0x10e4c309a43805,0xbcce7c84599,0x17959f21b425,0xbd941f490fb,0xbd941f49133,0x84f77a553,0xbd941f490ca,0x846c5ac2e,0x108a9b2262,0xbd94d88728b,0x10e4c309a43db9,0xbcce7c84b4d,0x17959f21b9d9,0x84f73903a,0xbd94d887c80,0x8525997e4,0x10962f0e18,0x10e4c309a43585,0x10e4c309f786db,0xbd941f4c13f,0x10e4c309a43584,0x10e4c41a1b6752,0x10e4c309a43579,0xbd941f4871d,0xebbedd97b9dd,0x17959f21b14b,0xbcce7c84319,0xbcce81b946f,0xbcce7c84318,0xbcdf83f74e6,0xbcce7c8430d,0xa54f9d66b9,0xbd941f486cf,0x4306ed457]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelNA s7_T 7 s7_d_7 := levelStepA_fast (nl := 422) (nx := s7_x_6) (decHints s7_P 2507 [0xf1d58fda780288888eb394b71181e0,0x350d41118890d74088880d770d350d70,0x2d42d2621d14d032d320d21f41322d33,0xd090b80d696d60b60bd1d6686d6bb630,0xb2b7bda295b8062d08a0d090b6622d52,0x8291b059298ab5296b29b6d829a6d296,0xb032d3afa5b895af1d892b0e892c6d59,0x8490b62493449129d34817c6d3a895b6,0xa77193978872d0e497a497a49d984949,0xf9f904d343834de9e97072de9cbe90e8,0xecb051bfb59f95982949d3bf91a82d3b,0x8b2b3bb96a3a895a04d04d204d1b34d0,0xd26208874d740888c0d0000b44d0eeb0,0x88b4d849660bc0d6a4d26bb649630d94,0x1b05296b299b29d4d0e290b4b74dd5d0,0xdb084d1b3bb96b89d5dd5d240d599b29,0x4799861d74028e4d99a2d1e040d3a85a,0x5d470d815d30c2d8050d8b2d3e6d8140,0x490bc0d6e2d68f80d2e0d99cb30d0882,0xf02d888f2d88f81dd90978f097ac9c2d,0x8f13d29975d7b098b4999e4d86f6d098,0xd49b2d09807d609b8f649ea6998823da,0x863d09e8f4985d6d8f09c8f0925d4917,0x935d49cb64d6f8f41d9975d99f4d0888,0xb4931866b288895d19f8db75d67d09f0,0x496998891d29fc5d99e0d027b09392b8,0x939f09a7d4915d4905d0993d697d6096,0xd748888d7d0959f49c7d6b7d2e0d49f0,0x5d740796b3b6b5b5b81d7744801d0001,0x70b96b3b6b5b5bf2de90a1e71939788e,0xd8d3d02916d0e7d03d74d9908888f5d,0x8d79fe5d057b3ba5dfb59db6961d69f9,0xad029391931d0d36d6b37d990c3d85b7,0xad99fa3d07b4bebcb92d2989f12d2284,0xb9b1d8984d5aa9ffa6b26b20e993b4b3,0x6d99e3d3919380202b4b06db9fb3d03b,0x6de0d66bb649699848d740266d99b7d5,0xb208ad081dd849668a2d67ad68e3d666,0x9bb2556b299bab52988d2968d61d48db,0x8d814288acd8998d19381114045599b2,0x8d331144898f3d2e33e11e41e311188a,0xa4b739cad39b3e8d191939719f8d898c,0x9bd8b1e0969b3f3d2c951f119d392dd0,0x9c98b09cad81f71f61fbad9bc998dc9,0xbbd694b2dda1f3ba8d694b81abd1891f,0x59698b591d8d5bbb58b0e5929b1f5969,0xa119dc1ff8db989b8dbb0e3a0e8923dd,0xb330089d8d1f1e9b3e35e03ddb989bb3,0xa14ead3822f1e1334112f89d8f1f399,0xd8dd30a147dd2300dc9f1e1334185dd3,0x88b0f9b388832f29dd39119331d9f000,0xdd1f00d80af9b3887b9dd3912332e9f0,0x9e1fbb6490926b42f39dd1af197dd1f3,0x2fd9d94af3af2afeadb2fbad9bc9b2dd,0x72e405aff0d4448c2fd9d97a09dd90b3,0x3c0f9b38bddf0d74109d7992ff0d39d7,0xa9d2fa91aadda962f6af5ddc8df1f00d,0xa2f7af8ddd8d5b69a902f6b29f95969d,0xa6a3a00d00d200d00dcdda9a91abdd15,0x1d59d12a72f8af6ddf8db9892a12f2a5,0x39b31fdd38ddd14379d31131cdd2a2ab,0x99b9b0e496327b214dd3399af1e2f22f,0xa1939880edc99b492b79dc9f2fead2c,0xd5b1380bd0a0a8a14bddd9bb90a8a8a7,0xbb15dd5695b69f99b2913f36931a5bed,0xb1fdd896dd2b896a6b0e8921b0bd6969,0xe8d9a384bd14233bd311310b1bd8989d,0x2ed71f7a6c2d22d22b3bd1aaf23f3181,0x3329a4933f07a884ed7a3edd90979dc9,0xb339abaf88ed37ed9a76d12fbe939193,0xd276d53fe923f7b3e3daf49d2d49caf7,0xedf0d71e40448eaf8863f7b33cbd499e,0x21f190be947df0d8aed41795b7edf0d3,0xe9bede9aed1e95b8ede94bcbddde9e97,0xfeb2920debd1691a19b6ededd9a13ced,0xab9d1abed1a5bd156b43f6bfb591eda1,0x47d13bb9fdd89c1f9b5a32d9a29a29a9,0x39ed9afbd39190a121404b1d0bcedb1d,0x9c9376d3c99b9b0e4969a0bf873f1423,0x70a193988eedc99b493bd0cd37ddfbdc,0x14af9d0a0a8a2eedb9e94bd73f0a8a8a,0x69f99bab569e0f696bd1eddedcb21f0f,0x997ad1cdf6d1cd5f9d6969f92558dd5b,0xd9993d2bf023919318694d1bf42d2e0d,0xad276d0cda3fa3f998893f3bf83f266,0x49f0d4798b3f00fd6b613d83f0281ad0,0xab26b19db79887bd5bf20eeb09a9d7fb,0xeede90afb0923d93f74a6b19cbfb0939,0xf2539193101f028d24a881b7bd284a4a,0xfd8bf1fd255c3f57bf5fed51dd33d56b,0xbbb568d2cdbb2254fd253fd8228d2552,0x6bb6496558bdabf08d259bffb1b56bdd,0xda4dd3f6bbf96d87cd84966abe2d6d3f,0x68885cdcbfe3f7b53d67d2d9097ac953,0x2d889cdc99b492ed04fc9b2f9b9b0e49,0x4f7accd7a2d909f2f04fc961f7a617d5,0x6e3f60964966834f66dbf6096c97a882,0x9d096854f611f609649844f849cb81d6,0xfd090cf4926fbf09ebf093ed49ccd490,0x9d90909d90909d909d909d909688886,0x909d909d909d909d9884f1cf09d909d9,0xd092d9cb0ed2b9cdcbf2d095cd0972d0,0x3d2b7cd225d9097ac92cf688881b3b6f,0x558acf88883bb4f5cf64f2b3cf2bbcd7,0xecfcbfbc2f91fdb55db4d6bccf6ba0d2,0x7ac9e4f687b2b84f2b0df5b44f2c3fcb,0xafd4df7fdcb2dfcbfad03dc4d225d909,0xad2b8cd6b7df6bb0d25585df88881b6b,0xb9fd3bbdf6b5fd2efd2b9df2b14faddd,0x1d020ad3939edf1933ddf8001d4b0b3,0xf0ad3919312798ffd740d0dfcd1ad34f,0xd7900f00781c7955f74023cd3b0f7dfd,0xf7b592969865f2929c1d5fde5d2929ff,0x5b1b1edb210f59cb0aa7b59299bab555,0x3c410f3aeb0b3d5a3a5a85a5a45f3bb9,0xddb3f54f00790fdd81c7c81c7333c423,0x40792ad000091c0fd7744885f74000f0,0xb70718d6fd7bd18d8aaed8abe779a5f7,0x798c5fa9d7f0d40a3d40f18d88b5f8a4,0x3c5aa8fd08d7fdac2c595bd9b2985f79,0x9f906faaf5f043c59e5f9b2983b20f93,0xf951b016faa597bf9bdd5929a5f7b592,0xa5a95f5a3a5a9b6e7960faa30f59a33c,0x40f3ab33c6a23b079bc2c3a47d6a59d3,0xbe9abe90aabe9abe90a7e9eb19394b1b,0xdfb59592bb939191939826f8a194fe9a,0xfb59fb1b5fb598b592946ffb5959a99f,0x9b93bb98b93b1efb270f543c5919fb59,0xabe9abe9e970f643c3a193bb93bb93bb,0xf4cd38d8af5d0babe9abe9abe9e9abe9,0xf7193976f38d8fbb5f8a19fb1e938da4,0xafdbed0bd78d59593b4ab9896fe90a86,0x6fba888b6f5959a94beb20f5babfd8bd,0x1907fbaf9dba5934d5959fb59fb59a9f,0xb4a4a84a84a0eb990fba3b9b30f1b57b,0xb19b9ced1bd06d3a44d3ab93bb93bb94,0xf29827f581b1c753c5b2b3b9b40f3b23,0x7b1cc3d2905f29c53c6b1c16d0b27ff4,0x8b15f3fde4f28b1c029391919d53c311,0x867f25f698967f51a857fd6d86fc43c0,0x3d25391931fb1c04fd5535f69463c1a8,0x63cb977f89837f5596fd43cc5f2528dd,0xf87f5efd5ec2cfa2c5ebd13f526dd4d2,0xb1d8957f5a1e51c1ccfd825a6fe43cd5,0xf43c50f5fc2c0b2cb9d2bd11d40d3bb9,0x97f5529292c1c6b2929863c9b292980f,0xc6988c7f2997fb7f599b1b01e29a7f29,0xcffd65fd0d5ac1ca9f63c59e63c1a9c1,0xf7f556969cc1c5b69699b29e7fb6f053,0x291a28f69f7f18fc6f69bb11e6908f69,0xf1a1ae5f353d1ca9873c590e1a1d1ceb,0x353cf5f1e5c7ffb59db695d1c2938fd6,0x556b4f1c6bb6d0b473c0b5b1ba7f5e6f,0xd055bb46fbb743c06f75f24e569db1f5,0x87f5efdfb59db6917fbb2255391931d0,0x73c3b2b4bb7f3e5dfd55507f553c16f5,0x3c60f10f2555cdd3dd6b5f1c6bc6d3b5,0xcb70fcb84]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_x_7 := toC16 s7_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_7 : 149 = s7_d_7.length := by decide +kernel
def s7_d_8 : List (List Nat) := decSt W_tab 365 [0xbd941f486e0,0xbd94202c483,0xbd941f486fd,0xc17475f571e,0xbd941f4870a,0xbd941f49c2d,0xbd96a8047e6,0xbd941f4b744,0xc2bf0f4fe73,0xbd941f4e09d,0xbd964b44c7c,0x10ad5ade02,0xbd941f486d1,0x84f6f7c8a,0xbd941f486d5,0x84f779b58,0xbd941f486cf,0x846c5a233,0x108a9b1867]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_8 : LevelNA s7_T 8 s7_d_8 := levelStepA_fast (nl := 149) (nx := s7_x_7) (decHints s7_P 798 [0xd117180021d2e08002000d1d00039000,0x80031d89810d77181e0898e1d1e71160,0xf1d72343334333193341341341404040,0x3000fb04d8880d733314004d8ab04d7,0x1e0d5d812d1e73e40090d3e020003900,0x4d090d007c8d0421d032dd5d822d7744,0x39ead4b74dd73b4396d1486d442d4991,0x24d739d472d0299888a6d9988852d0b7,0x2214d3e0c0d00039000300054d998888,0x480122851d77441e0230d22277221e42,0x109d1192d811211174d1112e4197b411,0xd898b4d1981e14489894d191984d1981,0x92d81100d442d433d6d30339419371d0,0xd333a2d33969d1939d2f19340d13d4d1,0x5d00d8e6d3339193171d400d8f4d23e4,0xd11c2d11d4d112111391114e41148010,0x81d898845d0a1e14489825d0ad2d0a15,0xd1c2d11309d19a4330386d451f4360d1,0x4238f6d339a803dfb7b3319355d7b3f2,0x11222e411480107d9a338823d7b3113d,0x7d2220afad222f2d1140d1153d111391,0x7d027d4bf8d4be1d228885d0a1e14421,0xb25d383d167d8b94d2230d20b7b12d83,0xd2e2911c26b0bd39121c1999d2217d26,0xfa8c9d4be8d4bca2288888a5d85bd877,0xd8b7d6b1bd8ded6b35d893d8ba4d0b7b,0x20e5d000f7d0000b0008088888d7d8fe,0x79ab77d1e73e43b00072d00070004000,0x3d471d403ad078d0704f5d798a3d7744,0x798806d71ad42079ab95d7b75ed7ab41,0xe4b77219390e1939193810e0b019d3d,0xd390e19390e19e9abe98b390e4b1e739,0x391939193936db98c1d2ade977b9aba5,0xaab87d4a4b9b45d8b724d780d7193919,0xd37ad18866d08e3d4a882b2b06d72194,0x22d5bcad5b10d228ad581dd394fd193f,0xd53b88b82bd53b88b87b9bb4d54b8eb8,0x8888d52bc1d2b7bd4ba3d55aba1dab91,0xd9bc4d564d5b2dd5bda41f5a8d858d88,0xe2f3d52b11d2b1fd4bb3d2b8d59ed573,0x229b4bd9b7b9bab54d32d5b19d5b31d6,0x6b7b2b36d2b08d4bf5d]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
def s7_x_8 := toC16 s7_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_n_8 : 19 = s7_d_8.length := by decide +kernel
def s7_d_9 : List (List Nat) := decSt W_tab 365 [0x84f6f7c83]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_9 : LevelNA s7_T 9 s7_d_9 := levelStepA_fast (nl := 19) (nx := s7_x_8) (decHints s7_P 31 [0x870d288a0d2888810d28860d820d8d1d,0x22d288841d872d802d2]) s7_cfg s7_l_8 s7_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowNA s7_R s7_T 10 := lowSearchA s7_B s7_l_9 (by decide +kernel)

def s8_T : Nat := 255020220199601034
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOKA s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SlicePropA s8_R s8_T (12297829382473034410,5,[1,2,3]) := mkSliceA (w := 1) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SlicePropA s8_R s8_T (1085102592571150095,4,[0,3,1]) := mkSliceA (w := 0) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceDA := [(12297829382473034410,5,[1,2,3]),(1085102592571150095,4,[0,3,1])]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SlicePropA s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(0,0,2)]),(1,[]),(0,[(2,0,0)]),(0,[(2,1,0)]),(0,[(2,2,0)])]
def s8_t : TabsA := (s8_C.map (mkCutA s8_Z),[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsPA s8_R s8_T s8_t := mkTabsPA (cutsGoodA s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,128,256,512]
def s8_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfgA s8_R s8_T s8_E s8_t 7 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 := mkDagCfgA s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,3,0,7,8,10,14,15,16,9,11,12,13,4,5,6],[2,17,18]]
def s8_d_4 : List (List Nat) := decSt W_tab 365 [0x45980002,0xbb67949,0xba2264e,0x2b840bf7,0xdefaef7,0xb9a451d,0xb9e1a35,0xb9e1a18,0x2ec20f3,0xe8421c2,0xb9a06c0,0x2f0338c]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelNA s8_T 4 s8_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelNA_nil s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 12 = s8_d_4.length := by decide +kernel
def s8_d_5 : List (List Nat) := decSt W_tab 365 [0x10b326d96c,0xbb67c1f,0x108a9b48ca,0x63399b8ff9,0x464c307282,0x108a9b1854,0xb9a038b,0xba22536,0x108a9b1855,0x2f02c11]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelNA s8_T 5 s8_d_5 := levelStepA_fast (nl := 12) (nx := s8_x_4) (decHints s8_P 34 [0x62b00b1861b0593b413b37b808842322,0x873b05ab7980b]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 10 = s8_d_5.length := by decide +kernel
def s8_d_6 : List (List Nat) := decSt W_tab 365 [0xb9a0661]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelNA s8_T 6 s8_d_6 := levelStepA_fast (nl := 10) (nx := s8_x_5) (decHints s8_P 17 [0x886189b006b1888314e0]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowNA s8_R s8_T 7 := lowSearchA s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 12442509728149187756
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOKA s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceDA := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SlicePropA s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : TabsA := (s9_C.map (mkCutA s9_Z),[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsPA s9_R s9_T s9_t := mkTabsPA (cutsGoodA s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,128]
def s9_QM : List Nat := [1,2,16,64]
def s9_C16 := toC16 s9_t.cuts
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfgA s9_R s9_T s9_E s9_t 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 := mkDagCfgA s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := decSt W_tab 365 [0x20f8d]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelNA s9_T 3 s9_d_3 := levelStepA_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelNA_nil s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowNA s9_R s9_T 4 := lowSearchA s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 9867537350239750384
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOKA s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SlicePropA s10_R s10_T (12297829382473034410,4,[1,2,3]) := mkSliceA (w := 1) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceDA := [(12297829382473034410,4,[1,2,3])]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SlicePropA s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : TabsA := (s10_C.map (mkCutA s10_Z),[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsPA s10_R s10_T s10_t := mkTabsPA (cutsGoodA s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,32,64,128,2048,32768]
def s10_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfgA s10_R s10_T s10_E s10_t 1 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 := mkDagCfgA s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := decSt W_tab 365 [0xb9a0661]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelNA s10_T 4 s10_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelNA_nil s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowNA s10_R s10_T 5 := lowSearchA s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 9259681211494760192
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,0,8),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOKA s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SlicePropA s11_R s11_T (12297829382473034410,5,[1,2,3,4]) := mkSliceA (w := 1) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceDA := [(12297829382473034410,5,[1,2,3,4])]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SlicePropA s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : TabsA := (s11_C.map (mkCutA s11_Z),[],[8,15,23],[0,7,19,21,24])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsPA s11_R s11_T s11_t := mkTabsPA (cutsGoodA s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [256,32768,8388608]
def s11_QM : List Nat := [1,128,524288,2097152,16777216]
def s11_C16 := toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfgA s11_R s11_T s11_E s11_t 1 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 := mkDagCfgA s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5 : List (List Nat) := decSt W_tab 365 [0x84f6f7c83]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelNA s11_T 5 s11_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s11_P 3 [0]) s11_cfg (LevelNA_nil s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowNA s11_R s11_T 6 := lowSearchA s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 48078937664442250
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOKA s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SlicePropA s12_R s12_T (3689348814741910323,7,[0,4,2,3]) := mkSliceA (w := 0) s12_B s8_B s8_L (by decide +kernel)
def s12_Z : List SliceDA := [(3689348814741910323,7,[0,4,2,3])]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SlicePropA s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : TabsA := (s12_C.map (mkCutA s12_Z),[],[1,7,8,14,21],[0,5,6,12,20,24,29,30])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsPA s12_R s12_T s12_t := mkTabsPA (cutsGoodA s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,128,256,16384,2097152]
def s12_QM : List Nat := [1,32,64,4096,1048576,16777216,536870912,1073741824]
def s12_C16 := toC16 s12_t.cuts
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfgA s12_R s12_T s12_E s12_t 1 255 5 8 256 4311810305 1099511627775 s12_PM s12_QM s12_C16 := mkDagCfgA s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_7 : List (List Nat) := decSt W_tab 365 [0x84f6f7c83]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelNA s12_T 7 s12_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x11fe0]) s12_cfg (LevelNA_nil s12_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowNA s12_R s12_T 8 := lowSearchA s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 994551217227914
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOKA s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SlicePropA s13_R s13_T (1085102592571150095,7,[0,1,3,4]) := mkSliceA (w := 0) s13_B s8_B s8_L (by decide +kernel)
def s13_Z : List SliceDA := [(1085102592571150095,7,[0,1,3,4])]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SlicePropA s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : TabsA := (s13_C.map (mkCutA s13_Z),[],[1,7,11,16],[0,5,6,9,10,18,20,23,24,27])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsPA s13_R s13_T s13_t := mkTabsPA (cutsGoodA s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,128,2048,65536]
def s13_QM : List Nat := [1,32,64,512,1024,262144,1048576,8388608,16777216,134217728]
def s13_C16 := toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfgA s13_R s13_T s13_E s13_t 1 1023 4 10 1024 1074791425 1099511627775 s13_PM s13_QM s13_C16 := mkDagCfgA s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_7 : List (List Nat) := decSt W_tab 365 [0x84f6f7c83]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelNA s13_T 7 s13_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x12fe0]) s13_cfg (LevelNA_nil s13_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowNA s13_R s13_T 8 := lowSearchA s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 12465028069888666876
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOKA s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceDA := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SlicePropA s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : TabsA := (s14_C.map (mkCutA s14_Z),[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsPA s14_R s14_T s14_t := mkTabsPA (cutsGoodA s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s14_QM : List Nat := [1,2,256,512,4096,16384]
def s14_C16 := toC16 s14_t.cuts
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfgA s14_R s14_T s14_E s14_t 0 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 := mkDagCfgA s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_4 : List (List Nat) := decSt W_tab 365 [0xb9a0661]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelNA s14_T 4 s14_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelNA_nil s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowNA s14_R s14_T 5 := lowSearchA s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 9867668192123486192
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOKA s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SlicePropA s15_R s15_T (12297829382473034410,5,[1,2,3,4]) := mkSliceA (w := 1) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceDA := [(12297829382473034410,5,[1,2,3,4])]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SlicePropA s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : TabsA := (s15_C.map (mkCutA s15_Z),[],[4,8,13,21,31],[0,1,24,29])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsPA s15_R s15_T s15_t := mkTabsPA (cutsGoodA s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,256,8192,2097152,2147483648]
def s15_QM : List Nat := [1,2,16777216,536870912]
def s15_C16 := toC16 s15_t.cuts
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfgA s15_R s15_T s15_E s15_t 1 15 5 4 16 69905 1048575 s15_PM s15_QM s15_C16 := mkDagCfgA s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_5 : List (List Nat) := decSt W_tab 365 [0x84f6f7c83]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelNA s15_T 5 s15_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelNA_nil s15_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowNA s15_R s15_T 6 := lowSearchA s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 776882790012029640
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOKA s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SlicePropA s16_R s16_T (12297829382473034410,4,[1,3,2]) := mkSliceA (w := 1) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SlicePropA s16_R s16_T (14757395258967641292,4,[0,2,3]) := mkSliceA (w := 2) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceDA := [(12297829382473034410,4,[1,3,2]),(14757395258967641292,4,[0,2,3])]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SlicePropA s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s16_t : TabsA := (s16_C.map (mkCutA s16_Z),[[0,2],[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsPA s16_R s16_T s16_t := mkTabsPA (cutsGoodA s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,64,128,512,2048]
def s16_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfgA s16_R s16_T s16_E s16_t 2 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 := mkDagCfgA s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3]]
def s16_d_4 : List (List Nat) := decSt W_tab 365 [0x2f02c11]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelNA s16_T 4 s16_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelNA_nil s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 1 = s16_d_4.length := by decide +kernel
def s16_d_5 : List (List Nat) := decSt W_tab 365 [0xb9a0661]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelNA s16_T 5 s16_d_5 := levelStepA_fast (nl := 1) (nx := s16_x_4) (decHints s16_P 6 [0x888080]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowNA s16_R s16_T 6 := lowSearchA s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 12306273760625339080
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOKA s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceDA := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SlicePropA s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : TabsA := (s17_C.map (mkCutA s17_Z),[],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsPA s17_R s17_T s17_t := mkTabsPA (cutsGoodA s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [8,64,128,512,2048,8192,32768]
def s17_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384]
def s17_C16 := toC16 s17_t.cuts
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfgA s17_R s17_T s17_E s17_t 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 := mkDagCfgA s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_4 : List (List Nat) := decSt W_tab 365 [0xb9a0661]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelNA s17_T 4 s17_d_4 := levelStepA_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelNA_nil s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowNA s17_R s17_T 5 := lowSearchA s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 9847948107477348512
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,25,27),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOKA s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SlicePropA s18_R s18_T (17361641481138401520,6,[0,1,3,4]) := mkSliceA (w := 4) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SlicePropA s18_R s18_T (3689348814741910323,6,[0,2,3,4]) := mkSliceA (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SlicePropA s18_R s18_T (12297829382473034410,5,[1,2,4,3]) := mkSliceA (w := 1) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SlicePropA s18_R s18_T (2459565876494606882,4,[2,4,3]) := mkSliceA (w := 1) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SlicePropA s18_R s18_T (12249977906276641280,4,[1,2,4]) := mkSliceA (w := 9) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SlicePropA s18_R s18_T (18374966859414961920,5,[0,1,2,4]) := mkSliceA (w := 8) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SlicePropA s18_R s18_T (14699973487531969536,4,[0,2,4]) := mkSliceA (w := 10) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SlicePropA s18_R s18_T (14757395258967641292,5,[0,2,3,4]) := mkSliceA (w := 2) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceDA := [(17361641481138401520,6,[0,1,3,4]),(3689348814741910323,6,[0,2,3,4]),(12297829382473034410,5,[1,2,4,3]),(2459565876494606882,4,[2,4,3]),(12249977906276641280,4,[1,2,4]),(18374966859414961920,5,[0,1,2,4]),(14699973487531969536,4,[0,2,4]),(14757395258967641292,5,[0,2,3,4])]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SlicePropA s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,3),(2,4,0)]),(1,[]),(0,[]),(0,[(0,2,3)]),(2,[]),(3,[]),(0,[(2,0,0)]),(4,[]),(5,[]),(1,[(2,2,0)]),(0,[(2,2,0)]),(6,[]),(7,[]),(1,[(2,3,0)]),(0,[(2,3,0)])]
def s18_t : TabsA := (s18_C.map (mkCutA s18_Z),[[]],[5,7,12,14,17,19,27,31],[1,6,10,16,20,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsPA s18_R s18_T s18_t := mkTabsPA (cutsGoodA s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [32,128,4096,16384,131072,524288,134217728,2147483648]
def s18_QM : List Nat := [2,64,1024,65536,1048576,33554432,67108864,268435456,536870912,1073741824]
def s18_C16 := toC16 s18_t.cuts
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfgA s18_R s18_T s18_E s18_t 15 1023 8 10 1024 (ofL [1127000493261825,1025]) (ofL [1152921504606846975,1048575]) s18_PM s18_QM s18_C16 := mkDagCfgA s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[1,2,4,7,13,5,16,8,17,15,6,10,18,14,19,20],[0,3,9,11,12]]
def s18_d_5 : List (List Nat) := decSt W_tab 365 [0xbd941f486e4,0x108a9b2262,0x4306ed457,0x84f779c2b,0x108ceaa7c2,0x10962f1ffb]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelNA s18_T 5 s18_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s18_P 1 [0x89]) s18_cfg (LevelNA_nil s18_T 4) rfl rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_5 : 6 = s18_d_5.length := by decide +kernel
def s18_d_6 : List (List Nat) := decSt W_tab 365 [0xbd941f4870a,0xbd964b44c7c,0x84f6f7c8a,0x846c5a233,0xbd941f486e1,0x108a9b1867]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelNA s18_T 6 s18_d_6 := levelStepA_fast (nl := 6) (nx := s18_x_5) (decHints s18_P 37 [0xbc95b392b3080b37688508582ab88080,0x1b84604483b844]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_6 : 6 = s18_d_6.length := by decide +kernel
def s18_d_7 : List (List Nat) := decSt W_tab 365 [0x84f6f7c83]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelNA s18_T 7 s18_d_7 := levelStepA_fast (nl := 6) (nx := s18_x_6) (decHints s18_P 25 [0x888b71800bb2762e85e029b2318000]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowNA s18_R s18_T 8 := lowSearchA s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 9223522165289158794
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOKA s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SlicePropA s19_R s19_T (12297829382473034410,7,[1,2,3,4]) := mkSliceA (w := 1) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceDA := [(12297829382473034410,7,[1,2,3,4])]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SlicePropA s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : TabsA := (s19_C.map (mkCutA s19_Z),[],[1,7,11,31],[0,5,9,17,23,27,29,30])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsPA s19_R s19_T s19_t := mkTabsPA (cutsGoodA s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,128,2048,2147483648]
def s19_QM : List Nat := [1,32,512,131072,8388608,134217728,536870912,1073741824]
def s19_C16 := toC16 s19_t.cuts
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfgA s19_R s19_T s19_E s19_t 1 255 4 8 256 16843009 4294967295 s19_PM s19_QM s19_C16 := mkDagCfgA s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_7 : List (List Nat) := decSt W_tab 365 [0x84f6f7c83]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelNA s19_T 7 s19_d_7 := levelStepA_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x10fe0]) s19_cfg (LevelNA_nil s19_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowNA s19_R s19_T 8 := lowSearchA s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 11683360133545394176
def s20_R : List Nat := [0,1,2,3,4,5]
def s20_E : List (Nat × Nat × Nat) := [(0,20,21),(1,20,22),(2,16,20),(3,16,24),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOKA s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SlicePropA s20_R s20_T (18446462603027742720,10,[0,2,3,1,5]) := mkSliceA (w := 16) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SlicePropA s20_R s20_T (361700864190383365,7,[4,1,3,5]) := mkSliceA (w := 0) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SlicePropA s20_R s20_T (23925738098196565,7,[4,1,2,5]) := mkSliceA (w := 0) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SlicePropA s20_R s20_T (14757395258967641292,6,[0,2,3,4,5]) := mkSliceA (w := 2) s20_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SlicePropA s20_R s20_T (1085102592571150095,8,[4,0,3,5,1]) := mkSliceA (w := 0) s20_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SlicePropA s20_R s20_T (6148914691236517205,8,[4,1,2,3,5]) := mkSliceA (w := 0) s20_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SlicePropA s20_R s20_T (281470681743360,7,[0,2,3,1]) := mkSliceA (w := 32) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SlicePropA s20_R s20_T (12297829382473034410,6,[2,3,4,5,1]) := mkSliceA (w := 1) s20_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SlicePropA s20_R s20_T (17361641481138401520,8,[0,3,4,1,5]) := mkSliceA (w := 4) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SlicePropA s20_R s20_T (18374966859414961920,8,[0,2,4,1,5]) := mkSliceA (w := 8) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SlicePropA s20_R s20_T (71777214294589695,8,[4,0,2,5,1]) := mkSliceA (w := 0) s20_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SlicePropA s20_R s20_T (23925373025976320,5,[1,2,5]) := mkSliceA (w := 16) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_12 : SlicePropA s20_R s20_T (18446462598732840960,7,[0,2,3,1]) := mkSliceA (w := 48) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_13 : SlicePropA s20_R s20_T (281470681808895,8,[5,0,2,3,1]) := mkSliceA (w := 0) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_14 : SlicePropA s20_R s20_T (361695345157406720,5,[1,3,5]) := mkSliceA (w := 16) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceDA := [(18446462603027742720,10,[0,2,3,1,5]),(361700864190383365,7,[4,1,3,5]),(23925738098196565,7,[4,1,2,5]),(14757395258967641292,6,[0,2,3,4,5]),(1085102592571150095,8,[4,0,3,5,1]),(6148914691236517205,8,[4,1,2,3,5]),(281470681743360,7,[0,2,3,1]),(12297829382473034410,6,[2,3,4,5,1]),(17361641481138401520,8,[0,3,4,1,5]),(18374966859414961920,8,[0,2,4,1,5]),(71777214294589695,8,[4,0,2,5,1]),(23925373025976320,5,[1,2,5]),(18446462598732840960,7,[0,2,3,1]),(281470681808895,8,[5,0,2,3,1]),(361695345157406720,5,[1,3,5])]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SlicePropA s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_14
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,3),(0,3,4),(0,0,6),(2,5,0),(1,8,7)]),(0,[(1,0,3),(0,3,4),(2,6,0),(1,7,0),(0,8,1)]),(0,[(1,0,3),(0,3,4),(2,5,0),(1,7,0),(0,8,1)]),(1,[]),(0,[(0,3,4),(0,1,2),(1,1,2),(2,3,0),(0,8,7)]),(2,[]),(0,[(0,3,4),(2,3,0),(1,6,0),(0,7,1),(0,7,2)]),(2,[(2,1,0),(0,4,2)]),(0,[(0,1,2),(1,1,2),(2,3,0),(1,7,5),(0,8,6)]),(3,[(0,1,2)]),(4,[(2,2,0),(1,5,4)]),(1,[(2,3,0)]),(1,[(2,1,0)]),(0,[(0,1,2),(1,1,2),(2,3,0),(1,7,5),(1,7,4)]),(1,[(2,1,0),(2,3,0)]),(2,[(1,2,3),(0,1,4)]),(1,[(2,3,0),(0,4,0)]),(2,[(2,3,0)]),(2,[(2,1,0),(2,3,0)]),(0,[(0,0,3),(1,0,3),(0,3,4),(2,7,0)]),(0,[(0,0,3),(1,0,3),(0,3,4),(2,6,0)]),(2,[(2,1,0)]),(0,[(0,0,3),(1,0,3),(2,6,0),(1,7,5)]),(5,[]),(3,[]),(6,[(2,3,0)]),(0,[(1,0,3),(0,0,1),(1,3,1),(0,3,4)]),(0,[(1,0,3),(0,0,1),(0,3,4),(1,7,1)]),(0,[(1,0,3),(0,0,1),(0,3,4),(1,5,1)]),(0,[(1,0,3),(0,0,1),(0,3,4),(2,7,0)]),(0,[(1,0,3),(0,0,1),(0,3,4),(2,5,0)]),(5,[(2,1,0)]),(7,[]),(0,[(1,0,3),(0,0,4),(0,3,4),(2,7,0)]),(0,[(1,0,3),(0,0,4),(0,3,4),(2,5,0)]),(0,[(1,0,3),(0,3,4),(2,0,0),(0,7,3)]),(6,[]),(8,[]),(9,[]),(0,[(1,0,3),(0,3,4),(2,6,0),(0,7,5)]),(1,[(0,1,3)]),(2,[(0,1,3)]),(0,[(1,0,3),(0,3,4),(2,3,0),(1,7,0)]),(4,[]),(10,[]),(0,[(1,0,3),(0,3,4),(2,5,0),(1,7,6)]),(0,[(1,0,3),(0,3,4),(0,0,6),(2,6,0)]),(0,[(1,0,3),(0,3,4),(0,0,6),(2,5,0)]),(0,[(1,0,3),(0,3,4),(1,1,2),(0,5,7)]),(0,[(1,0,3),(0,3,4),(2,0,0),(0,7,6)]),(0,[(1,0,3),(0,3,4),(2,0,0),(0,7,4)]),(0,[(1,0,3),(0,3,4),(2,0,0),(2,6,0)]),(0,[(1,0,3),(0,3,4),(2,0,0),(2,5,0)]),(0,[(1,0,3),(0,3,4),(2,6,0),(1,7,0)]),(0,[(1,0,3),(0,3,4),(2,6,0)]),(0,[(1,0,3),(0,3,4),(2,6,0),(2,5,0)]),(0,[(1,0,3),(0,3,4),(2,6,0),(2,2,0)]),(0,[(1,0,3),(0,3,4),(2,5,0),(1,7,0)]),(0,[(1,0,3),(0,3,4),(2,5,0),(2,2,0)]),(0,[(1,0,3),(0,3,4),(2,2,0),(2,1,0)]),(0,[]),(0,[(2,0,0),(2,3,0)]),(0,[(1,0,3),(0,5,4),(2,0,0),(2,3,0)]),(6,[(2,0,0)]),(0,[(1,0,3),(0,5,4),(2,0,0),(2,6,0)]),(0,[(2,0,0),(2,4,0)]),(0,[(1,0,3),(0,5,4),(2,3,0),(2,6,0)]),(0,[(2,3,0),(2,2,0)]),(0,[(1,0,3),(0,5,4),(2,3,0),(2,2,0)]),(0,[(2,3,0),(2,4,0)]),(0,[(1,0,3),(0,5,4),(2,6,0)]),(6,[(2,2,0)]),(0,[(1,0,3),(0,5,4),(2,6,0),(2,2,0)]),(0,[(2,2,0),(2,1,0)]),(0,[(1,0,3),(0,5,4),(2,2,0),(2,1,0)]),(0,[(2,2,0),(2,4,0)]),(5,[(2,4,0)]),(1,[(2,2,0)]),(3,[(0,0,1)]),(0,[(1,0,3),(2,3,0),(1,6,0),(0,7,1)]),(9,[(2,3,0)]),(0,[(1,0,3),(2,3,0),(1,6,4),(0,5,7)]),(0,[(1,0,3),(2,5,0),(1,6,0),(0,7,1)]),(11,[]),(12,[]),(0,[(0,0,1),(1,5,3),(0,3,4),(2,7,0)]),(0,[(0,0,2),(1,5,3),(0,3,4),(2,6,0)]),(0,[(2,3,0)]),(0,[(0,0,1),(1,5,3),(0,6,4),(2,3,0)]),(13,[]),(0,[(0,0,2),(1,5,3),(0,6,4),(2,7,0)]),(10,[(1,4,2)]),(8,[(2,3,0)]),(2,[(1,1,2),(2,1,0)]),(0,[(0,0,1),(0,3,4),(2,3,0),(1,7,5)]),(5,[(2,1,0),(2,4,0)]),(0,[(0,0,4),(1,5,3),(0,3,4),(2,7,0)]),(0,[(0,0,4),(1,5,3),(0,3,4),(2,6,0)]),(0,[(0,0,4),(0,3,4),(2,3,0),(1,7,5)]),(0,[(0,3,1),(0,3,2),(0,3,4),(1,1,2)]),(8,[(2,4,0)]),(0,[(1,3,1),(0,3,4),(2,6,0),(0,7,5)]),(8,[(2,3,0),(2,4,0)]),(9,[(2,4,0),(1,5,1)]),(8,[(2,4,0),(0,5,2)]),(1,[(1,1,2)]),(4,[(1,4,2),(2,4,0)]),(0,[(1,3,1),(0,5,4),(2,0,0),(2,3,0)]),(0,[(1,3,2),(0,5,4),(2,0,0),(2,6,0)]),(0,[(1,3,1),(0,5,4),(2,0,0),(2,2,0)]),(0,[(1,3,2),(0,5,4),(2,3,0),(2,6,0)]),(0,[(1,3,1),(0,5,4),(2,3,0),(2,2,0)]),(0,[(1,3,2),(0,5,4),(2,6,0)]),(6,[(2,2,0),(2,1,0)]),(0,[(1,3,2),(0,5,4),(2,6,0),(2,1,0)]),(0,[(1,3,1),(2,3,0),(1,6,4),(0,5,7)]),(0,[(0,3,4),(1,0,5),(2,0,0),(0,7,3)]),(0,[(0,3,4),(1,0,5),(2,3,0),(1,7,0)]),(0,[(0,3,4),(0,5,1),(2,3,0),(1,7,6)]),(0,[(0,3,4),(1,3,4),(2,5,0),(0,7,6)]),(6,[(0,1,2),(1,1,2)]),(0,[(0,3,4),(0,1,2),(1,1,2),(2,5,0)]),(8,[(0,3,4),(2,5,0)]),(0,[(0,1,2),(1,1,2),(2,3,0)]),(0,[(0,3,4),(0,1,2),(1,1,2),(2,3,0)]),(0,[(0,1,2),(1,1,2),(2,4,0)]),(6,[(1,1,2),(0,0,4)]),(0,[(0,3,4),(1,1,2),(0,0,6),(2,5,0)]),(0,[(1,1,2),(0,0,5),(2,3,0)]),(0,[(0,3,4),(1,1,2),(0,0,6),(2,3,0)]),(0,[(1,1,2),(0,0,5),(2,4,0)]),(14,[]),(0,[(0,3,4),(1,1,2),(0,3,6),(1,0,7)]),(0,[(0,3,4),(1,1,2),(0,3,6),(2,0,0)]),(0,[(0,3,4),(1,1,2),(0,3,6),(2,7,0)]),(0,[(0,3,4),(1,1,2),(0,3,6),(2,5,0)]),(0,[(0,3,4),(1,1,2),(2,0,0),(0,7,6)]),(0,[(0,3,4),(1,1,2),(2,3,0),(0,7,6)]),(9,[(2,4,0)]),(0,[(0,3,4),(2,0,0),(0,6,3),(1,7,2)]),(0,[(0,3,4),(2,0,0),(0,6,3),(2,5,0)]),(0,[(0,3,4),(2,0,0),(2,3,0),(1,7,0)]),(0,[(0,3,4),(2,0,0),(0,6,5),(1,7,2)]),(8,[(2,0,0),(2,3,0)]),(9,[(2,0,0),(2,3,0)]),(8,[(2,0,0),(2,4,0)]),(9,[(2,0,0),(2,4,0)]),(0,[(0,3,4),(2,0,0)]),(0,[(0,3,4),(2,0,0),(2,5,0)]),(6,[(2,0,0),(2,3,0)]),(0,[(0,3,4),(2,0,0),(2,5,0),(2,3,0)]),(6,[(2,0,0),(2,2,0)]),(0,[(0,3,4),(2,0,0),(2,5,0),(2,2,0)]),(0,[(0,3,4),(2,0,0),(2,3,0)]),(0,[(2,0,0),(2,3,0),(2,2,0)]),(0,[(0,3,4),(2,0,0),(2,3,0),(2,2,0)]),(0,[(2,0,0),(2,3,0),(2,4,0)]),(0,[(2,0,0),(2,2,0),(2,1,0)]),(0,[(0,3,4),(2,0,0),(2,2,0),(2,1,0)]),(0,[(2,0,0),(2,2,0),(2,4,0)]),(0,[(0,3,4),(2,5,0)]),(0,[(0,3,4),(2,2,0)]),(0,[(0,3,4),(2,5,0),(0,6,0),(1,7,2)]),(0,[(0,3,4),(2,5,0),(1,6,0),(0,7,3)]),(0,[(0,3,4),(2,5,0),(1,6,0),(0,7,1)]),(0,[(0,3,4),(2,5,0),(0,6,1),(1,7,2)]),(0,[(0,3,4),(2,5,0),(1,6,1),(0,0,7)]),(0,[(0,3,4),(2,5,0),(1,6,1),(0,3,7)]),(0,[(0,3,4),(2,5,0),(1,6,2),(0,7,1)]),(0,[(0,3,4),(2,5,0),(2,2,0)]),(0,[(0,3,4),(2,5,0),(2,3,0)]),(0,[(0,3,4),(2,5,0),(2,3,0),(1,7,0)]),(6,[(2,3,0),(2,2,0)]),(0,[(0,3,4),(2,5,0),(2,3,0),(2,2,0)]),(0,[(0,3,4),(2,5,0),(2,2,0),(2,1,0)]),(0,[(2,3,0),(0,5,0),(1,6,2)]),(0,[(0,3,4),(2,3,0),(0,6,0),(1,7,2)]),(0,[(0,3,4),(2,3,0),(1,6,0)]),(0,[(2,3,0),(1,5,0),(0,6,1)]),(0,[(0,3,4),(2,3,0),(1,6,0),(0,7,1)]),(0,[(0,3,4),(2,3,0)]),(0,[(0,3,4),(2,3,0),(1,6,0),(2,2,0)]),(0,[(2,3,0),(0,5,1),(1,6,2)]),(0,[(0,3,4),(2,3,0),(0,6,1),(1,7,2)]),(0,[(2,3,0),(1,5,1),(0,0,6)]),(0,[(0,3,4),(2,3,0),(1,6,1),(0,0,7)]),(0,[(2,3,0),(1,5,2),(0,6,1)]),(0,[(0,3,4),(2,3,0),(1,6,2),(0,7,1)]),(0,[(0,3,4),(2,3,0),(2,2,0)]),(0,[(2,3,0),(2,2,0),(2,1,0)]),(0,[(0,3,4),(2,3,0),(2,2,0),(2,1,0)]),(0,[(2,3,0),(2,2,0),(2,4,0)]),(0,[(2,1,0),(2,2,0),(2,4,0)]),(1,[(1,1,3)]),(0,[(0,1,2),(1,3,5),(0,6,4),(2,3,0)]),(0,[(0,1,2),(1,3,5),(0,6,4),(2,7,0)]),(9,[(2,3,0),(1,5,1)]),(0,[(0,1,2),(1,1,2),(2,3,0),(1,7,5)]),(0,[(0,1,2),(1,1,2),(2,3,0),(0,7,6)]),(0,[(0,1,2),(1,1,2),(2,3,0),(1,7,4)]),(0,[(0,1,2),(1,1,2),(2,3,0),(2,4,0)]),(0,[(0,1,2),(2,3,0),(1,6,5),(1,6,4)]),(9,[(2,3,0),(2,4,0)]),(0,[(1,1,2),(0,0,5),(2,3,0),(1,7,4)]),(0,[(1,1,2),(0,0,5),(2,3,0),(2,4,0)]),(5,[(2,4,0),(0,5,0)]),(9,[(2,4,0),(0,5,2)]),(8,[(0,1,4),(2,3,0),(1,6,5)]),(2,[(1,1,2)]),(1,[(1,2,3)]),(8,[(2,0,0)]),(9,[(2,0,0)]),(0,[(1,1,2),(2,0,0),(0,6,5),(2,3,0)]),(0,[(1,1,2),(2,0,0),(0,6,5),(2,4,0)]),(9,[(0,1,4),(2,3,0),(1,6,5)]),(4,[(2,4,0),(2,2,0)]),(10,[(1,2,3),(0,4,5)]),(0,[(2,0,0),(0,5,3),(1,6,2),(1,6,1)]),(0,[(2,0,0),(0,5,3),(1,6,2),(2,3,0)]),(1,[(1,1,2),(2,1,0)]),(0,[(2,0,0),(0,5,3),(1,6,2),(2,4,0)]),(1,[(1,1,2),(2,3,0)]),(0,[(2,0,0),(2,3,0),(1,6,4)]),(0,[(2,0,0),(2,3,0),(1,6,1),(0,5,7)]),(1,[(2,1,0),(2,2,0)]),(0,[(2,0,0),(2,3,0),(1,6,4),(2,2,0)]),(0,[(2,0,0),(2,3,0),(2,2,0),(2,1,0)]),(0,[(2,0,0),(2,3,0),(2,2,0),(2,4,0)]),(0,[(2,0,0),(2,2,0),(2,1,0),(2,4,0)]),(2,[(2,3,0),(0,4,0)]),(0,[(2,3,0),(0,5,0),(1,6,2),(1,5,4)]),(0,[(2,3,0),(1,5,0),(1,5,4),(0,6,1)]),(0,[(2,3,0),(1,5,0),(0,6,1),(0,6,2)]),(1,[(2,1,0),(0,4,2)]),(1,[(1,1,2),(2,4,0)]),(9,[(2,1,0)]),(8,[(2,1,0)]),(4,[(2,2,0),(2,3,0)]),(8,[(2,3,0),(1,5,1)]),(0,[(2,3,0),(0,5,2),(1,6,1),(1,5,2)]),(0,[(2,3,0),(0,5,1),(1,6,2),(1,5,4)]),(0,[(2,3,0),(0,5,1),(1,5,1),(0,7,2)]),(0,[(2,3,0),(1,5,1),(1,5,4),(0,0,6)]),(0,[(2,3,0),(1,5,2),(1,5,4),(0,6,1)]),(0,[(2,3,0),(1,5,4),(2,2,0)]),(0,[(2,3,0),(0,5,0),(1,6,2),(2,4,0)]),(0,[(2,3,0),(0,5,0),(2,4,0),(1,7,6)]),(0,[(2,3,0),(1,5,4)]),(0,[(2,3,0),(1,5,0),(0,6,1),(2,2,0)]),(0,[(2,3,0),(1,5,0),(0,6,1),(2,4,0)]),(9,[(2,3,0),(2,1,0)]),(8,[(2,3,0),(2,1,0)]),(0,[(2,3,0),(0,5,1),(1,6,2),(2,4,0)]),(0,[(2,3,0),(0,5,1),(2,4,0),(1,7,6)]),(0,[(2,3,0),(1,5,1),(0,0,6),(2,4,0)]),(0,[(2,3,0),(1,5,2),(0,6,1),(2,4,0)]),(0,[(2,3,0),(1,5,4),(2,2,0),(2,1,0)]),(0,[(2,3,0),(2,2,0),(2,1,0),(2,4,0)]),(0,[(0,0,3),(1,0,3),(0,3,4)]),(5,[(0,1,4)]),(0,[(0,0,3),(1,0,3),(0,6,4)]),(0,[(0,0,3),(1,0,3),(2,3,0)]),(0,[(0,0,3),(1,0,3),(2,6,0)]),(0,[(0,0,3),(1,0,3),(2,4,0)]),(0,[(0,0,3),(0,3,4),(1,0,6)]),(6,[(0,0,3)]),(0,[(0,0,3),(0,3,4),(2,6,0)]),(0,[(0,0,3),(2,3,0)]),(0,[(0,0,3),(0,3,4),(2,3,0)]),(0,[(0,0,3),(2,4,0)]),(0,[(2,4,0),(2,3,0),(1,6,0)]),(0,[(0,0,3),(2,3,0),(1,6,4)]),(0,[(0,0,3),(2,3,0),(2,4,0)]),(8,[(1,0,3)]),(0,[(1,0,3),(0,0,1),(1,3,1)]),(0,[(1,0,3),(0,0,1),(0,3,4)]),(0,[(1,0,3),(0,0,1),(1,5,1)]),(0,[(1,0,3),(0,0,1),(0,5,4)]),(0,[(1,0,3),(0,0,1),(2,3,0)]),(0,[(1,0,3),(0,0,1),(2,5,0)]),(0,[(1,0,3),(0,0,1),(2,4,0)]),(6,[(1,0,3)]),(0,[(1,0,3),(0,0,4),(0,3,4)]),(0,[(1,0,3),(0,0,4),(0,5,4)]),(0,[(1,0,3),(0,0,4),(2,3,0)]),(0,[(1,0,3),(0,0,4),(2,5,0)]),(0,[(1,0,3),(1,0,4),(0,5,4)]),(0,[(2,3,0),(0,3,4),(1,6,0)]),(0,[(1,0,3),(1,3,1),(0,3,4)]),(0,[(1,0,3),(1,3,1),(0,5,4)]),(0,[(1,0,3),(1,3,1),(0,6,4)]),(0,[(1,0,3),(0,3,4),(0,0,6)]),(0,[(1,0,3),(0,5,4)]),(0,[(1,0,3),(0,3,4),(0,5,4)]),(0,[(1,0,3),(0,3,4),(2,0,0)]),(0,[(1,0,3),(2,3,0)]),(0,[(1,0,3),(0,3,4),(2,3,0)]),(0,[(1,0,3),(2,5,0)]),(0,[(1,0,3),(0,3,4),(2,5,0)]),(0,[(1,0,3),(0,3,4),(2,2,0)]),(0,[(1,0,3),(2,4,0)]),(0,[(1,0,3),(0,3,4),(1,0,6)]),(0,[(1,0,3),(0,3,4),(1,6,1)]),(0,[(1,0,3),(0,3,4),(1,5,1)]),(0,[(1,0,3),(0,3,4)]),(0,[(1,0,3),(0,3,4),(1,1,2)]),(0,[(1,0,3),(0,3,4),(2,4,0)]),(0,[(1,0,3),(1,3,4),(0,5,4)]),(2,[(1,1,3)]),(0,[(1,0,3),(1,5,1),(0,5,4)]),(0,[(1,0,3),(1,5,1),(0,6,4)]),(0,[(1,0,3),(0,5,4),(1,5,4)]),(0,[(1,0,3),(0,5,4),(2,0,0)]),(0,[(1,0,3),(0,5,4),(2,3,0)]),(0,[(1,0,3),(0,5,4),(2,5,0)]),(0,[(1,0,3),(0,5,4),(2,2,0)]),(0,[(0,3,4),(1,5,0)]),(0,[(1,0,3),(0,5,4),(1,0,6)]),(0,[(1,0,3),(0,5,4),(1,3,6)]),(0,[(1,0,3),(0,5,4),(1,6,1)]),(0,[(1,0,3),(0,5,4),(1,1,2)]),(0,[(1,0,3),(0,5,4),(1,1,4)]),(9,[(0,3,4)]),(8,[(1,0,3),(0,5,4)]),(9,[(1,0,3),(0,5,4)]),(0,[(1,0,3),(0,5,4),(2,4,0)]),(1,[(0,1,2)]),(9,[(1,0,3)]),(0,[(1,0,3),(1,1,2),(0,5,6)]),(0,[(1,0,3),(2,0,0),(0,6,3)]),(0,[(1,0,3),(2,0,0),(0,6,4)]),(0,[(1,0,3),(2,0,0),(2,3,0)]),(0,[(1,0,3),(2,0,0),(2,5,0)]),(0,[(1,0,3),(2,0,0),(2,4,0)]),(0,[(1,0,3),(2,3,0),(1,6,0)]),(0,[(2,3,0),(1,5,0)]),(0,[(1,0,3),(2,3,0),(0,6,4)]),(0,[(1,0,3),(2,3,0),(1,6,4)]),(0,[(1,0,3),(2,3,0),(2,5,0)]),(0,[(1,0,3),(2,3,0),(2,2,0)]),(0,[(1,0,3),(2,3,0),(2,4,0)]),(0,[(1,0,3),(2,5,0),(1,6,0)]),(0,[(1,0,3),(2,5,0),(0,6,4)]),(0,[(1,0,3),(2,5,0),(1,6,4)]),(0,[(1,0,3),(2,5,0),(2,2,0)]),(0,[(1,0,3),(2,5,0),(2,4,0)]),(10,[(1,1,4),(2,2,0)]),(10,[(2,2,0)]),(0,[(1,0,3),(2,2,0),(2,1,0)]),(0,[(1,0,3),(2,2,0),(2,4,0)]),(8,[(2,1,0),(2,4,0)]),(0,[(1,0,3)]),(0,[(0,0,1),(1,5,3),(0,3,4)]),(0,[(0,0,1),(1,5,3),(0,6,4)]),(0,[(0,0,1),(1,5,3),(2,3,0)]),(0,[(0,0,2),(1,5,3),(2,6,0)]),(0,[(0,0,1),(1,5,3),(2,4,0)]),(0,[(0,0,1),(1,3,1),(0,3,4)]),(0,[(0,0,1),(1,3,1),(2,3,0)]),(0,[(0,0,1),(1,3,1),(2,4,0)]),(2,[(1,1,2),(2,3,0)]),(0,[(0,0,1),(0,3,4),(1,5,6)]),(0,[(0,0,1),(0,3,4),(1,0,6)]),(0,[(0,0,1),(0,3,4),(1,6,1)]),(6,[(0,0,1)]),(0,[(0,0,1),(0,3,4),(2,6,0)]),(0,[(0,0,1),(2,3,0)]),(0,[(0,0,1),(0,3,4),(2,3,0)]),(0,[(0,0,1),(2,4,0)]),(0,[(0,0,1),(2,3,0),(1,6,5)]),(0,[(0,0,1),(2,3,0),(1,6,4)]),(0,[(0,0,1),(2,3,0),(2,4,0)]),(0,[(1,0,1),(1,3,2),(0,6,4)]),(6,[(1,0,1)]),(0,[(1,0,1),(0,3,4),(2,6,0)]),(0,[(1,0,1),(2,3,0)]),(0,[(1,0,1),(0,3,4),(2,3,0)]),(0,[(1,0,1),(0,3,4),(2,2,0)]),(0,[(1,0,1),(2,4,0)]),(0,[(1,0,1),(2,3,0),(1,6,4)]),(0,[(1,0,1),(2,3,0),(2,2,0)]),(0,[(1,0,1),(2,3,0),(2,4,0)]),(1,[(2,2,0),(2,3,0)]),(0,[(1,0,1),(2,2,0),(2,4,0)]),(6,[(1,0,2)]),(0,[(0,0,4),(1,5,3),(0,3,4)]),(0,[(0,0,4),(1,5,3),(2,3,0)]),(0,[(0,0,4),(1,5,3),(2,6,0)]),(0,[(0,0,4),(0,3,4),(1,0,6)]),(0,[(0,0,4),(0,3,4),(2,6,0)]),(0,[(0,0,4),(2,3,0)]),(0,[(0,0,4),(0,3,4),(2,3,0)]),(0,[(2,3,0),(1,5,0),(0,6,4)]),(0,[(0,0,4),(2,3,0),(1,6,5)]),(0,[(2,3,0),(0,5,4)]),(6,[(1,3,1)]),(8,[(1,0,4)]),(6,[(1,1,2)]),(1,[(0,2,3)]),(9,[(1,0,4)]),(0,[(0,3,1),(1,3,1),(0,3,4)]),(9,[(0,3,1)]),(0,[(0,3,1),(1,3,1),(2,3,0)]),(0,[(0,3,1),(1,3,1),(2,2,0)]),(0,[(0,3,1),(1,3,1),(2,4,0)]),(8,[(0,3,4)]),(6,[(0,3,2)]),(6,[(0,3,1)]),(0,[(0,3,1),(0,3,2),(0,3,4)]),(10,[(0,4,2)]),(0,[(0,3,1),(0,3,2),(1,1,2)]),(6,[(1,3,2)]),(0,[(0,3,1),(1,3,2),(0,6,4)]),(0,[(0,3,1),(0,3,4),(1,6,1)]),(0,[(0,3,1),(0,3,4),(1,1,2)]),(0,[(0,3,1),(0,3,4),(2,6,0)]),(0,[(0,3,1),(2,3,0)]),(0,[(0,3,1),(0,3,4),(2,3,0)]),(0,[(0,3,1),(2,2,0)]),(0,[(0,3,1),(0,3,4),(2,2,0)]),(0,[(0,3,1),(2,4,0)]),(0,[(0,3,1),(1,1,2),(0,2,4)]),(9,[(0,3,1),(2,3,0)]),(0,[(0,3,1),(1,1,2),(2,3,0)]),(0,[(0,3,1),(1,1,2),(2,4,0)]),(9,[(0,3,1),(2,4,0)]),(10,[(0,2,3)]),(0,[(0,3,2),(0,1,4),(1,5,6)]),(1,[(1,2,3),(0,1,4)]),(8,[(1,3,4)]),(0,[(0,3,1),(2,3,0),(1,6,4)]),(0,[(0,3,1),(2,3,0),(2,2,0)]),(0,[(0,3,1),(2,3,0),(2,4,0)]),(0,[(0,3,1),(2,2,0),(2,4,0)]),(0,[(1,3,1),(1,3,2),(0,1,2)]),(8,[(1,3,1)]),(9,[(1,3,1)]),(0,[(1,3,1),(1,3,2),(0,5,4)]),(0,[(1,3,1),(0,3,4),(0,6,1)]),(0,[(1,3,2),(0,3,4),(0,2,1)]),(0,[(1,3,1),(0,3,4),(0,1,4)]),(0,[(1,3,1),(0,5,4)]),(0,[(1,3,1),(0,3,4),(0,5,4)]),(0,[(1,3,1),(0,3,4),(2,0,0)]),(0,[(1,3,1),(0,3,4),(2,6,0)]),(0,[(1,3,1),(2,3,0)]),(0,[(1,3,1),(0,3,4),(2,3,0)]),(0,[(1,3,1),(2,2,0)]),(0,[(1,3,1),(0,3,4),(2,2,0)]),(0,[(1,3,1),(2,4,0)]),(0,[(1,3,1),(1,3,4),(0,5,4)]),(0,[(1,3,2),(0,2,1),(2,3,0)]),(0,[(1,3,2),(0,2,1),(2,4,0)]),(4,[(1,4,2),(2,3,0)]),(9,[(0,1,4)]),(0,[(1,3,1),(0,1,4),(2,3,0)]),(0,[(1,3,1),(0,1,4),(2,2,0)]),(0,[(1,3,1),(0,5,4),(1,0,6)]),(0,[(1,3,1),(0,5,4),(1,3,6)]),(0,[(1,3,2),(0,5,4),(0,6,1)]),(0,[(1,3,1),(0,5,4),(1,6,2)]),(0,[(1,3,2),(0,5,4),(0,1,4)]),(0,[(1,3,1),(0,5,4),(2,0,0)]),(0,[(1,3,1),(0,5,4),(2,3,0)]),(0,[(1,3,1),(0,5,4),(2,2,0)]),(0,[(1,3,1),(0,5,4),(2,4,0)]),(0,[(1,3,2),(0,1,4),(1,3,6)]),(9,[(0,1,4),(1,3,5)]),(8,[(1,1,4)]),(0,[(1,3,1),(2,0,0),(2,3,0)]),(0,[(1,3,1),(2,0,0),(2,2,0)]),(8,[(2,0,0),(2,1,0)]),(0,[(1,3,1),(2,0,0),(2,4,0)]),(0,[(1,3,1),(2,3,0),(1,6,4)]),(0,[(1,3,1),(2,3,0),(2,2,0)]),(0,[(1,3,1),(2,3,0),(2,4,0)]),(0,[(1,3,1),(2,2,0),(2,4,0)]),(0,[(1,3,1)]),(0,[(0,3,4),(0,0,5),(1,0,5)]),(0,[(0,3,4),(0,0,5),(2,5,0)]),(0,[(0,3,4),(0,0,5),(2,3,0)]),(0,[(0,3,4),(0,0,5),(2,4,0)]),(0,[(0,3,4),(1,0,5),(2,0,0)]),(0,[(0,3,4),(1,0,5),(2,5,0)]),(0,[(0,3,4),(1,0,5),(2,6,0)]),(0,[(0,3,4),(1,0,5),(2,2,0)]),(0,[(0,3,4),(1,0,5),(2,4,0)]),(0,[(0,3,4),(0,5,1),(1,5,1)]),(0,[(0,3,4),(1,5,2)]),(0,[(0,3,4),(0,5,1),(1,1,2)]),(0,[(0,3,4),(0,5,1),(2,5,0)]),(0,[(0,3,4),(0,5,1),(2,3,0)]),(0,[(0,3,4),(0,5,1),(2,2,0)]),(0,[(0,3,4),(0,5,1),(2,4,0)]),(0,[(0,3,4),(1,5,2),(0,2,1)]),(0,[(0,3,4),(1,5,1),(0,1,4)]),(0,[(0,3,4),(1,5,1),(2,0,0)]),(0,[(0,3,4),(1,5,1),(2,5,0)]),(0,[(0,3,4),(1,5,1),(2,3,0)]),(0,[(0,3,4),(1,5,1),(2,2,0)]),(0,[(0,3,4),(1,5,1),(2,4,0)]),(0,[(0,3,4),(1,3,4),(2,0,0)]),(0,[(0,3,4),(1,3,4),(2,5,0)]),(0,[(0,3,4),(1,3,4),(2,3,0)]),(0,[(0,3,4),(1,3,4),(2,2,0)]),(0,[(0,3,4),(0,1,2),(1,5,6)]),(6,[(0,1,2),(1,3,4)]),(0,[(0,3,4),(0,1,2),(1,3,6)]),(0,[(0,3,4),(0,1,2),(1,1,2)]),(6,[(0,1,2)]),(0,[(0,3,4),(0,1,2),(2,5,0)]),(0,[(0,1,2),(2,3,0)]),(0,[(0,3,4),(0,1,2),(2,3,0)]),(0,[(0,1,2),(2,4,0)]),(0,[(0,3,4),(1,1,2),(0,0,6)]),(0,[(0,3,4),(1,1,2),(0,5,6)]),(0,[(1,1,2),(0,3,5)]),(0,[(0,3,4),(1,1,2),(0,3,6)]),(0,[(0,3,4),(1,1,2),(0,1,4)]),(0,[(1,1,2),(0,5,4)]),(0,[(0,3,4),(1,1,2),(0,6,4)]),(0,[(0,3,4),(1,1,2),(2,0,0)]),(0,[(0,3,4),(1,1,2),(2,5,0)]),(0,[(1,1,2),(2,3,0)]),(0,[(0,3,4),(1,1,2),(2,3,0)]),(0,[(1,1,2),(2,4,0)]),(0,[(0,3,4),(0,1,4),(1,3,6)]),(0,[(0,3,4),(0,1,4),(2,5,0)]),(0,[(0,1,4),(2,3,0)]),(0,[(0,3,4),(0,1,4),(2,3,0)]),(0,[(0,1,4),(2,2,0)]),(0,[(0,3,4),(0,1,4),(2,2,0)]),(0,[(0,3,4),(2,0,0),(0,6,5)]),(0,[(0,3,4),(2,0,0),(0,6,3)]),(0,[(0,3,4),(2,0,0),(0,6,4)]),(0,[(2,0,0),(2,3,0),(0,6,4)]),(0,[(0,3,4),(2,0,0),(2,2,0)]),(0,[(0,3,4),(2,0,0),(2,4,0)]),(0,[(0,3,4),(2,5,0),(1,6,0)]),(0,[(0,3,4),(2,5,0),(0,6,4)]),(0,[(0,3,4),(2,5,0),(2,4,0)]),(0,[(0,3,4),(2,5,0),(0,6,0)]),(0,[(0,3,4),(2,5,0),(0,6,1)]),(0,[(0,3,4),(2,5,0),(1,6,1)]),(0,[(2,2,0),(2,3,0),(0,6,4)]),(0,[(2,3,0),(0,5,0)]),(0,[(0,3,4),(2,3,0),(0,6,0)]),(0,[(2,3,0),(0,5,1)]),(0,[(0,3,4),(2,3,0),(0,6,1)]),(0,[(2,3,0),(1,5,1)]),(0,[(0,3,4),(2,3,0),(1,6,1)]),(0,[(0,3,4),(2,3,0),(0,6,4)]),(0,[(0,3,4),(2,3,0),(2,4,0)]),(0,[(0,3,4),(2,1,0),(2,2,0)]),(0,[(0,3,4),(2,2,0),(2,4,0)]),(5,[(1,1,4)]),(9,[(1,3,4)]),(0,[(0,1,2),(1,3,5),(0,6,4)]),(0,[(0,1,2),(1,3,5),(2,3,0)]),(0,[(0,1,2),(1,3,5),(2,6,0)]),(0,[(0,1,2),(1,3,5),(2,4,0)]),(0,[(0,1,2),(2,3,0),(1,6,5)]),(0,[(0,1,2),(2,3,0),(1,6,4)]),(0,[(0,1,2),(2,3,0),(2,4,0)]),(0,[(1,1,2),(0,3,5),(1,0,6)]),(0,[(1,1,2),(0,3,5),(2,0,0)]),(0,[(1,1,2),(0,3,5),(2,6,0)]),(0,[(1,1,2),(0,3,5),(2,3,0)]),(0,[(1,1,2),(0,3,5),(2,4,0)]),(9,[(0,1,4),(2,3,0)]),(0,[(1,1,2),(0,1,4),(2,3,0)]),(9,[(0,1,4),(2,4,0)]),(0,[(1,1,2),(0,5,4),(1,0,6)]),(0,[(1,1,2),(0,5,4),(1,3,6)]),(1,[(0,2,3),(1,1,4)]),(0,[(1,1,2),(0,5,4),(2,0,0)]),(0,[(1,1,2),(0,5,4),(2,3,0)]),(0,[(1,1,2),(0,5,4),(2,6,0)]),(0,[(1,1,2),(0,5,4),(2,4,0)]),(0,[(1,1,2),(2,0,0),(0,6,5)]),(0,[(1,1,2),(2,0,0),(2,3,0)]),(0,[(1,1,2),(2,0,0),(2,4,0)]),(0,[(1,1,2),(2,3,0),(0,6,5)]),(0,[(1,1,2),(2,3,0),(1,6,4)]),(0,[(1,1,2),(2,3,0),(2,4,0)]),(0,[(1,1,2)]),(0,[(0,1,4),(1,3,5),(2,3,0)]),(0,[(0,2,4),(1,3,5),(2,6,0)]),(0,[(0,1,4),(1,3,5),(2,2,0)]),(0,[(0,2,4),(2,3,0)]),(0,[(0,1,4),(2,3,0),(1,6,5)]),(0,[(2,3,0),(1,5,2)]),(0,[(0,1,4),(2,3,0),(2,2,0)]),(10,[(1,2,3)]),(0,[(2,0,0),(0,5,3),(1,6,2)]),(0,[(2,0,0),(0,5,3),(2,3,0)]),(0,[(2,0,0),(0,5,3),(2,4,0)]),(0,[(2,0,0),(0,5,4),(1,6,3)]),(0,[(2,0,0),(0,5,4),(2,3,0)]),(0,[(2,0,0),(0,5,4),(2,4,0)]),(0,[(2,0,0),(2,3,0),(1,6,0)]),(0,[(2,0,0),(2,3,0),(0,6,5)]),(0,[(2,0,0),(2,3,0),(1,6,1)]),(9,[(2,0,0),(2,1,0)]),(10,[(2,1,0),(2,2,0)]),(0,[(2,0,0)]),(0,[(2,3,0),(0,5,0),(1,5,0)]),(0,[(2,3,0),(0,5,0),(1,5,4)]),(0,[(2,3,0),(1,5,0),(1,5,4)]),(0,[(2,3,0),(1,5,0),(2,2,0)]),(0,[(2,3,0),(0,5,1),(1,5,1)]),(0,[(2,3,0),(0,5,1),(1,5,4)]),(0,[(2,3,0),(1,5,1),(1,5,4)]),(0,[(2,3,0),(0,5,4),(1,6,0)]),(0,[(2,3,0),(0,5,4),(1,6,1)]),(0,[(2,3,0),(0,5,4),(2,4,0)]),(10,[(2,4,0),(2,2,0)]),(0,[(2,3,0),(0,5,0),(2,4,0)]),(0,[(2,3,0),(1,5,0),(0,5,4)]),(0,[(2,3,0),(0,5,1),(2,2,0)]),(0,[(2,3,0),(0,5,1),(2,4,0)]),(0,[(2,3,0),(1,5,1),(0,6,4)]),(0,[(2,3,0),(1,5,1),(2,2,0)]),(0,[(2,3,0),(1,5,1),(2,4,0)]),(9,[(2,1,0),(2,4,0)]),(10,[(2,2,0),(2,3,0)]),(0,[(2,2,0)]),(0,[(0,0,3),(1,0,3)]),(8,[(0,0,3)]),(9,[(0,0,3)]),(0,[(0,0,3),(0,3,4)]),(0,[(1,0,3),(0,0,1)]),(0,[(1,0,3),(0,0,4)]),(0,[(1,0,3),(1,3,1)]),(0,[(1,0,3),(1,5,1)]),(0,[(1,0,3),(1,1,2)]),(9,[(1,1,4)]),(0,[(1,0,3),(2,0,0)]),(0,[(1,0,3),(2,2,0)]),(0,[(0,0,1),(1,5,3)]),(0,[(0,0,1),(1,3,1)]),(0,[(0,0,1),(0,3,4)]),(0,[(1,0,1),(1,3,2)]),(9,[(1,0,1)]),(0,[(1,0,1),(0,3,4)]),(0,[(1,0,1),(2,2,0)]),(0,[(0,0,4),(1,5,3)]),(0,[(0,0,4),(0,3,4)]),(0,[(0,3,1),(1,3,1)]),(0,[(0,3,1),(0,3,2)]),(0,[(0,3,1),(1,3,2)]),(0,[(0,3,1),(0,3,4)]),(0,[(0,3,1),(1,1,2)]),(0,[(0,3,1),(0,2,4)]),(0,[(1,3,1),(1,3,2)]),(0,[(1,3,1),(0,3,4)]),(0,[(1,3,2),(0,2,1)]),(0,[(1,3,1),(0,1,4)]),(0,[(1,3,2),(0,1,4)]),(0,[(1,3,1),(2,0,0)]),(0,[(0,3,4),(0,0,5)]),(0,[(0,3,4),(0,5,1)]),(0,[(0,3,4),(1,5,1)]),(0,[(0,3,4),(0,1,2)]),(0,[(0,3,4),(1,1,2)]),(0,[(0,3,4),(0,1,4)]),(0,[(0,1,2),(1,3,5)]),(0,[(0,1,2),(1,1,2)]),(0,[(1,1,2),(0,0,5)]),(0,[(1,1,2),(0,1,4)]),(0,[(1,1,2),(2,0,0)]),(0,[(0,1,4),(1,3,5)]),(2,[(1,2,3)]),(0,[(2,0,0),(0,5,3)]),(0,[(2,0,0),(0,5,4)]),(0,[(2,0,0),(2,2,0)]),(0,[(0,0,3)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(0,0,4)]),(0,[(0,3,1)]),(0,[(0,3,4)]),(0,[(0,1,2)]),(0,[(0,1,4)]),(0,[(2,4,0)])]
def s20_t : TabsA := (s20_C.map (mkCutA s20_Z),[[],[2]],[16,18,19,21,22,23,25,26,27,30,31,32,33,37,41,45,47,48,49,53,57,63],[0,2,5,6,7,9,10,13,15,20,24,28,34,35,36,38,39,40,42,43,46,50,51,52,54,55,56,58,59,62])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsPA s20_R s20_T s20_t := mkTabsPA (cutsGoodA s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [65536,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,1073741824,2147483648,4294967296,8589934592,137438953472,2199023255552,35184372088832,140737488355328,281474976710656,562949953421312,9007199254740992,144115188075855872,9223372036854775808]
def s20_QM : List Nat := [1,4,32,64,128,512,1024,8192,32768,1048576,16777216,268435456,17179869184,34359738368,68719476736,274877906944,549755813888,1099511627776,4398046511104,8796093022208,70368744177664,1125899906842624,2251799813685248,4503599627370496,18014398509481984,36028797018963968,72057594037927936,288230376151711744,576460752303423488,4611686018427387904]
def s20_C16 := toC16 s20_t.cuts
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfgA s20_R s20_T s20_E s20_t 685 1073741823 22 30 1073741824 (ofL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s20_PM s20_QM s20_C16 := mkDagCfgA s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[36,25,12,24,3,23,43,31,5,37,21,11,92,32,77,63],[71,76,100,44,17,131,80,38,40,259,281,138,84,41,87,60],[89,236,395,149,83,14,397,95,172,265,16,102,407,61,193,67],[105,18,405,104,215,7,205,335,113,229,251,202,308,555,208,322],[91,373,69,409,120,364,398,509,206,350,160,401,151,556,210,326],[224,237,429,394,73,180,126,9,178,211,426,65,75,292,304,454],[235,382,593,549,145,147,347,605,626,685,143,161,189,316,392,636],[686,209,273,295,416,688,156,297,351,436,154,184,186,191,375,523],[123,128,177,196,726,740,267,366,445,506,511,547,687,689,54,696],[733,742,477,516,533,535,544,690,697,698,704,706,713,719,728,761],[762,801,447,539,691,692,694,70,695,78,807,811,703,148,707,711],[822,714,169,175,182,717,718,722,723,724,727,729,732,735,738,739],[750,751,752,764,770,776,270,298,313,396,418,441,528,545,585,643],[693,699,809,153,815,709,712,820,188,192,721,725,731,736,745,747],[753,754,755,760,763,767,777,784,791,300,327,802,804,1024,1144,805],[103,700,701,702,705,144,157,708,818,715,716,720,734,737,848,741],[743,744,746,856,748,749,758,765,768,769,771,775,778,779,780,782],[785,789,790,792,710,806,808,810,814,821,824,830,837,847,390,471],[519,532,1123,594,613,673,798,112,146,816,730,849,757,759,868,870],[878,772,773,774,250,781,783,889,787,788,893,287,794,796,803,812],[819,829,834,844,846,851,857,859,865,869,874,904,905,908,940,946],[947,411,1003,1004,1007,468,1041,1042,508,1068,1069,514,1076,1077,536,1119],[1131,1147,1166,1167,1177,1200,1218,1306,1408,1409,630,641,644,662,663,800],[197,216,854,860,756,862,864,871,766,877,876,879,885,786,258,275],[291,294,299,312,315,797,813,817,823,826,827,828,831,833,835,836],[839,845,855,858,352,353,866,906,907,910,926,933,939,941,943,945],[948,949,420,951,952,953,954,956,966,968,974,975,449,977,979,984],[985,990,1001,463,464,467,1014,1015,1016,1021,1023,1025,1031,1033,1046,1051],[1055,1056,1057,1067,1072,515,517,1080,530,1091,1092,1098,1101,1108,1111,1115],[1116,1118,1133,1149,1162,1164,553,1178,557,1201,1202,561,1225,1226,1236,1260],[1286,1311,1312,1318,597,598,1345,1351,1352,1353,1354,1383,1387,1407,1414,1415],[1416,1418,1419,1470,1471,1473,637,638,666,674,159,170,863,222,238,244],[247,888,896,897,793,825,838,840]]
def s20_d_5 : List (List Nat) := decSt W_tab 365 [0x18d3a826c5,0x9bf90781e,0x18d2cae07b,0x18d1528230,0x9bf8c6d00]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelNA s20_T 5 s20_d_5 := levelStepA_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelNA_nil s20_T 4) rfl rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_5 : 5 = s20_d_5.length := by decide +kernel
def s20_d_6 : List (List Nat) := decSt W_tab 365 [0xbd94202cd81,0xbd941f5c4c3,0x2362757bc919,0xbd94202cd3c,0x2362757bd1a8,0x236275932ae0,0xbd94202ff0c,0x236275904413,0xbd94200f6ab,0xbd941f487f4,0x23628d751e24,0x23628cecc598,0xbd9620f5ec7,0x236278a2f7dd,0xbd94dc5910c,0x2362757bc91c,0x236275c3163c,0xbd941f49152,0xbcce7c904a7,0x23629cf516d4,0x2362b82db2df,0x2362b839e4bb,0x270c7ff5cdea,0x236abdb56645,0x17959f7913f1,0x2365dd6703eb,0x2710a1e088fb,0x2365ddef352e,0x236ab0a8a90d,0x236d4e2f524c,0x18d7e912c37a,0x23628a8f206b,0x7bd4569a4a59,0x236318d38cdb,0x18d256b2af,0x23629c7915cf,0xc0fa5e17f64,0xc38599fa094,0x23629c7b1e38,0xce515a0c4faf,0x236318d38a05,0x18d256afd9,0x23629c7912f9,0xc0fa5dd7446,0xc3853dbc6ce,0x23629c7b1b62,0x23648afef9dd,0x23629bf4f050,0x23a0b4ea9cec,0xc101cb31643,0x6499b2fa26bb,0x23629b32b42d,0xc0f07c3585c,0x236ab106f4c6,0x17962763688d,0x23650d37bada,0x23650d37b804,0x2362757d7567,0xbd9428d0347,0x236ab0a7d194,0x17959fbe3a43,0x23626d930cfa,0x2362fbb922cc,0x2363ba22e661,0xc98a7731c2d,0x17959f2253cb,0x2362fbb92cc7,0x2363ba22f05c,0xc98a7732628,0xc975a2c539f,0x2428c8d50ad4,0x1269e1838da83,0x17959f308eaa,0x23626e1f5699,0xbd94341efc8,0x23626dee8cc1,0xbf21eeb2e46,0x235e650135e8,0x60dc3324607,0x236eecba5d0b,0x1d9f462f12ee,0xbde83094a5c,0x17959f7913c3,0x23651128064a,0xcef9e144fe2,0xe874bbdf2e0,0x24ffac7ef52f,0x25900b17bfe42,0x23638bfbf628,0xd6656b658b2,0x2362c98d9994,0xc511f5bcb1a,0x236b0d630f4d,0x1819d6b53b08,0x179615f751d1,0x236511280374,0xcef9e1044c4,0x24c9f3937552,0xd395b5beea9,0x20c6809b6b029,0xe8745fa191a,0x236ab141e8ab,0x17967b71260e,0x236b9b689ef2,0x18e454a30949,0x18d7e90eb82e,0x2366a032edca,0x11ca29157341]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelNA s20_T 6 s20_d_6 := levelStepA_fast (nl := 5) (nx := s20_x_5) (decHints s20_P 48 [0xd0d8600c14d14d8400c14d14d888000c,0xdd00c46d284d84d3984d800c80bd0d8,0xc46d56d56d0b256d800cd4dd0d88d0dd,0x56d56d90d84d84d820d0bdaf00]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_6 : 108 = s20_d_6.length := by decide +kernel
def s20_d_7_0 : List (List Nat) := decSt W_tab 365 [0x327361818a6cf1,0x32736181886490,0x10e4c31dfe80a4,0x10e4c31e1adcb8,0x2362757bc8d0,0x10e4c309d10efd,0x327361818a50c9,0x327f1df2f75619,0x10e4c31df2ce80,0x10e4c31e25206f,0x21a070d663579c,0x32736181bb36b9,0x327361817c3266,0x10e4c363821726,0x10e4c309b471bd,0x327361817d5d68,0x327361834fa0fa,0x327361819ea1aa,0x3273618178a182,0x327f1dd909f946,0x10e4c304bbe645,0x21a04bdef5fec5,0x327361aa1e38e6,0x10e4fcf8c88d63,0x32736226bfd64d,0x327362d1c14f04,0x327361818a7138,0x327361818868d7,0x10e4c31dfe84eb,0x10e6a27c4f1629,0x327361818a50b0,0x327361818ac98e,0x327361818a7135,0x10e4c31e20f5f3,0x327361818a5142,0x327361817d5ef1,0x10e4c309d72838,0x327361818a50cc,0x327361818a7417,0x327f1df2f75a60,0x10e4c31df2d2c7,0x10e4c31e2524b6,0x21a070d66970d7,0x327361818a8c4f,0x327361818883ee,0x327361818a50c2,0x327361818ae338,0x327361818a8c4c,0x10e4c31e4795be,0x327361818a5143,0x327361817d605e,0x10e4c309fdc803,0x327361818a4e0e,0x1ac7bdf5e37c0f2,0x1ac7bdf5df4abb5,0x327361818a5904,0x327361817c1348,0x327361818a58fa,0x32736182cf91f9,0x327361818aaff4,0x3273618188a793,0x10e4c31dfec3a7,0x327361829cc846,0x327361818a5951,0x327361818a591f,0x327361818a578e,0x32736181884f2d,0x10e4c31dfe6b41,0x327361818a593f,0x327361818845be,0x327361818acb0b,0x32736181781efa,0x327361818a4e27,0x327f1df2f3429b,0x10e4c31dee3a8d,0x32736181781e6e,0x3273553b99d3eb,0x10e4c31dee3a82,0x327361818b3e74,0x32736181886049,0x32736182cf8f3b,0x32736182cf9a87,0x32735538b3e19e,0x10e4c31b084835,0x327382adc9d31c,0x10d3437d180b6e,0xb07636209208a1,0xb07636204ef087,0xb0762a25cc6a32,0x45d58256cdbcd77,0x45d581972594722,0x32736183e20158,0x1bd490cc8ba44e4,0x1bd490cc8772fa7,0x1bd4900cdf4a952,0x32736181bf3228,0x327361817c1ceb,0x10e4c3694dfd2d,0x327361817807d2,0x32735586f5817d,0x10e4c36949e814,0x327f1ddea9a92a,0x10e4c309a4a0a6,0x32735527503984,0x10e4c309a4a01b,0x3273ee0e3ce098,0x10d3aedd8b18ea,0x327361829cbce2,0x327361817c13d2,0x10e4c4a53af943,0x327361818a4e11,0x32736181f1fa86,0x3273553c13b003,0x32736182d1978c,0x327361817c13d3,0x3273570e42570e,0x327361818a76dc,0x10e4c31df25829,0x327361818a9d5b,0x10e4c31df27ea8,0x327361818a578b,0x10e4c31dfc5e91,0x10e4c309b290d6,0x327361818a7405,0x327f1df2f740b6,0x10e4c31e250b0c,0x10e4c405d1815b,0x21a070d644d975,0x327361818a5084,0x3273553b9de350,0x10e4c31df249e7,0x327361a180b32a,0x236275924c64,0x327361818a8ad2,0x3273553bc05ce6,0x10e4c31e14c37d,0x3273553b99cfa4,0x10e4c31dee363b,0x32736183ea2026,0x10e4c303e07c31,0x32738296a20718,0x10d34365f03f6a,0x327361818a83b1,0x327f1df2f32b9d,0x10e4c31e3b6348,0x10e4c405cd6c42,0x21a070d072c4d0,0x23627584119d,0x327361817c500b,0x32735527768f2b,0x10e4c309caf5c2,0x32735527509631,0x10e4c309a4fcc8,0x327365a967b379,0x10d32678b5ebcb,0x327f1ddea95de2,0x10e4c309f1958d,0x10e4c3521a1ca4,0x21a053e3387131,0x1113f668ff3c71,0x3273553b9dfe67,0x3273553bd09a7a,0x327356237d10c9,0x326d9e40b9211b,0x10d3436c0158c6,0x10d343b429dfdd,0x10d48e050e8e80,0x8ad5fb3b1c976,0x327361818a5096,0x10e4c31dee74f7,0x10e4c31e3bb48d,0x10e4c31df285c9,0x10e4c31e25f4e0,0x10e4c683777eec,0x327361821cab1b,0x327361818845d1,0x10e4c3eeadbc2e,0x32736182d5a85e,0x327361817c13d6,0x10e4c4f662b90f,0x10e4c3ee9d7e9a,0x10e4c309a538aa,0x327f1ec3a691a3,0x10e4c3eed45bf9,0x10e4c689437a56,0x21a19a603b3b5e,0x327361aa4efa30,0x327361aa106e91,0x327361aabcbd67,0x10e4fcdee14584,0x327361aa0ff2f9,0x327f57b97f9489,0x10e4fce47b0cf0,0x21f2d0e6a45d4c,0x32736182d7b0c7,0x327361817c13d8,0x10e4c4f948b6c4,0x32736226f09797,0x32736181bb3b00,0x327361817c36ad,0x10e4c363821b6d,0x327361817dd0e5,0x3273618188c121,0x327361817d61af,0x10e4c30a5509ba,0x327361817d631c,0x3273618228dd8e,0x3273618355ba35,0x10e4c4000170d8,0x3273618357c29e,0x3273618178a5c9,0x327f1dd9101281,0x10e4c304c1ff80,0x21a04be7a7f7e4,0x327361817c138d,0x10e4c309a57ff4,0x11b2fb8c7d68bd,0x327fbadbe9095c,0x228028f6ffee23,0x334d5667464a6e,0x147a6eeaaf5b4cd,0x3273618263d176,0x327361818845d2,0x10e4c4540f2e59,0x10e4c309a53a17,0x32736181bb5617,0x327361817c51c4,0x3273618188dacb,0x10e4c30a79a11c,0x327361817c87b6,0x327361824d74f0,0x10e4c4342d4792,0x327361821ef230,0x327363ab0c3b0b,0x327361817c13da,0x32766a69dd7321,0x327361817dd3bf,0x32736181fc660d,0x327361817c1d2a,0x32736181fc2e76]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_0 : LevelNA s20_T 7 s20_d_7_0 := levelStepA_fast (nl := 108) (nx := s20_x_6) (decHints s20_P 214 [0x14d0b14d84d84d87b28887b214d8310c,0xb270b458ab29590b47b270b458888811,0x20c56d8888a20cd4d888888cb7b20b47,0xfdf6d11b0530cd4d82b08888030c14df,0x74fd7dd20c8866ddb720ccb1530cc7de,0x40c1888887ae7d8bbd20cd20c930c8ad,0x69b9d4d7999599788c2d088f7d88882,0x76de907df40c76d224818d4208d24b39,0xc17d224250cd7d45b111150c77cd07d1,0xc089c9898909898ca28d83b8ad9ad250,0x7a3b8a865d50c2881d68004a88888550,0x14b39088060c0080112bda6b6a4b39eb,0x192bda]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7_1 : List (List Nat) := decSt W_tab 365 [0x32735527509357,0x327355dde93cb3,0x327366659432f2,0x327734f07518dc,0x327361817c13dc,0x327361817c1d13,0x327361818642d9,0x3273552750728c,0x327361819ea211,0x1ac7bdf5e48043a,0x327361821eb374,0x3273651e0b158b,0x327355218c98c6,0x1ac93688ea22e27,0x32738f27d3ea47,0x10e4fd0a2850de,0x1125a3a768e340,0x327361aa1072d8,0x327f57b99def0b,0x10e4fce5315de3,0x21f2d111eb68a6,0x32739757a49e12,0x327397a2d9ad4a,0x11316c95f29d2f,0x10e4c309b4f19f,0x32739813e353dd,0x113291a14cc846,0x1131683cd7953c,0x327397431a0bee,0x32cbc2ec4d3369,0x11316817e0a241,0x8ee7a855cfe2ac,0x327363adf238c0,0x327361817c13de,0x10e7dc6e1c94c9,0x3273643d26c2e1,0x32736181968087,0x32736181bd2027,0x32736523d710f5,0x32736526bd0eaa,0x327672adcd5697,0x10d35c3170a1d0,0x327361822ef6bc,0x327f1e04571ddb,0x10e4c408b369f7,0x21a0899bf32736,0x3273552806bc5e,0x326d8178fbe5d5,0x10d3277d5831f1,0x88456eae446a8,0x115ad44dc0981d,0x327361817c13e1,0xb07636bcca55a2,0xb07636204ef0b0,0xb07708e212349f,0x3273b4d2cc09e1,0x3273b4d2cc070b,0x115a9a72e65211,0x3273b42895da2e,0x32f4f547ef651a,0x115a9b4965b381,0xc9a474fc10bc09,0x3275c1040bf6cf,0x3273b5a9476033,0x3273b5a9475d5d,0x32738f5633c597,0x10e4fd38882c2e,0x11261b595231fc,0x327363371c96c3,0x3275c51d303879,0x10e732ff849f10,0x32789013667088,0x3275c1045d182a,0x3273621df77f29,0x327361817c1d14,0x327434433f6103,0x10e5a22593c79a,0x327361817807fb,0x327434433b4bea,0x10e5a2258fb281,0x327f1ddea9e3b1,0x3273618d1008ca,0x1211414d0cb653,0x115aa75df60344,0x3273b4313992ba,0x327363b3be3707,0x327363b3be342a,0x327361817c13e4,0x32738ef69c4c21,0x10e4fcd8f0b2b8,0x112592fa1e4faa,0x327f57adeb94dd,0x21f2c064a0d510,0x3273b430bd9493,0x327365353b0333,0x3273b4316e7042,0x112592f44c3b05,0x327f57ade77fc4,0x21f2c05ecec06b,0x32bfedcf151cb6,0x7e08cdacd78575,0x327361aa07d11f,0x327361817c1391,0x10e4fcd8e2c91e,0x10e4c309a585a8,0x10e4c6b4bd57f1,0x32736181bb79bc,0x327361817c7569,0x10e4c363825a29,0x32736181bb22dc,0x32736181bb22d2,0x3273618410c2c7,0x32736181bb2156,0x10e4c3638201c3,0x32736181bb3272,0x327361817807ea,0x32735581298613,0x10e4c3637decaa,0x32735527505bbc,0x10e4c309a4c253,0x3273e5ca676a76,0x10d3a699b5a2c8,0x3273622733aa31,0x327440b519994f,0x10e5ae976dffe6,0x32739747e7c9db,0x3273628f012725,0x32762d127eb64a,0xb0766c24963fde,0xb07636204efbd0,0xb07636204efa46,0xb07636205b2cac,0xb07629c632f24e,0x10e4c309b471da,0x10e4c309a44b16,0xbd941f48757,0xb07629c622c18f,0xb07629d7869cfd,0xb0763a5f31933c,0x32736382785b25,0x327361817c13e8,0x10e79e715b9eca,0x32739785c356f3,0x32739785cf8959,0x1131c72350bf26,0x327364107deda0,0x327361817c5891,0x32736181888af7,0x10e4c309b4b730,0x327361817cab36,0x327361817c13e9,0x327361825185b5,0x10e4c30a7db1ee,0x32736182a8fabc,0x66e973c07f77d7a,0x327361818886b3,0x327361818845ad,0x32736181d584c0,0x10e4c31b65a327,0x32757ee543af36,0x327361817c1e55,0x327361817c1381,0x3273618188455d,0x32736252234bf8,0x327361818845c6,0x32747ea5ccb0b0,0x327361817898f4,0x10e4c309a4c52d,0x32741f99b5e241,0x4768be98cabc5a5,0x32736181782b3b,0x10e4c31b0849a2,0x32736182539982,0x32736181886034,0x3278b1182686e8,0x3273618186d3d3,0x10e4c309b3000c,0x32741f99a9bb1d,0x32741f99b5ec3c,0x4768be98cabcfa0,0x3273618186661a,0x10e4c31b168481,0x32736182539989,0x10e4c309b47b59,0x327f1ddeb78d87,0x10e4c309b28579,0x32736181865935,0x327355275e1ed7,0x10e4c309b2856e,0x10e4c31b1660e7,0x32735538c1fa45,0x10e4c31b1660dc,0x327365c06cf084,0x10d3268fbb28d6,0x10e4c3521e10f3,0x10e4c309b4ae9c,0x21a053fa2f833a,0x10d3268facff12,0x10e4c3521e0598,0x32770350ca7ca5,0x327361817c90da,0x327f1ddea98aca,0x327f1ddf5c1a3c,0x327361817858db,0x3273618e8a1500,0x10e4c309fb97bc,0x327361822ae5ea,0x3273552802ab8c,0x10e4c30a571223,0x32770772b537b6,0x327363bc784f8b,0x327f1ddea98aaa,0x32824becb74437,0x327361817d57c8,0x32736182ad003a,0x3273641f040107,0x10e60553954745,0x21a053e3283dc6,0x326d814daafd64,0x10e4c30400e094,0x10d32678a5b99e,0x327361819ea1ad,0x32735521ac79f2,0x327365a9577031,0x10d32678a5a883,0x3274f67d63e19c,0x10e4c31b2ec01f,0x3273619eb0e732,0x10e4c31b5f89ea,0x3273619e9ab571,0x10e4c31b2efd5d,0x32735538da597d,0x10e4c31b2ec014,0x3274c0c47861bf,0x3273618188b450,0x3273626c4d8b5f,0x10e60553a179ab,0x10d33f44059574,0x32737e74b74c07,0x10d33f44058459]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_1 : LevelNA s20_T 7 s20_d_7_1 := levelStepA_fast (nl := 108) (nx := s20_x_6) (decHints s20_P 260 [0x89891149320d820db91b398392360c77,0xd888b49f2de929b9f2df909560c819a9,0xcac60c79b60c50d1a60c29b980d0988c,0x3943d88ffda1df60c70de60c133dd60c,0xd19670c6aadacd858470c9cd0370c1b9,0x37d88c1d8848d148d38d1bcd01770cbc,0x88888e2d8ab927d65d70ca939885d492,0xb9880c0ad90b4088580c79480c4a6a8a,0x80c08b80c094a3abb5be949980c8ccd6,0x98b80c09b80cca33d8c3d50d88e80c8d,0x4a7ad4d888888bad779888858d8d3d59,0xd10f868dcad0b42a0c68d034db98a22d,0xb17b222dc7ddad4a0cf6dfcd43a0c1da,0xb78dead40dd5a0c78d0dd04b398969b,0xd22d1dd8a0c98dfad86a0c47d41dd88d,0xacd88b8d89ea0c01d88ba0c7a8d87b22,0x9835d498c8d22ba5d3b0c2ddd2d3803d,0x8880bde9d2d3845de]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7_2 : List (List Nat) := decSt W_tab 365 [0x10ead0b2c69c2c,0x10d38dce457c88,0xb08dbf79b8eb63,0xb08dbf544e1bdd,0xb08dbf53d67465,0x3276875ff26aef,0x3276875ff26812,0x327361817c13eb,0xb08dbf53d631ab,0x3273618178fe2f,0xb08dbfd929c7eb,0x3273618187390e,0xb08dbf4b3686cf,0xb08dbf56ce879e,0xb08dbf54173ba8,0xb08dbf53d69dbe,0xb08dbf547ad7c1,0xb08dbf50fc72f9,0x3273638b2a5444,0x327361817c13ec,0x10e7aad71bcffd,0x10e6688192c5b1,0x10e4c309a58882,0x3280c3569bd8ba,0x10ea2b603b1348,0x23f93fe7f19729,0x327397e5690b38,0x23629ba19a55,0x2362b82db245,0x32739785c356f0,0x1131c723408192,0x23629ba1977f,0x2362b829a727,0x32739785bf4bd2,0x12629fd634a8701,0x32739785bf4bc7,0xc0f4637bff1,0x32739785f62bfa,0x23629bf4f326,0x23a0b4eea80a,0x1131c76bba535d,0xc101cb72161,0x6499b8be0081,0x3273635fb0797f,0x10e5b6cf2964f4,0x32736362967734,0x12629fd3ddfb77b,0x3273635fb076a9,0x10e5b6cf2559d6,0x3273636296745e,0x327361823f3a04,0x327f1e1e6d0938,0x10e4c41fe3579f,0x21a0aecd33bacf,0x327361817cfde1,0x10e4c30af399b8,0x327361817c588e,0x10e4c30a07cfd8,0x32736181dba3ac,0x12629fd3d681003,0x32736181dba3a1,0xbd9425417cb,0x32736181aee7ec,0x236ab0a7a9a8,0x10e4c3521e4b67,0x17959f854ec7,0x327361841efda6,0x32736182a8ef58,0x10e4c4b69eeb81,0x66e973c07eba1fd,0x327361817c1d32,0x32736181d58eab,0x10e4c30a01bae4,0x327361817c13ef,0x10e4c309a50556,0x32736181d584bd,0x10e4c3892bcedb,0x327361817d6e84,0x32736181af2677,0x327f1ddf06b8d4,0x10e4c30b94321f,0x10e4c352777796,0x21a05468531c3b,0x3273981403da6d,0x327398bbdc42bc,0x327361e121c73c,0x327398bbdc3fe6,0x327361e11dbc1e,0x1131686b37708c,0x327361817df1b0,0x3276411f5bfbf1,0x14fd9721e7e1a6,0x32757ee5443c5d,0x32757ee543a6af,0x13e8aa4d323d73,0x32748f36154bf3,0x327361817c1d34,0x1292ed8810c39c,0x327751dde03929,0x327751dde03653,0x3273618178081b,0x1292ed880cae83,0x327361817c13f1,0x327f1ddeaa1160,0x32736184292800,0xb41974f4feb2cdd,0x327361817c806d,0x2362757c32e4,0x327361817c806f,0xbd941f4f499,0x327361817c1ce2,0x327361818642a8,0x1131680b9ff716,0x32cbc2e09ad93b,0x8ee797a8854f16,0x327361817d715e,0x10e4c309a49346,0x327361836c16b8,0x327361842d35af,0x10e4c303e0b980,0x327659eadc5e57,0x32cbc2e096c422,0x8ee797a2b33a71,0x327361817c1397,0x327361817d7438,0x10e4c309a58e36,0x10e4c30b9c53c3,0x32747ea5bc731c,0x10e5ec8810d9b3,0x3273618d100901,0x10e4c309a528fb,0x127b4fbf31989d,0x32757ac5572a8a,0x3274d56e01d69f,0x10e64350563d36,0x3274766b51ead9,0x3273628f011bce,0x32757ac55727b4,0x3274d56dfdcb81,0x10e64350523218,0x3273656680dc38,0x10d39e501c52e0,0x32736182e5eba6,0x3273572b3e4020,0x3273643c014e77,0x327361817c1d2d,0x32736181f20469,0x32735527c9ca0b,0x3273552751b07f,0x32736181f21581,0x327355cf6b482a,0x327361817c1d02,0x327361818642c8,0x1bd6095f35ec5ef,0x327361817d787f,0x32735527505a4f,0x327361819ea200,0x31e354fb8f44da2,0x327361837640c5,0x3273656c4cd7a2,0x32736184355753,0x327355218c8089,0x2362fbb925a2,0x476a373457a6abf,0x32741f99a5c839,0x327355274ff13e,0x11f3cb82ad445a,0x32736181782b38,0x10e4c304132c3a,0x327361817c1317,0x32736181aee4fe,0x327f1ddea95f4f,0x10e4c309a4d7b6,0x10e4c3521a1e11,0x21a053e33a799a,0x10e4c43ce34bcf,0x327361817c133a,0x3273618178dd64,0x10e4c3044a0f4d,0x327361817c4ff6,0x10e4c309cad7d1,0x327361819eaba5,0x32736181cf7570,0x10e4c33af847a3,0x327361821ebd6f,0x3273618178cc48,0x32736181c54b63,0x327f1dd8eb7b1f,0x10e4c3720a1c12,0x21a04bb37c212a,0x327361817c69a0,0x10e4c30a20390b,0x10e4c309a546ec,0x2362fbb925a9,0x476a373457a6ac6,0x32741f99b40318,0x327355275e2c1d,0x11f3cb82bb7f39,0x32741f99a9b9ad,0x2362facf659c,0x32741f99a9b9af,0xc975a222dd9,0x32736181b2fb83,0x32736181866617,0x10e4c3185d1c2d,0x327361817c1d12,0x32736181aeeef9,0x327f1ddeb79a2e,0x10e4c309b31295,0x10e4c3522858f0,0x21a053f784698d,0x32736182539819,0x327361817c1d61,0x10e4c43ce355ca,0x327361817cee39,0x327361818642f2,0x32736182b11af7,0x32736181e9de96,0x10e4c31893ff40,0x327361817cff52,0x126127409e095e1,0x327355275e1a90,0x10e4c309b28127,0x327361817cdd1a,0x327365bd80d994,0x10d3268ccf11e6,0x32736181aeeee0,0x327f1ddeb77689,0x10e4c35228354b,0x21a053f751974c,0x32736181865506,0x10e4c3182a6c24,0x2362757cb1c9,0x32736263874821,0x3273fe8a5e06ec,0x10e56c6cb26d83,0x126127409eabba7,0x32735535d5f5de,0x10e4c3182a5c75,0x32736181870727]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_2 : LevelNA s20_T 7 s20_d_7_2 := levelStepA_fast (nl := 108) (nx := s20_x_6) (decHints s20_P 493 [0x4a393c0c8a2c0c6a0b460dd8d2d8d1bd,0xd8d84ff2db5d26224242f2df2d22f2d0,0xdf2d1949d0d2bd8b5d62284f857db5d8,0xd49d0d196c0cd0d37df2d0bd0d57dd0,0x219d8b5df2d230dda82bdd98f8d6c0cd,0xd0bd0d67d8b5d22284f8c5db5d3bd2e,0xd0dd0d49496c0cd0dd0d0bd0df2dc5dd,0xda849d7c0c4bd2219df2d85d839d6c0c,0xc30ddada6b4930d30dda867d84dd8c0c,0x9fb8cd639c1dfb8cd5bd396b4c1d68c0,0x20db0db0d20d9bc1dc1d39fb8cd649d3,0x390ec1d39b0db0d20d86d20dd920db0d,0x20d0efb8cd394dd3939c1dfb8cd5dd0e,0x3ddb0d20d59d20db0debb0d20db0db0d,0xd31d6b6a29d29c0c2809da92bd3aeb7a,0xdd95dd005bd81984dd1849d120f30d67,0xb31d5bfa99779dcc0c69dbc0c7b2795,0xde2de2de0d02db0d69de0dd93be2de2d,0xd66ddd5d64208a7a7a02db0d79de0de0,0x178650b0b50d5bd0d230f7dd22fc0cd0,0xd27b2862d4494d96d61d4483b59a1d11,0xd862d8dd4d0c7b24944d0c7b2e229824,0x40e394b3939c96bd8c3d5d0c4b39399d,0x9ddda8ddd0d2cb2b4095d0c4b398dda9,0x7b2d0d7b27f8d3aa9d0d86520d6bd20d,0x99559d4b86d69d114bd739d31d30dd0d,0xac0d29e9d0d226d0c2c90996909f92b4,0xd599d0c2492a4fadd694f55d29390d1f,0x31d30d8cddb97bd09ddd9d0ccddbdd7b,0xd4b39d9a1d02db0d89d089d002ddb8a,0x98bd9d0ca9db4f99d599d0cbaba2bda5,0x89bdad0c29bd0ce909ad0c8a9d0999d0,0x9bdd4f7cd0c00fdd0c9bd3a09c4fcd0c,0xaba50d59c4fe4f40f7940f79abd4df79,0xfd0cedd24959fd0c7baba33dca5df5bb,0xb25d5df90d8edddcd50d50f]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7_3 : List (List Nat) := decSt W_tab 365 [0x2362757c8f91,0x12629fd34c8226d,0x236286ebf97f,0x32735535d5e4c3,0xbccf64e58ed,0x236ab0b1938c,0x10e4c3184ad07c,0x10e5f4cbf48ab4,0x1795ada7c8db,0x327365bd8f0be6,0xbdd7e078010,0x3273556fc9a8ee,0x235e56895a9a,0x10d38dce437b41,0x128718769941f6,0x5f9224e97d1,0x10e4c309b381cb,0x10e4c30ad9365e,0x12629fe5972ec46,0x13262e21c25919,0x327361817c502d,0x10e4c309cb263c,0x3274766a9d2bf8,0x3273618d4cf501,0x12629fd3d70168c,0x126127409e0c924,0x327366c290d630,0x32736600227938,0x10e4d3e276dfcf,0x2362792b2e2d,0x3273618d678d0b,0x327365e07d890b,0x10e4d3c2d1efa2,0x32735527a73117,0x10e4c309fb97ae,0x327355277667b0,0x327365e0409c6c,0x10d326af8ed4be,0x32736181aefff8,0x327f1ddecfd5c1,0x10e4c352409483,0x21a0541a115a24,0x236338b77c0b,0x12629fe33c50a15,0x12d99579fd0b00,0x236456a66a41,0x327362638f5fee,0x3273fe95e7f635,0x10e56c783c5ccc,0x327672adb2e966,0x327361817c81e7,0x3273626c4158f6,0x12629fd3d67cd4a,0x12629fd3e0c7635,0x1261274ebebba31,0x3274766b86cb37,0x10e4c30a42c3bd,0x10e611c4e96420,0x1261267afb458e6,0x32735527f67916,0x10e4c30a4adfad,0x327365a95156f6,0x10d326789f8f48,0x327540eb6cc20f,0x10eaafaf08ba78,0x3273556fc593d5,0x326d814d8a29de,0x10d38dc871669c,0x88418f9bb477d,0x327361817858cb,0x10e4c3521a113a,0x10e4c309a54859,0x10e4c30454395a,0x10e4c309a59557,0x10e4c4bc66dbcd,0x12629fe5972e970,0x3274f67d53a40a,0xd6e3dcc1834,0x32736181cf7163,0x10e4c33af2811a,0x3273618178087f,0x32736181c54756,0x327f1dd8e5b496,0x10e4c303e1bcfe,0x10e4c372045589,0x21a04bab400fd5,0x3274766ad5ecb2,0x327361de37be33,0x327361be92ce06,0x3273555895b8b6,0x10e4c33aea1f4d,0x12629fd3da8d746,0x12612740a33e4aa,0x3273ad03274251,0x23638bfbf61b,0x3278f33fbd1128,0x327362042296f1,0x6a1164d7b3ae0b5,0x3273ac40b8e559,0x10e51a230d4bf0,0x2362c98d9923,0x327361de37be28,0xbd99eb03252,0x6a0fec447c5ee19,0x3273618178ab7d,0x3273559e256f25,0x10e4c38079d5bc,0x32741f99cc3eab,0x3273555895a69e,0x3273abe9cd55c2,0x10d36cb91b8e14,0x327f1e0fef14af,0x10e4c33aea2394,0x10e4c402e76e8d,0x21a09a239e137a,0x236338b77935,0x12629fe33c5073f,0x3274c0c468242d,0xd3884e09857,0x236456a25f23,0x327362638b54d0,0x3273fe90241c6f,0x10e56c72788306,0x327672adaede48,0x10d31e4090d169,0x32736181780880,0x327f1dd8e59538,0x10e4c303e1be6b,0x10e5f4d1baa037,0x21a04bab1356cf,0x32736182169791,0x3273626c3d4dd8,0x12629fd3d68395c,0x12629fd3e0c735f,0x1261274ebebb75b,0x3274766b86c861,0x32736182169786,0xbd9428f0bb0,0x3273626c3d4dcd,0xbda2cb5c1f7,0x32736574fed0c1,0x327361817808de,0x327497713cd582,0x10e60553913c19,0x11c4a89f838e74,0x327fc741a93a8f,0x2291d60a0613da,0x32736181791ab3,0x3273560f2f15b8,0x10e4c3f1837c4f,0x1261267a9f07f20,0x32735d7113d7a8,0x10d31e40620ffa,0x327362da60f6aa,0x2363c5b6d1a6,0x12629fd3a8e0e97,0x10d31e4055dd84,0x327f1dd8e56351,0x21a04baacc3074,0x32735d71079ca5,0xbd5318010cf,0x3273558fa77a9c,0x235e50b745f5,0x10d31e6ea77df5,0x10d3bb3d877057,0x12871870c72d51,0x5f0d5c72890,0x10e4c303e16e93,0x10e4c303e1bb91,0x326d814d9864bd,0x884190e053770,0x327366175270db,0x3273ccfee70810,0x236ed8706d18,0x10eb4cac48882a,0x117e04db241ebb,0x1d8258c3f577,0x32735527501e6d,0x10d32678f90154,0x10d328310ba3c7,0x10e4c405cdbd87,0x10e4c309a5099d,0x10e4c405d26b2f,0x10e8e917e08c24,0x10e4c6f7672334,0x10e4c309a62111]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7_3 : LevelNA s20_T 7 s20_d_7_3 := levelStepA_fast (nl := 108) (nx := s20_x_6) (decHints s20_P 423 [0x97b28882dbbddcdbababbd60f159baba,0xe0c77d31dc9fa29cbd3e0c877d9bc0d6,0x8cbdf4f1792eba87d70f10b50d50dba3,0xaca42d42d4e0c77d01d4b3969fdd4e0c,0x790bcbd6b7911d0e42d11d0b87d6b79c,0xd4a7e0cd0d6418dd9644b396e0c0b45,0xd0d9e0c598e0c2dd5907d3976d6908dd,0x88ae0c4adbdca05fae0cd905f8e0cd0d,0x9b909eb092911d20d0dbd11d20d92d3a,0x1edfe0cb96df329fe0c0ed57db5d6df2,0xc57dd0df2d1949d0dda15f0f0cd5d64,0xc9d3915f6925fc9d1f0cd0d49d0d191f,0xd39644a3f0cd0d642f0c0b45d9d9d5d,0x6e0c7b271e100d00d0bc2d7df31d80f3,0xc12bda5f0c31ddafa993fa90f5f0c2ed,0xcd0d22a0f03d2290f073c12ed35f6f0,0xf8e0cd0d9e0cd0d598e0ca0fd0deb7e,0xf0cc0d82d6928f0c82db0f3edd0d03db,0x70d19f0cd9dda1b392da4ed9f0c8d9d8,0x5ed45f8d9d31d8c0f3ed29bd0ca1d5ed,0xc6edc5db5d6df1e29673c4ed112bda1,0x7ed6df0f0c7dd22d0ffe0c296df293fe,0xc31ddada3a331d31ddaf0f8e0fcf0cda,0x1f0cd0dd0d49491f0cc5dd0d0bd0dcf0,0x17eddf0c190d7dd8eddaf0f82d9df8ed,0x5f222b3f0cd0d222f0c7b270b35d8e0f,0xc11fef0c90d5bfa9975bfada01fef0c5,0xd1ff0c31ddada3ae931d31d21f9edff0,0xdfbdf01f1aedadf55f90d31da1daed70,0xc82d8c0f00d00dc0d82d69100d0b44d7,0x101c77d01d31d30dc0dbed101c0cd001,0xcbd8913e00d0cd87d89170d70d00d00d,0xd2e01d0cdb9d89b0dc2dc2d0e01dbed,0xe89bedfdd89b]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_d_7 : List (List Nat) := ((s20_d_7_0 ++ s20_d_7_1) ++ (s20_d_7_2 ++ s20_d_7_3))
theorem s20_l_7 : LevelNA s20_T 7 s20_d_7 := (LevelNA_append (LevelNA_append s20_l_7_0 s20_l_7_1) (LevelNA_append s20_l_7_2 s20_l_7_3))
def s20_x_7 := toC16 s20_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_7 : 906 = s20_d_7.length := by decide +kernel
def s20_d_8_0 : List (List Nat) := decSt W_tab 365 [0x47ee8205b2349a66,0x327361818a58fd,0x47ee8205b277a761,0x327361818a6ce1,0x327361817c321a,0x47ee8205b234ae4c,0x10e4c31df24e2e,0x47ee8205f7c4635e,0x32736181bb1a47,0xfb988b2c109cc1cc,0x47ee82059de6ad95,0x47ee8205af4a9fc3,0x18162a14d645aa30,0xfbba19ca88607199,0x47ee82059de6ad92,0x18162a14bf425be4,0x47ee820598475184,0x1a369de108cfb51df,0x47ee820598475179,0x10e4c30404f15b,0x327361817c1310,0x47ee8205e66065b8,0x327f1ddea95554,0x10e4c309a4cdbb,0x18162a7c14cdfc9b,0x21a053e32c3ebb,0x327361aa1e3058,0x47ee8205b2349a69,0x327361818a5900,0xfbba19ca8872a0db,0x327362d1c14676,0x47ee8205b277a764,0x639383bfaad49a30b,0x47ee8205b234b291,0x327361818a7128,0x47ee8205b234b2a9,0x327361817c3661,0x47ee8205b234b293,0x10e4c31df25275,0x47ee8205b2349a7c,0x327361818a5913,0x47ee8205b277a777,0x47ee8205b234cda8,0x327361818a8c3f,0x47ee8205b234cdc0,0x327361817c5178,0x10e4c31df26d8c,0x47ee8205b234eb95,0x327361818aaa2c,0x1ac7bdf5e37c3c8,0x2630e2c176dbe7e82,0x47ee823f6d372956,0x47ee823f6d6bfb72,0x47ee82e4b9e45b70,0x47eec2d5a2a06e8c,0x18167c8154f6b26b,0x47ee8205b2349a95,0x47ee8205fd905eb2,0x47ee8205b2349a57,0x47ee8205b2348efc,0x47ee8205b240c162,0x47ee82059df6d187,0x47ee70860006b574,0x18162a31b25cf953,0x327361818a592c,0x47ee8205b2739f07,0x47ee82f11fa49531,0x47ee83e4f0bdb21c,0x47ee8205b277afd9,0x47eeceaa9fe66db4,0x327361818a58ee,0x47ee8205b240c172,0x327361818a4d93,0x47ee8205b240c17a,0x32736181884532,0x3273553ba9faaf,0x10e4c31dfe6146,0xb076362092089a,0xfbba19ca8872a0c9,0xfbba19be428618a2,0x47ee83e4f0f28438,0x47ee87b8570cd84b,0x47f11bd2297170da,0x1818d57ddbc7b4b9,0x45d58256d1ee58a,0x27ae12739e67f9836,0x47ee8205b277a752,0x47ee8205b277a475,0x47ee8205b2348f38,0x47ee8205fd905366,0x47ee70865fa03753,0x18162a3211f67b32,0x47ee8205f8077043,0x47ee8206e898b1f2,0x47ee87bc792c6e06,0x47eeceaaa01b3fd0,0x1bd490cc8ba47ba,0x32736181bf2b0a,0x47ee8205fd90534e,0x32736181bf282d,0x47ee8205fd90539a,0x327361817c12f0,0x32735586f98c9b,0x10e4c3694df332,0x639383bee675d1ad2,0x47ee8205b234d07e,0x47ee8205b3553c00,0x327361829cbfb8,0x47f030301c615772,0x47eeceaa9fe66250,0x47eeceaa9fd82789,0x1883715898db2c71,0x47ee8205b234e474,0x327361818aa30b,0x47ee8205b38a16aa,0x32736182d19a62,0x27b02b5d849d49e8c,0x27b02b5d849c663c5,0x27b02b5cc03e81942,0x327361818a5076,0x327361818a5091,0x47ee8205b23498e7,0x327361818a577e,0x327361817c1cb7,0x47ee8205b23498e9,0x10e4c31df238cb,0x327361818a506c,0x47ee7085fff677e0,0x18162a31b24cbbbf,0x47ee8205b2571de5,0x327361818a689a,0x47ee82af00f8d8bd,0x327361818a4d90,0x1a369de108d0d7e32,0x3273618178079e,0x3273553b99bd1b,0x47ee8205b23083d0,0x10e4c31dee23b2,0x47ee7085fff69a18,0x18162a31b24cddf7,0x327361817c2dd3,0x47ee87c09ad410d0,0x327361817c1331,0x10b434805af6e969b5,0x327355274fef60,0x47ee82059de6b615,0x10e4c309a455f7,0x3273829c65e0de,0x47ee7085fff6794e,0x10d3436bb41930,0x327361818a507f,0x327361818a73fe,0x327361822cf129,0x327f1df2f736bb,0x18162a31b299f5a1,0x10e4c31df264fe,0x18162a31fac68d8a,0x10e4c31e250111,0x18162b7c5ff52c20,0x10e4c405d17760,0x1817de06d171a4b7,0x21a070d6369e96,0x47ee820682e3f538,0x327361821cb66f,0x47ee8206843d8264,0x32736182d5ab34,0x327361821cab0b,0x327361817c135b,0x47ee820682e3e9d6,0x10e4c3eea189b8,0x47ee823f78cd0c72,0xfbba19cab0f84308,0x47ee823f78bcecba,0x327361aa0c055d,0x47ee823f78bcecbc,0x10e4fce47a8c9e,0x47ee82078d8b2244,0x32736182d7b39d,0x47ee8205f7c46361,0x32736181bb1a4a,0x47ee82f12b3a784d,0xfb988b2c109cc1cf,0x47ee82059de6b1dc,0x47ee8205af4aa40a,0x18162a14d645ae77,0xfbba19ca886075e0,0x47ee82059e9769d6,0x327361817c8eab,0x47ee82059de6b1d9,0x18162a14bf48751f,0x3273618228dd81,0x47ee8205984d6abf,0x1a369de108cfb5626,0x47ee8205984d6ab4,0x10e4c3040b0a96,0x327361817c1313,0x47ee8205e66065bb,0x327f1ddea9599b,0x10e4c309a4d202,0x18162a7c14ce00e2,0x21a053e33257f6,0x47f20d718c149e1a,0x47eef7e98facb156,0x18be40147699d7ff,0xfb988bc90dd0685a,0x47ee82a29b2a6cbb,0x47ee82a29b369f21,0x47ef503e2693dec7,0x181709e9d8ea22a6,0xfbba19caf67fea47,0xfbba1a5b2b7bf661,0x47eeda735731eb73,0x4721202aac5b28bb9,0x47ee82a29b2a6cb8,0x47ef503e2683a133,0x181709e9d8d9e512,0x47eeda73cdff1644,0x47ee82a29b26619a,0x1a369de10fb1aca8d,0x3273f2248f9ada,0x47ee82a29b26618f,0x10e56006e40171,0x47ef503e2683a2a1,0x11b2fb92414283,0x47ee82a29b5d41c2,0x327fbadbed147a,0x181709ea2153b6dd,0x18943fb7b155dc86,0x228028fcc3c7e9,0x47ee8206e855a4f7,0x3273618263dcca,0x3273618263d166,0x327361817c135c,0x10e4c454133977,0x47ee8205f7c46374,0x32736181bb1a5d,0x47ee82059de6ccf3,0x47ee8205af4abf21,0x47ee82059ebc0138,0x327361817ca855]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_8_0 : LevelNA s20_T 8 s20_d_8_0 := levelStepA_fast (nl := 906) (nx := s20_x_7) (decHints s20_P 2486 [0x91a546d65f80a814d81e65f3e865fd95,0x3d4d501c7b2375501c7778536b3401cd,0xd38f6d601c7b2375601c84d7775356d7,0x4b390bd4d9959999888ad701c46d99d7,0x1c80a876d1a801c50e1a3b1a3b1a701c,0xe5d76d117a5da01c14d110d57b517d80,0xd4d99e9d3d99cdd01c46d17d010d9ad8,0x1011c1fa848d7f01c7b27171bcde5dbb,0xdafafa10d7a1d131dfa5b1efae9d8ccd,0x95eb7a8a8a10df95b196010d05011c2b,0x10d310d10d4b3948d99510d9ad99c7d9,0xd9d7de0d010d8e0db0de0dd910d10d8a,0xac9a939010d02e10d11d20d27de0de0d,0x7d10d4b39ccd999910d8ad994a0010d3,0xd10d08de0d8e0db0de0d10d010d010de,0x61d19468d61d1e411d20d37de0de0d10,0xdd9cb1a5fcd211c61da4d18d18d48a4d,0xa878d1a0e75f5aced75fdad0e1a75f68,0x61d595918d4411c59ced444547d75f80,0x572dd18d7451dd511cd9cb1a598d411c,0xe8d611c7b2775611c2929cb18d77d8d2,0x711c29ead18d777093b7b5773dd59458,0x99883bd811c47d998882bd711c7b2775,0x1a5811c4b391be8d995c9c9a94bfcd99,0x867d1a82a2a82b02a0a11c1e1a582ad9,0x77749d574bd57520fb11cd91a2a2a80a,0x2e70057759d5886dc11c7b2775c11c11,0xe992a02a592a5bdd11c7b2775d11c39d,0xdd592a002e1a51a52a4b391b86d99502,0x592a80a869d1e59e11c7b52a2a86b595,0x5121c3d9191a6021c1a1a68d331f69d3,0x993999fcd61d09690961d221cd941a1a,0xa7dd5995fd9d5d59521c4a1a885fd9a9,0xa5a098f4d84d78dd8b4d7396d66d14d2,0xf80a89dd1a1e85f0e1a1cd46d993a5fc,0x1c63d1af21ccede21c1adadd21cadd85,0xddd80ad5d1a5cdd131c0a7bd1a0a5a52,0x32a88a9d95f80a889d1a0e95f797995f,0x6d1167d156c78d38888abd566d66d9dd,0xf9dcbd96d87d66d77d386c8b89d1a0e6,0xa1ef9d39d256cead6bd7008fdda5db9d,0x89a5f0e5a095a0edf9ddbd986c7b99d1,0x2a032a2ac9da5f0b4b77d5a1a0ea5f89,0xc86c4b8ba9d1a0231c356c47dadd992a,0x32aa0ff86c90f32ed333331c0592ac9d,0x1a1a5531c59d9441d09a0f097b52ed6b,0xcb0f31e59731c3998d6961d631cd9594,0x90ad3b4d785b5f59d91a1e592a3ed196,0x3edca5a09fbf4df9d7590f7db0f2a055,0xc3d91ad31c5954d1a1cd2a996b359c5f,0x1c2a0ad919d9d861af31c0af31c0ae31,0x5592a2a5ed0a8ebd0a2a2a141c635904,0xeb5f80ad9d9b5f795a090a42ed51a7b,0x1f73830ad6a3383057edb5f80a86ed1a,0xa0e0ad396cebd6a6a0ad1e92949269d3,0x7b5f7df7d592a8ed0adfbda96c1b6ed1,0xc4b90f79d5901f7a8a8a55ff95b19650,0x4bf99edf7d11fe96c0bd0f1a0ef7d496,0x5edcacac5f899a69a0f0971d5a5a095a,0x41c592a3590cdc5f0b2bfbd5a1a0ec5f,0xd1a4a4a541c03ac9a9399902a02a2a83,0x4d7b5a4d572d553ed2a0cd1a6c2b1b7e,0x2d841c0d9d7a8a6b9867bd51972d2cda,0xed7b27229d959d9d541f82cda4d8bed7,0x39a941f4b3999393b272293b5981923b,0x5f0a51f5a6c0a2a0094f191a1efb5fb5,0x2a61a7a8af95b1965196b7b5fb52a2ad,0x3b5903efdebd732a2a74f0a9a6cefd0a,0x41cd5d5959095949a74f5edd5f0951f7,0x79ddd590b41e593cd941c0b45997d599,0x5797d554cda41c0b45961f59a41c5959,0xa6ed50db41c297b2261f7b297d77cd57,0x9d99beb0924559dedb41c7b2785b41cb,0xeed528dc41c7b277b5c41c99d2e59795,0x38d79fed99d41c797eda9d4cdaad5979,0xed9950b79c94b39394b393cd99993cd8,0xde5f09095944597a57b559d41c4b398d,0xdeb090fdcade41c0fd8b6c6b85e41c96,0xab6cf5f210f6a3f0d3337b273d4d99ca,0xade41c81fdb6c397d59e41c0ddbb6c29,0x7cd3051c33149d756cd8d385857b237f,0x93f0d3151c7b206f788d051c1fdfb6c3,0xfd251c7b276b3251c777333836a3e934,0x51c21dc0d29291fd092981f0929e9292,0xd16f351cddf29eb093351c00dfbd70d3,0xd191f87d451c18ed86d88d36f3126f66,0xd131d90d30dda856ce8d99fafad9983f,0x99cad090fd451c16f4c6c2fdded993a1,0x9551cb9d56fac6c2959043c26b36b359,0xb19630e9b2975966f551ca1fcc6c3595,0xd651c76fec6c35959651c7a7a598af95,0x69092929a1f294bf9751c7b2f9d7594f,0xdf29eb0959851cdbd1e298976fab899a,0x951c0ed5bd04fdfdf359f7d086f851ce,0xb4a03ac9a93999fae9d66f88943c9ed0,0x8951c86f1d6cfb28d9959b56c2bdf6d9,0xb4c51c01daedc2dc51c1ed3e69e3d83d,0x90cdc9dc985fd8988b1fc51cbbddf690,0xb8912d92d1ec93ac98d1f89830fd51c8,0x90b40590553c59d51c3bbb16fc999092,0xd852a2a96f7d6c5926f52a05902a5595,0xc1f8d6c33eed2a0301a385502ad56c09,0x6c6b3592a1a597a8a8a59f95b1962a2a,0x2ae56c19dd7de0dd92a2a8a1e2a5fd9d,0xad6cab36faad05d02a02d11db0d20d2a,0xb3902a08a6f2a2a00e2a0a4f9902a6dd,0x2a099e7d02a30fbd6cab91f4cd5902a4,0xabfed302a0990066cc5de1f992a2a00e,0x594a002a3ac9a9391e2a253ccd6ca43c,0xe2aa9b6fa99902ad1fdd6c5b3fd38d,0x2d11db0d20d166c29d08de0d2a00e2a,0xa61a1a5c6fd9453ced6cab46f71f2a2a,0x1ad53cc6f80a6e6cf1f1a0ec6f00c6f5,0x6f0a7a7ad6f8af95b1968507b5d6f3d9,0x27373296585e4fd6f80a9e6cd4f1a0ed,0x537b502f261c7b2375261c3d4f383293,0xc7b2375361cb4f29377037a8af95b196,0x812f060f461c01bd53c363c303e6f361,0xb39ce6c02f9954a03ac9a9394b391e99,0x63c18d264863c6561cd968df4f6461c4,0x8822f661c849226661c4924949226229,0x2f39396a939a9a9fcd3939815f761c39,0x95b196501a7b5961c1a0b761c861ca92,0x173c961c80aaf6c35f1a961c51a7a8af,0x5a093b59f4f50e1aa61c1aa61c273c1a,0x1cdad273c0a45fa61c80a8373c1aa61c,0xf7773cd61c78df1fd1d65673c5b61cb6,0x71ca947d45fd53c173c998f5d492b35,0x96625771dd77b575963c7b272dd72737,0x1c29773c29863c209df7a8af9b9b9291,0x9f0f99d8d3d9a73c5f0f171c7b275717,0x27f0d777b73c7b227722fe8d02ffa399,0x1c7b2777171c291c73c6a1e90e294922,0xf73c7271c7b2717b73cf5de73c321f17,0xaa1d131dfadafa21ffa8bdf1371c1fa8,0x963383c05371c2bdafafa99790dfa5bf,0x39c9b63c9999f8d5eb7a8a8ad1df95b1,0x1d8ad1d09d85399d1d4b39f73c995d1d,0xdb0de0d19d0d1d8e0d363ce0dd9d1dd,0xd3999d1d11d20dadfe0de0dd911d25fe,0xf993bd4a00d1d3ac903912f483c099d1,0xd1dc5d12f9960fd1d4b39bdf0e99c915,0xfe0db0de0d29d8e0d70fe0dd1d0d1d0,0xd9194611d20d283ce0de0dd1dd1d11d8,0x22891d19419a9394b39c9327b229471c,0x9322a71ca93939971cca9a6969865d49,0x9ad9194194922f00cf00cf909b99a696,0x92949730ddadaa939a921d82d82d9a69,0xd21d29e929b71c294922765d49349492,0xb097c71c21d82d70d00d82d292921d82,0x71c1dada683c49149583cc71c21d21de,0x130ddada5bfa30dda30d783c30d130dd,0xd32f9a699ad71c583c30d30dda997a1d,0x3d0ec93ac942f12d8912df71c8993d93,0x6f71c12d12d583cc999092b8912d93d9,0xd20d20db0de0dd991d91d8a91d91d194,0xdb0d683c20dd9091db0d20d91d20db0,0x91d081ca9c9c9a991da9393991d32fb,0xd20d20db0d20d20db0de0d91d091d91d,0x5181c0d942fb0db0d783c20d91d91db0,0x5852a2a80a8f6f1a181c2a2a00181c1a,0x552f281c7b2375281c30ad3832932378,0x7b2375381c07f70597a8af95b196537b,0x54a03ac9a939990992a2a02ad83c381c,0xa5051e1a481c1a481c1a2a4b39852f99,0x581c67d22df6f057b52a2a80a817f1a2,0x7b5757b274bd7786fd17fd2d0ad7093c,0xc093c064d7a8af9b9b929196625720f7,0x193c981c7b2757981]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
def s20_d_8_1 : List (List Nat) := decSt W_tab 365 [0x47ee82059de6ccf0,0x18162a14bf6f14ea,0x327361824d74e3,0x47ee820598740a8a,0x10e4c30431aa61,0x47ee823f6d293fbc,0x327363ab0c3de1,0x2630e2c17963c01e5,0x2630e2c44e2c64d5f,0x47ee8205f7c4b48d,0x47ee87c8dea9e383,0x47eeceaa9fd8841a,0x327361817c6f54,0x47ee82059e6ab15b,0x327361817c132f,0x47ee82059e6ab0d0,0x32736181fc247b,0x32735527d3ea1d,0x2630e2c176db08535,0x327734f0751bb2,0x2630e2c4d2f459afb,0x2630e2c176db04d9e,0x1ac9368917bf3b1,0x327361817c1318,0x2630e2c0b1383fe27,0x2630e2c176dd2d29c,0x2630e2c17e47dc3fc,0x327361817807fa,0x1ac936888ce071e,0x1ac9368946607ed,0x47eef7dcc7aa123c,0x47ee823f78cd21bc,0x47ee833baaab6b65,0x4721202aa802af9c4,0x327361aa2a5fdf,0x47ee823f78db473d,0x32738f02448089,0x47ee823f78db473e,0x10e4fce498e720,0x47ee8205af8fb3b6,0x3273974640abd4,0x47ee8205fac4c2ee,0x18162a1521bfcd5b,0x47eef912ab95dc43,0x47f20d711df92969,0x47eef7e921ab9771,0x18be3f77797477a2,0x47ee82f12b3a8d97,0xfb988b2c109cd719,0x47eeceaaab7c661a,0x47ee82059e050c5e,0x47ee8205af68fe8c,0x47ee7069240dc51a,0x18162a14d66408f9,0xfbba1a004a01f168,0xfbba19ca887ed062,0xfbba19be2e569604,0x32739813c8fbe7,0x47eeceaaab8a8b9a,0x3273974333f8f5,0x47eeceaaab8a8b9c,0x11316817482b7e,0x327363adf23b96,0x47f1e4329c4026be,0x47ee833b8231e375,0x1817e3eb18eed956,0x47ee82059f1177d1,0x32736182a2eb7c,0x4721202aa57b171d4,0x47ee82059e050c5b,0x47ee706938393c9a,0x18162a14ea8f8079,0x47ee8205faa64a9f,0x47f00cd5f6613ba4,0x47ee8205c3947619,0x1a369de108d19b0a8,0x47ee8205c394760d,0x3273554cfdaf59,0x47ee8205c394760e,0x10e4c32f5215f0,0x18162a14ea8f81e6,0x47ee706938393e08,0x10d326a3f6ddea,0x327361817c92f2,0x47ee8205e6607b05,0x327f1ddec7b41d,0x10e4c30a5b22f5,0x18162a7c14ec5b64,0x23bc7eaea9d9cc79,0x21a0540e796350,0x3273b450934bba,0x47eef7e94a6000bd,0x47eef7e9be0c8f7c,0x47eef7e94a1ceb3b,0x18be3fb148984e67,0x47ee823f6d67eaa0,0x47ee823f78cd6a73,0x47eef7dd072cc8af,0x47ee823fcccea2cc,0x47ee82e4b9d6291f,0x47ee823f6d28ee7e,0x47ee823f6d28e323,0x47ee823f6d351589,0x47eec2d58e62b10f,0x18167c8140b8f4ee,0xfbba1a1d2ee7bc3d,0xb07636bcca559b,0xfbba19cab0f0242c,0xfbba19f7fd7a6cc9,0x47eef7dd072cbd4b,0x3273b427ff68fe,0x47eef7dd072cbd4d,0x115a9a72ea5d2f,0x47eef912abd0bd9f,0x47ee823fccce9768,0x327361aa4ae66f,0x47ee823fccce9769,0x32738f5637d0b5,0x10e4fd388c374c,0x47ee84763042648c,0x327363371c9999,0x47ee832fb8d2aa4d,0x47f20d711fdce87e,0x47f6b3a210bd0f8c,0x47f20d711e340ac5,0x3273621df7780b,0x47ee82e4b9d61dbb,0x3273621df7752e,0x47f20d711df9147f,0x327361817c1319,0x47ee82e4b9d61dbc,0x327434433f5708,0x10e5a22593bd9f,0x3273b4310ee21d,0x47eef7e921cc1e01,0x18be3f77cd67c7ce,0x47eef7e921917fa4,0x327363b3be3700,0x4721202aa8022c59e,0x4721202aa8022c2c1,0x47ee823f6d28ed0e,0x327361aa07dae1,0x32738ef692265b,0x47ee823f6d28ed10,0x10e4fcd8e68cf2,0x47ee823f6d28fe26,0x47eec2d58e52737b,0x18167c8140a8b75a,0x47ee823f6d4b720c,0x47eef7e9985eaa75,0x1a369de10b58b0195,0x47ee823f6d24d7f6,0x32738ef68e1142,0x47ee823f6d24d7f7,0x10e4fcd8e277d9,0x18167c8140a8b8c7,0x47eec2d58e5274e9,0x112592fa1014cb,0x47ee823f6d29193d,0x327f57adeb8ae2,0x18167c8140f5f13c,0x18167c8189228925,0x18be40a93b9c2663,0x21f2c064929a31,0x47ee8205f7c4638d,0x32736181bb1a76,0xfb988b2c109cc1fb,0x47ee82059de6f098,0x47ee8205af4ae2c6,0x18162a14d645ed33,0x47ee82f11fd5567b,0xfb988b2c6a6a5393,0x47ee8205f7c4634f,0x47ee8205f7c457f4,0x47ee8205f7d08a5a,0x47ee82059df6d1d3,0x47ee70e92e083f0c,0x18162a94e05e82eb,0x47eeceaaa0172efe,0x32736181bb1a38,0x47ee8205f7c457e4,0x32736181bb175b,0x327361817c1308,0x327355812d9131,0x10e4c36381f7c8,0x47ee82f12b3ad64e,0x32736226b1ee07,0x47ee82059fd2df7f,0x47f27d63ebcb0ba7,0xfb988b2c109d1fd0,0x47eeceaaab7caed1,0x47ee82059e6cb949,0x47ee8205afd0ab77,0x47ee706924757205,0x18162a14d6cbb5e4,0x47f27d6490f80c10,0xfb988c17923c4a9d,0x47f27d57d1664c24,0x47ee82f17f3c0ea7,0x47ee82f11f965a59,0x47ee82f11f964efe,0x47ee82f11fa28164,0x47efc030f465784e,0x181779dca6bbbc2d,0xfb988b2c50546836,0xfb98d7d1127e2320,0xfb988b2c109cc1bd,0xb07636204efba6,0xfb988b2c109cc1ca,0xb07636204ef04b,0xb07636205b22b1,0xfb988b2c109cc1bb,0xb07629c632e853,0x47ee84e1059e0a4a,0x32736382785dfb,0x47ee83ab15d93c4f,0x32739785c36247,0x47ee8205ddae6c97,0x47ee8205ddba9efd,0x18162a6faf1def52,0x327361817c1e39,0x47ee82059df769fa,0x327361817cab2f,0x47ee82059df71301,0x327361818886ac,0x47eeceaaff7de72a,0x47f030301c532521,0x47eeceaa9fd832dc,0x47eeceaa9fd82781,0x47eeceaa9fe459e7,0x18837158849d6ef4,0x47ee832f1c575051,0x3273625223574c,0x47ee8205f1f85c8a,0x47ee8205f2048ef0,0x47ee70e0ea32c8ea,0x47ee82059df6d1d5,0x327361817c130a,0x47ee82059df6d188,0x32736181884533]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_8_1 : LevelNA s20_T 8 s20_d_8_1 := levelStepA_fast (nl := 906) (nx := s20_x_7) (decHints s20_P 2125 [0x1d52ffa99193c9949db2d34a293c64d5,0x4d6a1e90e2949222f0d777393c7786da,0xc6fd593c64d3493c981c7b2777981c16,0xa131dfa5bfafa493cfa1fa1fa1b2d393,0x8af95b196607b5612bdafafa071a1d1f,0x693c2aaaa893c127c0a693c0aaa5197a,0x90aa93c19993c861a6b591a9a893c693,0x980a8b93c00e7951ad9795a090a47b55,0x93c01115dd537a8af95b196017b50797,0xa1e92949231f7000159011d93c727c1b,0xa695a5a094bbb1127f827c1c93c01716,0x993c898988d93c3b00e890971dab899,0xea5197a8a6b9863993cea7b51ad5a93c,0xa3c490a3c7b227eaea1a3c1b1ad0a3c8,0xdbaba297b22ba77baba3a3cbac93c592,0x188537a8af95b196037b50eba7b27550,0x7f00d27f894a3c114a3ce27c32a3c083,0xa3e934937a3c3498a3c297186a3c7b23,0x3c29e9119a3c337c3a3c33118337f736,0xa3ceb09770d00d00d21dc0d292900d9a,0x90b4c2d0e01df93c1e69e3d83d0e00da,0xbb36d932d196091cd963b90e01daa3c6,0x32d81d62f291c47f34926291c3223263,0x9a47f69696391c696961d32d81d9a81d,0x9396a939a93980b3c491c398857f391c,0x72d72d409891c72f888491c57fa962f3,0x82fb1d72d72da91c72f32d3b1d72d686,0xdb987fa93aa93982fabe949287f7b32d,0x91c6ba0da9c9329c91cd91992f92f632,0x92f91c140d6196e91c72fd919b1d0a6d,0xda7fa903997f82ad9a899a698c4d4914,0xe1dab6b32d9be1d68632d32d409b1d60,0x9382f2332d19b7f5a1c32db1d6b3ce1d,0xa1c49267a1c6b3c1e249492236a1c194,0xbb3c8a1cb7f3939e7f32d8c7f7a1c496,0xc7f39396a987f0e39a9a93939f7f9a1c,0x5b197a8a6b98623d64b7b58a1ca99a1c,0x47c219fb3c823d847c72ddb3c72dba1c,0x9196a7fb7fa93a947c39c4d6b3cabe97,0xca1c4b32d190c3c00819819ca1cca1c1,0xd9a2de92c47c40d4b32dca1c1c3cca1c,0x26a1c492e922e9d47c62f39a947f699a,0x1ce97b229e9ea1c5c3c249212c4d4c3c,0xdc0d82d82d299ac0d9a21dc0d29e96a,0x108ffa1cc0dc0d82d6949fa1c00dc0d7,0xedafaa9daa930d89c3c10b1c1da87c3c,0x39c93a0b1c08f0eda6b49c7fa1d131d0,0xa8dc3c891b1c8992d8bc3c699a1c3a4b,0xd93da96992d57f2b8993d93dc992dc93,0x8a40df95b196019397b51b1c92d08f92,0xc3c397c3c63940d392b5bea3c6397a8a,0xd02d0e20de0dd940d40d8a40d3940db,0x40dcc3c20d18f20d20dd9e7fb0d67f04,0xc4a0040d3ac90390a939399940d3940d,0xc3a393a40d40ddc3c399c3c0e399b0b3,0xfb0d77f02d0e20de0d40d040d040d9a1,0x1d81d61d28f20dac3c20d20d40d40df7,0x61d2b1c1981981df2d2b1c81d81d61d6,0xaf90ab9319681d38f2b1c83b1c81df2d,0x61af4fa9394b3938f61d40b461d5b1cc,0x1caad967b1ca0dca3b1cb96b1cd9191a,0xd2cb1caa0d3c19bb1cd94ab1c4a0a88b,0x58f32c1c80a2db9f2d48f398a7d69806,0xc9a6968f6960d458f43aa68fc57ca2d3,0xe92929b9abf2d5d3c49f2d29b980d4d3,0x6d3c3c1ce9a60c2929b93c1cabe94929,0x9a93aa938fc93ac9c9888f4c1ca9c988,0x73dcaf9b9567c4c1c3a5c1cc96d3cc9b,0xf492267c1c491492249262767c26667c,0x6961d73d81d9a81d73d81dfd3c7c1c98,0x19a90e3c8c1c9a6998f6968c1c9a890e,0xaaa0e3ca9a9fd3c3960a90e39a939aa0,0xc1c5197a8af95b196400a0a9c1c9c1c0,0xac1c3d90a3e3c9c1c2e3c590a1e3c599,0xf67ccc1ccc1ce67cbc1cd94e3c471c5a,0xd090a0a458f41a559dc1c4a19471c196,0x3c177c0a6e3c190eec1cd9d9ec1c7913,0xe491e3c7383b8f6a338306a8fec1c8e,0xa2f477c496e3c190eb8f6a6ab8f1e929,0x3cf95b1966b07b5ffdffdf992fb2fb8f,0xb1b7e3cf90effd3a2d3cf93a7a8a8ade,0xd2e3c094bf9c8fcaf9b94bf93affd3a2,0xe3c190ec8fcacac8f899a9a6968f6971,0x3e3c99aaaa19a9bb3c2fc8f877c9a1b8,0x2fa9a91ba8f194a4a1d1c03ac9a90390,0xd80d2d1c8b567c686b93680d480daac,0x9c90f3c493c1c322980f3c2d1c3d8f38,0x97a8af95b1966f9d2f7b5b9a94c1c3a3,0x2792f3c4aaaa15de77cd2f82f3caa5b1,0xc50d4b24d7b227224224d42462d33f3c,0x961d61de8f5d1c5f3c22345d1cba6e3,0x1d46d1c7fd8e3cca6d1c0e690961d61d,0x8f3909f62d7962df8f6d1c7fd695f3c8,0xd4b0e399939399f3cc3d79c3d8d1c79a,0x99a81d468d1cf8fc3d39e8fa940b79c3,0xbf3c223c3c29329487c2262f39a947f6,0x1d6929e921de929d50c3e9499d1c687c,0xad1c21da2f70d00d98f21d29eb69c0d2,0xd3cef3c314919fad1c21d21d5f3c81d3,0xfa22f39da30d3929f30d130dbd1c1bbf,0xc19f30d30de8fa93a1d130d90d067c5b,0xdb0e3c5cd9a899a3ac9861ca93aa9bd1,0x2dc9861cc93a12d39f12d8912dcd1c89,0x4ccd1c12d12d4bf8f7beb2b8992d57f1,0x7fb0de0d25fd9aaaa8aaaaa19304c620,0xdb0d4b09fa6d0aab0d11daa267cb0d6,0xc9a9aaa90390aaa9504c39404caa5cdb,0xd77fb0de0d80faa0aaaa0aa92fa9604c,0xc39fb0db0d4b9f3caaaab0d11d467cb0,0xfed1c80a849f1aed1c50e1aed1c1aed1,0x1c49fd2d093cfd1c9dd22d10d5594a59,0x91a0a1a273c1e1cadd59f4a9ad0e1c0e,0x4c3e1c66d2a5592e1c1a2e1ca04c591,0xa5e1c5a4e1c4e1c804c0531f31f49f0b,0x591b19c04c861a0a5a2a6e1c59f5e1c5,0xb59d04c592e1c51ad979590959451a3e,0xf6c373c83f04c3176d0559e04c2e1c86,0x97c1bd04c5931f70ad6a1e92949217fd,0x7d5597a8af95b196505959f2f31fe2fb,0x14cd97c014c59594e1cf83cef6c473c0,0x95aab899a69091e5a4bf95a414c4e1c3,0x7d2a2a02a69f5e1c0b0be2f7b595e1c0,0xb2be04c594a03ac9a939990ff6c45f1,0x1ca0d60a0aa0d0a7e1c7e1c2a69f0a7c,0x71da0d6914c7e1c814ca0d714c0a0a7e,0x9a0da14c0a4aa0d8e1c5aa14cd9a0dca,0xbe1c714cd2d79fae1c22d40d6199e1cd,0xde1c914c4a97fce1cce1c814c34dbe1c,0xca0dee1ca0dee1cc14c2b190a80ac14c,0x1c714c1f1caa6190f1c0f1c0afe1cfe1,0xc8d14c4f1c914c3f1c3f1c814c2f1c2f,0xc224c007979a9fba7c889f0795f1cd14,0x311524cfa7c189f01424c1324c1016f1,0x9f0898f1c31624c0b7c199f037f1c330,0x19689f1c607b50a9f1c9f1c8989882ba,0xf1c5a924c0a824c0a9f1c60a7a8af95b,0xda0d0a660aa0da0d0e0a4bf1cd9a24c9,0xdd14c03fa0da0d0ad9d903f03f1919a0,0x6e24c623f03fa0d0a8b9f0a0e03f0ac1,0x39002c13f26de949824c2ef1cb9ff1d8,0x3f33ff9091941a1a523f102c3aa9a24c,0x1da0d8f24c1a0e33fe2de14c33fd9d93,0xa7ad9f8a6b9867b5d9fd9f4a134c33f7,0x8b6d019a0d53fd9f71da0d88234cd9f7,0x71da0d88f9f1ee9f880734c08019634c,0x34c8fd19a0d602c0ad91923d6b34ce9f,0x902c0af9fd962d234c0b4d34c802c4ac,0xf34ca70ca02cb9f9bf24cea19e34c819,0x53f4b39134cc02c13f75d4943f7b2c9f,0xe02cd8f60a4e02c0d923fb34cd02ca9,0x44c06196aaaa244cbc7c0a044c0aaa0,0xf9a9a69112cd2d4ad4949279ff02c22d,0x9fd9fdcdd594a71da0d312c34d244c0a,0x9fd597a7a598af94b595b193b5965959,0x9d5d59071da0d5592af9fd80a1af5959,0xda04c50644c0544cfc7c5051ad5dc6dd,0x844cc6d80a744c1aa5d1ec6]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
def s20_d_8_2 : List (List Nat) := decSt W_tab 365 [0x47ee82059df6d1a3,0x47ee82059de69832,0x47ee8205af4a8a60,0x18162a14d64594cd,0x47ee82059df6dbd0,0x327361817c1d05,0x47ee82059df6db83,0x32736181884f2e,0x47ee82059df6db9e,0x47ee82059df6db7a,0x327361817c1caf,0x47ee82059df6db6a,0x32736181884f15,0x327355276014b7,0x10e4c309b47b4e,0x47ee82059df74ee3,0x47ff3d968e71e79f,0x18162a14d645a761,0x47ee82059df6d17c,0x10e4c309b4715e,0x47ee8205af4a9ce9,0x47ee706923ef6377,0x18162a14d645a756,0x47ee82059de6ab69,0x47ee82059e99724f,0x327361817c9018,0x47ee82059de6ab49,0x47ee8533abf49c4a,0x327f1ddea952a8,0x47ee82059de6aab8,0x10e4c309a44a9a,0x47ee82059de6aaab,0x32736181781e56,0x47ee82059de6aaac,0x327355274fe3f8,0x10e4c309a44a8f,0x47ee82059df6ec82,0x47ee706923ef4ca7,0x18162a14d6459086,0x47ee8205af4a8653,0x47ee8205af712030,0x3273618188602d,0x47ee8205af4a863d,0x47ee82af00f6d054,0x47ee8205af4a8626,0x10e4c31b082608,0x47ee8205af4a861a,0x32735538b3bf66,0x10e4c31b0825fd,0x47ee706923ef56a2,0x18162a14d64591f3,0x327365c05eb5a5,0x10d3268facedf7,0x10e4c3521e10ec,0xb08dbf54a58580,0xb08dbf79b8ee39,0xfbba19ca88911c13,0xb08dbf53d6318f,0xfbba19ca8864a49f,0x3276875ff26ae8,0xfbba1a0049f9bd42,0xfbba1a0049f9ba65,0xfbba19ca88646326,0x327361817c1351,0xfbba19ca88605c36,0xfbba19ca88646d21,0x327361817c1d4c,0xfbba19ca88646d08,0xb08dbf53d63883,0xb08dbf4b2c6109,0xfbba19ca88647e20,0xfbba19be2e381d91,0xfbba19ca8886f206,0xfbba19caff31e366,0xfbba19ca886057f0,0xb08dbf4b284bf0,0xfbba19be2e38278c,0xb08dbf56c04cbf,0x47ee83ad1f877561,0x3273638b2a571a,0x327362a917071e,0x327361817c1393,0x47ee83ab15d930ed,0x10e6688196d0cf,0x32739785c356e3,0x23629b5e81f6,0x32739785c356e5,0xc0f463bcb0f,0x47ee82f9636bc510,0x3273622c756c8d,0x47ee8205ddae6c94,0x18162a6faf0db1be,0x3273622c7569b7,0x47ee8205ddaa6176,0x1a369de108d2bfc59,0x47ee8205ddaa616b,0x10e4c34968014d,0x47ee8205dde1419e,0x327361823f3cda,0x327f1e1e711456,0x18162a6ff7878389,0x10e4c41fe762bd,0x21a0aed2f79495,0x327361817c5881,0x2362757c0af8,0x327361817c5883,0xbd941f4ccad,0x47ee82074ae18d2f,0x32736182a8f22e,0x47ee82059e44a990,0x92bcf2f35c1f4980a,0x327361817c543d,0x47ee82059e441198,0x327361817c1337,0x47ee82059e441105,0x32736181d584b0,0x47ee82059e441107,0x10e4c30a01b0e9,0x3273981403dd43,0x47eeceaaff7ddbc6,0x32739743547f85,0x1131686b3b7baa,0x47f29c076ac373ec,0x3276411f5bfec7,0x47f030301c53b248,0x47f1871a960dcfb9,0x32757ee543a6a8,0x32748f361544d5,0x47f030301c5319bd,0x32748f361541f8,0x47f030301c531a52,0x327361817c1339,0x1292ed8810b9a1,0x2362757bc83e,0x47eeceaa9fd8316c,0x327397431173f7,0x47eeceaa9fd8316e,0x1131680b95d150,0x47eeceaa9fd84284,0x327361817c12e7,0x47eeceaa9fd8277e,0x18837158848d3160,0x47eeceaa9ffab66a,0x327361817807c9,0x47eeceaa9fd41c60,0x1a369de464e949aab,0x47eeceaa9fd41c55,0x1131680b91bc37,0x47eeceaa9fd85d9b,0x47eeceaaa00afc88,0x32cbc2e09acf40,0x1883715884da6b42,0x18837158cd07032b,0x8ee797a8771437,0x47f1e4329f13c639,0x47f1e4329c7b081a,0x32736252234be8,0x327361817c1350,0x47ee832f1c5744ee,0x32747ea5c07e3a,0x10e5ec8814e4d1,0x47ee833b82526a05,0x47ee8385e4989d52,0x3273628f011e97,0x47ee8205f1f85c87,0x47ee70e0ea228b56,0x18162a8c9c78cf35,0x3273628f011bc1,0x47ee833b82136b26,0x47f00cd5f681c234,0x47ee8205f1f45169,0x47ee8205f1f4515d,0x3273557b5d8aa9,0x10e4c35db1f140,0x18162a8c9c78d0a2,0x10d39e55e02ca6,0x47ee8207a1d55c5b,0x32736182e5ee7c,0x47ee82059f12c6e0,0x47f6bf6a2b9b6e2e,0x327361817c6833,0x47ee82059f116300,0x327361817c1332,0x47ee82059e6086c3,0x32736181f1fa6e,0x47ee82059e6086c4,0x32735527c9c010,0x27b02b5d849c66da8,0x1bd6095fbfe77a3,0x1bd6095f354a029,0x27b02b5d849c67ec0,0x327361817c1307,0x27b02b5cbef9a1e31,0x27b02b5d849e8f2a6,0x4721202aa5792f985,0x4721202aace6484d8,0x327361817807e9,0x27b02b5d849c25890,0x1bd6095f3508b10,0x32741f99a9afcb,0x65d270a9bf75c9565,0x47ee82059de6b780,0x32736181782b2b,0x47ee82059de6b782,0x10e4c309a45764,0x47ee8206d125ac1f,0x327361825390f4,0x47ee82059de6ddff,0x327361817851aa,0x10e4c309a47de3,0x47ee82059e0d37ed,0x327361817c2dbe,0x47ee82059de6982f,0x18162a14bf23ddbd,0x327361819eab98,0x47ee82059828d35d,0x1a369de108cfb3c7c,0x47ee82059828d352,0x10e4c303e67334,0x327361817c48d5,0x47ee8205e66065a9,0x327f1ddea93ff1,0x10e4c309f1779c,0x18162a7c14cde738,0x21a053e30dc094,0x32741f99a9b9c6,0x2362facf5e7e,0x65d270a9bf75c9f60,0x47ee82059df4f25f,0x3273618186660a,0x47ee82059df4f261,0x10e4c309b29243,0x47ee8206d125b61a,0x327361825390fb,0x47ee82059df518de,0x32736181868c89,0x10e4c309b2b8c2,0x47ee82059df4ced2,0x47ee82af00eaa7d9,0x47ee82059df4cec7]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_8_2 : LevelNA s20_T 8 s20_d_8_2 := levelStepA_fast (nl := 906) (nx := s20_x_7) (decHints s20_P 3388 [0x744c797b5559612cd9ddd594a944c559,0x992afbad50dd04c771af3aff9d58d89d,0x9fd1ad3db44c5d7c33da9de04c99844c,0xfd1ad9d9595913d7b590962d6b5949fd,0x579e44c8d7c5594af9fd80ac44c59599,0xec6d1a579054c79f44c9d7c51a5c6dd9,0x95d3d354c559254cc6d80a154c1a3af1,0xd0962d479ba55958d58d5af7979612cd,0x8dba89fba154cd6d654cd97979554c13,0x50d5af79954c58d854c2e7c6af11a0e5,0x2924d27c44c79a54c7979ba99dbad99f,0xd7af5e7c6af11a0ebad50d50d2b3bdcd,0x3fcaca63f63f7fd695a095a095a8afba,0x99af63f0b1b854c71d1a0e63f42da9f6,0xfc9c3d39254c994af797973f7973f7,0x59799af8e7c1b954c01a790b79912c79,0x4c022d22da12ca12c064c080a10d58bd,0xa3037a03b7d3b2d4a0b7d164c122d116,0xdf311b7d264cce7c3b7d5af01b7d34a4,0x7c66dc12c00afda8da8d264c89893df3,0xc13f7c8864cabd0b564cd12c88464cee,0x8a59f9b9ab5919665910d5959a12ca64,0xa12cc64c6f7c83f5959a12c64d597a8a,0x1f12c574c1ef7c880bf64ce12c888aaf,0x11edd1674c8af7c8074c018664c22d11,0xdb7d11b7d11122d11774c108c1554c01,0x4c308c6cd654c3afd150f674c1122d22,0x2949283f716cd1a74c3df111b7db7d97,0xbb1193f508c6af113df1836cd6a111e9,0x4c9a4b8900dc64c094bf9a8d89f9b94b,0xea8d00d524c00d77de6d974cab898977,0x1aaf9911afd1bafa8d893f854c71d10,0x1baf708c1954c01187d4a0013ac9a939,0x24c70d264c89a5df0d064c82b0596d5b,0x4cf74c85ad7e74c808c06fa1d0300bd6,0x84c07b04c7a5df0d184ca08c084c17f0,0x84ce08ca74c1a3af1ea5d0384c0c08c2,0x3d49249784c836d2684cbf3c584ca5d4,0x2d36a83722cb2d11d2d622c984c218cb,0xccaf418c6cda54c33722c383f74cd2dd,0x898900d484c29e90bd70de92929e9722,0xe0bd70d70deb00d21dc0de2f2989caf,0xa001584c183830daf0bdeb93f7af71d1,0x8c18af01a1d1822c131d90d30ddaf2ff,0xd43d3ac9c93aeafc2d9a69699a1daf61,0x1dc2dc2deaf01d1ed514c69699ae3d83,0xeafdbc74cd54c71da0d0eeaf01d724c0,0x2dc9d69fc9c93a8989a3f89a3f89d84c,0x3898dbbaf9af071d892b89a22c8912d9,0x6d863616d3630a3f818c332b73f0004a,0xd4a2da2d60d316d16d41d360d60d16d1,0x1d19a2d60d660d660dc1dd14ca2d0e60,0xb3f32094c0ec1da2d60db3f60d9bc1dc,0x94c51d3be2de2df909194e2de14c51d5,0x197a8a6b986ea33b7b50ee2d52da2d1,0xc0b460d594ceaea494c52da2d8294cea,0x68505952da2d3394c7b2b3f194c79294,0xd694c59079795951d59057a8af95b19,0x60d451d5794c128cba73694c797941d6,0x94c5959797951d5951d51d5d95941d09,0x27894cbad6dbaba99fd6d0e7941d60d8,0xd0941d0ebac3f328c351d50d0eba29ba,0xd8c3f851dca42d42d7fd6942da9f0941,0x28cb94cbcd624ce6d899cd41d60d0e42,0xd00d29e9e9293e94c3c728cc94cacd5,0xf52d370d00d00d21dc0d00d2900de6d0,0x1d69699ae3d83d9a69699a0e00d3bc3,0xd9360e01d2bfaf52da2dc2d0e01d724c,0xbf8af95b19616d316d60a607b50a0bf3,0x21a4c0bf5a0a4c0af94c0a0e0bf7a7a0,0x93226e22c3f94c383493e93716d38636,0xc7b23037a8af95b196637b52a4ce22c2,0xd4a4c3016d3a4cf22c7b2326f22c3f22,0x6d4b3939993985a4c016d032c01a4c16,0x4032cc93a4c392a4c3964a03aa9a93a1,0xdaa4c9bc1d199a4c49f2d8a4c27a4c62,0x85d2b3f13f85d85d1e491e24949222c1,0x85d85d49da4c49ca4c1e2ba4c85d4922,0x491e26490e85d1e496e21e492228ea4c,0x93b4c39c1d62bfc1d6b48d3f85d85d49,0x1d23fa90e39a9a939d94b4cc1dc1d19a,0x3939c1da939d3f393b0ec1da9a91e39c,0xe39c1d7b4cc1da9a96b4c39395b4cc1d,0xc393960ea939393bc1d0ea92e391ea92,0x95d3c2f57c77b23bc1da9a939394bba4,0xc3bf4d3c7b26e57c227b52522497a4ce,0x8b4c7a8af9b9b9298a4c7b219626094,0xb4c39aa4cd9ab4c69b4c3bf2962223bf,0xbf297b222ba4c6d3c067c2a4cda4b399,0x9494929ca4c7b2abe92e9227272bb4c3,0x26deb4c3db4c3bf7b1e23bf1cb4c6a1e,0xd3f1da8fb4c1232c7b2fa4c122bbea4c,0xda1d10edafa2bdadb4cda81c4c1332c,0x7b52bff1d36332c2b0eda6b491bf31d3,0xa8a8af1df95b1967d3c167c33c4c3939,0x1d4b396fb4c39f1d4b393b4c4b396397,0x78f267c4a4c1e20de0dd9f1df1d8a39f,0x11d20d20d0c4c20dd94b4c02db0d0f1d,0xc4c0e3999f1d4b395b4cf1d5a4c39f1d,0xb4c4b394a00f1d0a903a88f367c5a4c4,0x20de0df1d0f1d0f1d4b39391c4c39396,0xdf1df1d7b4c02db0dad3c467c6a4c1e,0xd5c4c3be2df9091947511d20d20de3f2,0x949795d194cc9f95d95de9e9494977e2,0x5e787c4c95d95de9e94949776c4c95de,0xf95d95de9e9494977570e95d1ee93e49,0xd9cc4ce2de2df909194bc4ce2d99584b,0x94bf992b0ee2d3a3aa9a9e2d134c9999,0xec4ce2d3a3aa9a9dc4ce2d9999e2d3aa,0x95993a3a1ea92be2d3a3aa9a95e99e2d,0xda4d72d72d2be2d3a3aa9a92b6c4c999,0x432c0fc4c7a8af95b196634c51972d2c,0xd4c2d4cb6d1d4c432c2cda4d590d4c59,0x13d72d79234cd9794090b455919734c2,0xb5195d4c532c13d72d83d4c19532cf9f,0x9632c934ce94906d4c7a8a6b98619497,0x8d4c8191949197d4c632ce949493d4c1,0x9496bf19732c143f6a1e9e949490d4c7,0xc0832cb34c053f88ad4c09d4c732ce94,0x5d4c193aeb4a03a3aa9a91d4c9988dd4,0xe1d68673d23d0ee1d409832c3aa90b0b,0xdb68ceaea73d23de1d0e4c8ea0ea023d,0x4949224e4c932cd68c249047c22e4c73,0x95e4ca32c49932c226a32c4910e4c1e2,0x39601e39a9147c39a9a93939ea0ea19a,0xb196596e4ce1dc32c8eaa9b32ca95e4c,0xcc32c591b1ad7e4c59c32c5197a8af95,0x196c34c7b58d32c9e4cd9f9e4c8fd8e4,0xcd32c352da2d3ae4cd32c0197a8af95b,0xf32c7913d409e1d0b4ae4c234c559be4,0x3ee4cf32cde4c13de1d7bf19f32cd9d9,0x42c10ee90e497e4c70f4c36a343ffe4c,0xea2f4c042c1f4ce9497bf19042c6a6a0,0x9a97a8a8a4f4c6b98633f4c7b5142c19,0xa9819a9142c3aa92bde4c19142c3aa91,0x4a4a242c03a0a90be4c53f8e4c99ea19,0x9594440b445f4c59eaa93aa92bee4c19,0xb7e4594cd34cd9342c0e0b4446f4c59d,0x2cd9090b4487f4c3b59342cd9342c2e0,0x224d6bf7b27f4c62dbf4c862d89f4c34,0x50dba7b1e278f4c24d22224dcf4c824d,0x79862ddf4c442c24d7b2494442cba7bf,0x98c3d542c79ee4c4b39399f4cef4c62d,0xc3d5d4c4b3999af4cc3d0e39ff4cc3d7,0x5c867542cc3d4b39df4ca940b790e39,0x9e0cd0d037a8a6630eb936bb37b52190,0xf4c19642cc68c2e4c9a4ce949f34c1e3,0x4c8d4c5c4cd9bb3819105c642ce9493b,0x4c30d9d4c247cc7f6c4ca9105c3aa9aa,0xa3e9e933494933305c3249205c7b27ba,0x68c4e4cda4ce9499e0cd0d3e93493836,0x5d493e949405c642ce949cf4c33642ce,0x742c49505c7b2fa4c28c4cea4c7c4c37,0x42c12f4cf68c5e4cd3f4bf8bf491e949,0xa90d30d405c31d30d705c30d131d30d8,0xdf4c6b49a1d11bf31d30d30d5bf5bfad,0xbbc4c39ea19805c8699842c30d31d30d,0x20d11dd9eaea8aeaea2bfea19905c86e,0x2db0db0dcd4c447ce7fb0dcc4cb0de0d,0x99eab0d02db0d6bef4c6ad00eea4b4c0,0xeaa9b05c4b39fbdc4c39eaa9a05c4b39,0xec4cb0de0d20d11dea00eea0eaea5b4c,0xceaea7b4c02db0db0dfd4c647cf7fb0d,0x36419ca36bd3c333b9b0d02db0d6bff4,0x42cc05c3226a42c3493832938373d8f6,0x4c293290f97a8af95b196b937b5d05ca,0x4bf9d8ff05cb42c29e05c329b9b42c14,0x89cb69244c696909694bf9d8ff9b9d8f,0x15cc42c898c69c05c696c42c52d9aab,0x3964a03ac9a900f3c39399939aaa90aa,0xd0e4c49d42ce9492aa015c998c39d05c,0x9f1f3c26667c27b525222912767c724a,0x2e42c0197a8af9b9b9b98cb68c196267,0x215c69b2d34a19196315ce42c215c622,0xd3cd05c1b39315c3970d98fc05cc0d69,0x290a8cd68c49121272728415c222a1df,0x8c3815ce42c715c1e2e42c13b6a1e929,0x494932932cf42ce92e92415c36d2e93a,0xd29e9932c70de97b229e9b2d515c4ad,0xd70d70dc0dc0d82d82d29c0d715cc0dc,0xf3f052cc0dc0d82d6949052c00dc0dc0,0xca1d1da131d0edafada815cda1491491,0xb32c43d3a4b39c93a1f3f0eda04915e4,0x15c92d93d93dc992dc93a899a899a89,0x8992d92df3f93d04b892b8992d890e3c,0xb59b15c592a41a7a8af95b1965193e0a,0x90a4fb55919a47c7a8cd15c2a2ac15c6,0xa9bf8a8c190e79f00c0a41ad97913d0,0x3cb937a8af95b196f9e97b5f97979abf,0x25cab11e9ba8ce9e15cbb111e91c3cb1,0xb1116a1e9294949b15c70094f1919492,0x4bf994ff9b994f4bbb11325c49499bfa,0x90e899a6971dab899a69d5fc15c0994f,0x72ba525cba9bf79425c89899a0b8abf1,0xf09690913d0ebabbf249450d0eba7b22,0x42d42d69bbfa3d4ca42d42d69697fdab,0x8af95b196bb37b5225c19725ca3d67fd,0x25c11825c493425cab18312c3c33637a,0x23e93e949b25c4b8c2925c21d325c9a8,0x49925c836a3e93493d25c349c25c297b,0xc29e9e929abe911e25c49525c3311833,0x1dbbfa3d4970d0e00dc0d21d2921de25,0xc59ca59f25c80d5959095921d00d00d2,0xbfd235c80d135c0959bfd544c5909035,0x575797de949555644c59035cab8c335c,0xaf6a1e9e9135c294949bb8c2397d435c,0xaa988635c0535c352c7b27f0d5352c11,0x9db8c39993cd88935c0452c844c02af3,0x9535c99e9d53cd994a03a3a335cc9a9a,0xaf95b196944c33050e59cbf59452c4b3,0xd35c59c35ccbf41d60d3351dcbf057a8,0x6adbf1e9294927ba7e35c361f6a31af5,0x7979599599f35cdbf7b2715dbfba776a,0x5994cd4a4a752c03ac9a939c35c2af0,0x9447b56b30e9b7b27359794b39f35c99,0xb27559852c3af59045cd979590909595,0xf9999951c7cd435cd97b5559ebf852c7,0xdba1e7b1e237245c73dedfafa535ceb,0xc773445c852c7b27f0d59852cba345c5,0x5c8fbf7715df7b2ba772b245c350d545,0xada445cfafa2fd81cffafa15bbafa1f3,0xd2bda997e4dfa90dfadafaa1d1fa90df,0xd9797959590959459b45c059099059e4,0x97b5eed559735cbb794b39fbf5079559,0xd079e0d11de0d20de0d835cd91e798a7,0x11d20d0cfd9797911de0d20de0daade0,0x1e79c94b393938dc45c0990bb7999079,0x38d99fed99d45ca35c794b391cf99059,0xde0d11de0d20de0db35c0e7900e79079,0x5911d20d2cf797911de0d20de0d71fe0,0x59bfdf44c0909f45c59ca59e45c80d59,0x980d80d7e09255cbfd155c80d055c09,0xa13d80d80dca0e80d794ce44ccabfd09,0x3d80d80d8355cf909bfdcabfd13d13dc,0x7b55054c59f45c9d8c8555cbfdca13d1,0x29ed8c2ad8c2855c5755c577355cdd8c,0xc7b2775352cbac44c50dba455c29055c,0x254c794af555cfd8c88a55c59955c352,0xc9255cc90e8c39cd8c3988d55c79452c,0x59452c4b39955c99ebf5999b0b79655c,0xd97941d0960d4354c41d60d5597b5cbf,0x365c59265ccbf41d60d8065c3cbf51d5,0xddbfba297b2288465c750d065cc44c59,0x5795993cfdbf7b27fbf5dbf77ba50d50,0x5799b0b79752c79c94b3939265c4af79,0xba7b224d865c2755c77794b393cf9999,0xa54c965c50d]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
def s20_d_8_3 : List (List Nat) := decSt W_tab 365 [0x327361817c1cac,0x1a369de108cff4d4e,0x327355275e0807,0x47ee82059df4cebc,0x10e4c309b26e9e,0x3273618186427d,0x327361f8499cf8,0x32736181864272,0x12629fd3d67d421,0x23626cdc1d62,0x32736181864267,0xbd941feb691,0x236278741e31,0x327355275e0975,0xbcce7d67d9f,0x32736181aee7c2,0x236ab0a76dc6,0x10e4c3521e0f85,0x10e5f4cbea64ee,0x17959f2fed8d,0x3274f67d57af26,0x327361817c2df5,0x1a369de108cff438d,0x18162a14bf1e1734,0x47ee82af00eab8f1,0x47ee82059e0d2dff,0x1a369de108cff5e66,0x47ee821657144fbe,0x3273618d4cf4f4,0x47ee82059e3df7ca,0x47ee706943d1336e,0x18162a14f627774d,0x3273618d36c333,0x47ee82059e0d6b3d,0x327361817c4fef,0x3273552776673f,0x47ee82059e0d2df4,0x10e4c309cacdd6,0x3274c0c46c2f49,0x327361f851b4c5,0x47f00cd5f646ce73,0x1a369de108cff4377,0x47ee70690cc7b3f7,0x18162a14bf1df7d6,0x47f00cd66d14517e,0x47ee82af00ea9deb,0x1a369de1103ccc682,0x327361817c81da,0x3273626c4158e9,0x47ee8347e7d7a753,0x47ef61eb3989c6ea,0x18171b96ebe00ac9,0x47ee82059e8d3fc9,0x126127409e08be6,0x47ee70690cc7932c,0x18162a14bf1dd70b,0x47ee82059e8d3fd6,0x327361817c878a,0x47ee862fc0e32f54,0x47ee82059de6a665,0x327355274fdfb1,0x10e4c309a44648,0x327361817d8111,0x327362da6501c7,0x1a369de0432d2fdd7,0x47ee70690cc78a9e,0x18162a14bf1dc5ef,0x327365a936e9a1,0x47ee70690cc78211,0x10d326788521f3,0x47ee82059e33cdbd,0x32736181aee4e5,0x327f1ddea93baa,0x18162a14bf3e4b12,0x18162a152d394bbc,0x18162a7c14cde2f1,0x10e4c35219fa6c,0x1817de06bd23a9a6,0x21a053e307a759,0x23639186e465,0x327361819ea78b,0x1a369de108cfb386f,0x47ee820598230cc9,0x10e4c303e0acab,0x47ee82af010d2cd7,0x47ee8205cf2c6ced,0x327361819ea1aa,0x1a369de108d21d24c,0x327361be92cdf9,0x236275bcd23b,0x47ee87dd8861bd28,0x47ee8205cf83d0cf,0x32736181cf6b75,0x973accc785659458f,0x47ee8205cf2c9085,0x3273555895a62d,0x47ee8205cf2c6ce2,0x10e4c33aea0cc4,0x23636bd90234,0x327361f84da9a7,0x47f00cd5f642c355,0x1a369de108cfb3859,0x47ee82059822ed6a,0x327355218c26b6,0x47ee82059822ed6b,0x10e4c303e08d4d,0x47f00cd66d144ea8,0x47ee82af00e692cd,0x1a369de1103ccc3ac,0x2362757c3451,0x236276206e54,0x32736263873e26,0x47ee82af00e692c1,0x3273fe8a4fcc0d,0x47ee82af00e692c2,0x10e56c6ca432a4,0x47ee820685c5dc78,0x327361821eb374,0x47ee862fc0df2436,0x126127409dc80c8,0x47ee82059822cc9f,0x327355218c05eb,0x10e4c303e06c82,0x2362757d3388,0x2362766dadea,0x1a369de108cfb3836,0x12629fd34b9e78e,0x47ee82059822c411,0x327355218bfd5d,0x47ee82059822bb84,0x10e4c303e05b66,0x236272a2098c,0x327355218bf4d0,0xbcce20468fa,0x32736181c54168,0x236ab0a358ad,0x10e4c30400e089,0x10e4c371fbe133,0x10e5f4cbe64fd5,0x1795995dd8e8,0x18162a14bf2c00ce,0x47ee70690cd5bcf0,0x10d32678935cd2,0x47ee8205e66065a7,0x327f1ddea93d17,0x18162a7c14cde45e,0x1817de06bd23ab13,0x21a053e309afc2,0x327365a9451bf3,0xbdd69bd901d,0x327355279d070a,0x3273556fc99ef3,0x235e567b1fbb,0x10d326e6a0a92d,0x10d38dce354062,0x128718768b0717,0x5f90e04a7de,0x47ee82059e33cdf6,0x327361817c12dd,0x47ee8205e660664d,0x47ee8205e66182ca,0x18162a152d399d01,0x10e4c309a48504,0x18162b7c4bf46af1,0x181e84d23b6bbf65,0x18162a152d3995e0,0x18162a7c14ced10c,0x18162b7c942102da,0x18162a7c16646f45,0x181c14448e14780c,0x18162a7c14cdf57a,0x10e4c30ad92c63]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_8_3 : LevelNA s20_T 8 s20_d_8_3 := levelStepA_fast (nl := 906) (nx := s20_x_7) (decHints s20_P 2727 [0xba855cd9d9d6d7913d0962d451dba559,0x965c4cfd6da65c4f8cd6d379d6dba5af,0xca42d7fd69090eeb09295df7b22bba1b,0x5dc3f7af25d25d5f3c82d292942da65c,0xf794cf8f65c858d79e65c25dd65ce972,0xfc9c3d399928d8175cba954c795bba8a,0x8c175bba087c90de8fdafa955c0b7900,0x375c77ba465c50dba297b22e4de65c8f,0xc24d1e2475c952c7b2387952c665c7b2,0xa52cba675c50d4b24d292924d24d7575,0xbdcd2924d27465c875ca52c775c22492,0xd6df65cd6dba975cba375c50d50dd6d3,0xd75cbac75cba975cb75cd6da75c409c3,0x809c10b50dba5df0eba29ba29ba2ba27,0x92ba75c25d25d775c82d9e290ebae75c,0xde9eb09297290e25dbbf82d25d82d3e2,0xdcd2924d27ba6afba804f25d25d5cf82,0xeba90dbadafa3cfbab75c50d285cba3b,0xd485cdafaba385cbaba04fa09c1995b1,0x9c90d875cdafa475cba585cbae09c90,0x90de4ddadf4cdafabafa90dfada5bba2,0x695bba14f90db09cda1fa99e4d7bae4d,0xfd54cecdecdbe698b52c8b52c8b52c1e,0xfecdecd5cfd65c696909694690eecdfa,0x985c42d42d7fd698cf42d09ab09c986c,0xd4b04f3a996b1e42d93d42d9af1ec9ca,0xbec942dc85c42dacf93d9cf42d1ec942,0x65c3ac999ab09c92df93d6b42df8f93d,0x2d47973f79559b55c6b42d7cf93d14fe,0xf219cd6df65c0791a73fd90e7913d096,0xd7979e0d11de0d20de0dc55cd99e798c,0x79f3d2e79ef4c20d7979287c11d09f20,0xe55c2e79985c11d319c20d285c075c8a,0x9c4cf175c02e7900fc9c3d397999d85c,0xc3dc3de85cc3d993939793939799cf41,0x55cee79acf3939485c0391e79c3d4b39,0xd387c11d9f3c20de0d11de0d20de0df,0xc85c11d619c20d585c275c02e79ff4c2,0xe74c3b8d3e932737f85c3d93f9092475,0xc09092944257336b3095cb8de927b8d3,0xb45f85c919c295ce52c7b2853e52c195,0x29d19c4b727fa0b095ca19c451cf52c0,0xd07695cf19c595c7f74ce19c495c3f0d,0x395cd0d2659442795c210f2062c7b2a5,0x3d03daf3cd0d22f5f18d228495cd903d,0xc73195c995c03d895c2203db94c084c0,0xd295c895c2981f29e9184c6a370dd695,0x903d59a95cd0d5940e59329c995cfafa,0xd7d95c03dc95c2425903d284c59b95cd,0x95b1960559e5f7b5384c59529cb95cf0,0xc64d635c045c64d64d064c7a7a64d8af,0x9290fd294bf90a5cf9f95c64de95c829,0x959162c484c89e95cab899a6969c95c0,0x95c4b3983a5c5902a5c162c1a5ceb092,0xd95c10dfacadfa85a5caaf0e9d584c0f,0x29ce9d99ebf594a03ac9c9729ca93939,0x92328a5c3d93cb3139c23624e9d2a5cc,0x5cc8de922c8d2e93684c3c8d3e93223e,0xc8aa5cd0d494964494139cb5d3bb329a,0x5c648a5c64f9da5c262cca5c63219262,0x25bda2b9a5c30dc0dca5c21d29362cea,0x5cc39c221b5ca39cfa5cb3d1927b2b5d,0xa5cd935deb091944275462ce39c1923b,0x5d49c94c784c35d35d29291e497770bf,0x945df9439ce9f2d26245b5c35d294973,0x9d94c884c45d45d1ee922e9220b0b5cd,0x84c32493b5c23ba5c6b5c45de92245de,0x49cda30d6bda5cc0d21d29ca5ce96a9,0xb5c149c3965c0118314a4a3033736b33,0x6b33cfd3a1d11b7dcaf7b5c70d00d117,0xccfd5959cfd564d7a8af95b19605293c,0xbf9caf9b94bf9662c39b5ccfd8b5c249,0xd1fdcacae6d899a6952d00d8b5c094,0x1bb5ce6dab5ce6da65c893e6d00d264c,0xd4a4a762c03ac9a939019b5c99111b7d,0x7014a0eb0924751bb5c549c14cf03188,0x14a04b5c839c2624117b272e1297b227,0xd297b5ce911cb5c222e1cf3cf47c1e20,0xa21dc0d9a69c0d21d699a7dfcb5ceb00,0x862cc0fe3d83d31d90d3ac990d31dc93,0x82d01dab5cc2d01d1a5c69c0d21d699a,0xc44dd65ce94944de94cb84c44d44dddf,0xf8955d00ddaf89bb5c8bcf1ba8d89db5,0x12d92d2a5cc990d31dc93a80c5c00dba,0xb5ce65c1e955d00d19f08f16f90d2b89,0x93237030033a5c832c5c26f6b39955dd,0xd6a1e18a11bcf849c3f65c0183318332,0xf3c18f36f27d0102d11db0d20d4a5ce0,0x113c5c11ccf949c075c6a11887c257ce,0x13c5c0101afd13fd5c5c91faaf4c5c99,0x175c031e131d90d30dda3fdfa0015a5c,0x1110130d7c5c0ba96c5c3910c5ca49c1,0xc3c46f37d02d11db0d20d6a5ce0d1110,0xe932373dcfb49c275c11987c457c29fa,0x77530eb8d1ee91e2e9e96e78c5c3b8d3,0x2cbc5c0e7b2223389c5cb8db8de9e922,0xf52c7b278c5c259ccc5ce52c7b2733e5,0xa880d5c1962cfa1fa9c5c359c88dc5c3,0xefacc5ca1d1ac5c31dfafa459c5bfaf,0xd5cf0d29d59c49727962c2bdafa99fa3,0x245c3a5ca62c11f59c5d5ca62c7e59c4,0xd5c269c8d5c77d5ca62c6d5c069c435c,0x3d03d8bd5cd0d3b5d5c22062c7b2179,0x5cd0d2e20e5c03dfd5c2225903d8dd5c,0x3da25cd0d03dd0dbe22b4d5c03d03d3d,0x9669c282e5c03d03d1e5cd0d1e2620e0,0xd79d5c73bc5c4e5c769cdd5cf0da62c2,0x5c345c0e64d6a6a64d1e9294926a3ccf,0x7b24e5c869ced5c7e5c64d6e5c079c5e,0xd7b6d5c0e29e99e5ce97b28e5c279c37,0xe29f0d162c00d6e5c70d00d21d1e5cc0,0xc9b7d5cce5c83f1a74cbe5c162cae5c0,0xa0e5cfacc5c8ee5c1de5ce9d17e5cc69,0xe9df0da1d131dd69c90da69c30d3e5cd,0xd3e93a79c2323e9dbe5c579c535c445c,0xec8d1ee92e20ee91e20ee92221f5c3c8,0x92a79cb5d3282f5cc8dc8de9e91e2630,0xf5c262c6f5c49233262c84f5cd0d4924,0x9c0de92949293362c8f5c221f5c22e97,0x6f5c00dc0d70dc0d82dcbd0d29c0d29e,0x5c39f5cb62cc0d82d69c0d3b62c0ec0d,0xdafa88cf5c1c62cda1da2f5cbf5c49af,0xa1b39da3dada30d7f5ca1d13f5c31d0e,0xa89cff5cb3d4927b2b5d229c62c9f5cd,0x4924977462ce89c492306cc89c22106c,0xe35d1e294e496e70bff5c35d35d2929,0xe79ce91e28506c35d35d292949497757,0xe91e20ee91e20ee9220b006c45d45de9,0x5f5c8706c45d45de9e91e26e90e45d1e,0x2c6a6ad62c1e9291e49906c749306c23,0x92c06cd62cb06c499c49675c19d62cd6,0xdc0d6f5c29e921de9b5de92921d29abe,0xa49e62c21db06c70d00d21d2921d2921,0x9c506ce06c491d06ce62c21d21d775c9,0xbfa30d30d7f5cf06c30d1f62c1c06c19,0x875c6b49a1d130d299c90d0e30d606c5,0x492593cf0d333bcfd3f62cd06c30d30d,0x116cb99c016c545c59cfd764d6a1e929,0x6cd99c975c331118df83662c3216ccfd,0xd21dc0d116c2929bb70de9292931131,0xdbcf3e6d00d316c00d6d5c70d70de6d0,0x216cfa16cd16cd1516ce6d416ca75ce6,0xb75c18317d5ca1d1762c131d90d30dda,0x77578e1225e71e1297b22771516cf99c,0x1221e11e21e1406c289c1e21e1297b22,0xe97dfe929616c291e91e18616c1e269e,0x6c00dc0d00d2900d2900d316c29e900d,0xd816ce75c89170d00d7df00d00d21d71,0x1d21dc0d29e921dc0de9294922490e00,0x1dc0d21dc0dc0d21d70d21dc0d29c0d2,0xe9916c44d82d694944d21dc0d21dc0d2,0x1d90d90d155d31d90d131da16ce92929,0x31d90da1d130d31d90dfa90d31db16c3,0x55d3a9c90d3ae931d90d31d90d31d90d,0x2cc0f862cc0f862c82d862cc0fc0d21d,0xae5c7bc0d21dc0d21dc0d21dc0d21d86,0xf0e44daa3c82d44d82d2b416c44d44d,0xe98c16c44d44d5cf82d6944de9c0d49c,0xdf16c00d00d21dc0de16c2993f00d29,0x155d1e00df3f00d90d00d516c90d31d7,0x126c90d026c00d90d31d00dc16c04f3a,0x31d90d31d90d31d00d326c00d226c00d,0xc90d55d00dd06ccbbe5c90d90d31d90d,0x90d3a55d131de900d55d00d55d90d583,0x294921fa183f3ec5c55d00d2b916c14f,0xc5c6a9e1e16c8a9c7fbf0176b6a111e9,0x4ba07c4badf11899c589ce06cdbce5cf,0x6c3b4a9c285c0cf8a16a2e18bf0c4c11,0x4e131d90d30ddaee5cfa1de5c3e13ba1,0xdda1ee5c426c1d5c1e1026caa9c385c,0xf5c1e1126cba9cf35c1cf02e131d90d3,0xc0491e130d90d130d5bfa30d30d526cd,0x889cfbdbfe5c2d5cee1226c30d30d485,0x585c2cf02e1705ce3f3bc07c3b283cfb,0x9a12d92d3ac9a93939a96bb16c6b5a9c,0x1d92d891bd01d92d8912d626c9a6969,0x2b8992d12d92dc912d92dc93a726c12d,0x1bd916c93da96912d01d12d92d12d92d,0x2d11d02d11de0dab1e898a89f9b94bf9,0xdab898902d11d02d11d02d11d089b0d0,0x912da93a39893ac9c93a890b9ca16c11,0xd02d11d02d11de0d0e8900e890893ac,0x9cb16c11d898902d11d02d11d02d11db,0xc01d01d926c01d826c69699ae3d83d1b,0x1dd84c01d93d01d12d01d072cc2da26,0x92d01d172c01d01dc16c6cf3aa91bd1e,0x3d92d12d01dd26c01dc26c01db26c01d,0xd01d92d12d92d12d1bd01d8072c172c9,0x2da91bd6901d1bd01d1bd01db1f93d92,0xc996f4bf91bd01dd16cdb5c7cf93d3a9,0x9c908909c9ab0e899a695fde26c89c9,0xa4b89a3f895fd09c1f4bf9c9898be16c,0xe89926ce6dbcf8cf08971da3fab0e899,0xd6dd11d898911d02d11d02d11d02dab9,0x5c11d8a8904d2e895cdcc3c898932f11,0xc930fc93a89c9c989892b5bf16cccf98,0x898b126cc9c90c91e8912d92dd1ff26c,0xc9cf02e8912d92d89d1fc9253cc93a1e,0x2d12dc912dc93a8cd1e89c26cbb5c0c5,0xee8912d12d226cacf09a2e8912d036c1,0xf42f11d453c11d11d02d11d02d11d02d,0x95904b2b326cdcfc85c11d02e8939f28,0x4c553c59057a8af95b1960010d510d5,0x10de26c8b9c2c5ccbd35c10d10dc87c2,0x2e10d010d136ca6f040d310d33010d,0xc236c10de87c404c0ba4f4a03ac9a939,0x9091d3902a136c10df26c9b9c5c5cc45,0xc40d436c02a336c10d336ce1f0794a09,0xea9536c9940d40d39014a0afd0aa436,0x36ca97c5c0c9ce85c190eeb4a03ac900,0x40d0]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
def s20_d_8 : List (List Nat) := ((s20_d_8_0 ++ s20_d_8_1) ++ (s20_d_8_2 ++ s20_d_8_3))
theorem s20_l_8 : LevelNA s20_T 8 s20_d_8 := (LevelNA_append (LevelNA_append s20_l_8_0 s20_l_8_1) (LevelNA_append s20_l_8_2 s20_l_8_3))
def s20_x_8 := toC16 s20_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_8 : 892 = s20_d_8.length := by decide +kernel
def s20_d_9_0 : List (List Nat) := decSt W_tab 365 [0x327361818a506f,0x47ee82059df6d181,0xfbba19ca8864631f,0x47ee82059de6ad85,0x32736181782130,0x47ee82059de6ad87,0x10e4c309a44d69,0x327361818a5072,0x327361818a5085,0x2630e2c176dbe8158,0x47ee823f6d3720c8,0x47ee8205b2349a50,0x327361818a58e7,0xfbba19ca8872a0c2,0x47ee83e4f0bda98e,0x47ee8205b277a74b,0x32736181bf2b03,0x639383bfaad49a2f2,0x47eeceaa9fe66526,0x27b02b5d849d4a162,0x327361818a5060,0x47ee8205b2348eec,0x327361818a4d83,0x47ee8205b2348f04,0x327361817c12bc,0x3273553b9dc839,0x47ee8205b2348eee,0x10e4c31df22ed0,0x327361821cade1,0x327361aa0ff29f,0x47ee82059df6d184,0xfbba19ca88646322,0x47ee82059de6b1cc,0x32736181782577,0x47ee82059de6b1ce,0x10e4c309a451b0,0x47eef7e98facb42c,0x47ee82a29b2a780f,0xfbba19caf67fed1d,0x4721202aac5b28e8f,0x47ee82a29b2a6cab,0x327361ef9799de,0x3273f22493a5f8,0x47ee82a29b2a6cad,0x10e56006e80c8f,0x3273618263d43c,0x47ee82059df6d197,0x47ee82059de6cce3,0x3273618178408e,0x10e4c309a46cc7,0x2630e2c17963c04bb,0x327361817c6f4d,0x2630e2c4d2f459dd1,0x1ac9368917bec93,0x2630e2c176db043a3,0x1ac9368917be9b6,0x1ac936888d2123c,0x327361aa1007e9,0x47ee82059e2bc178,0x47eef7e921913f7b,0x47ee82059df6e6ce,0xfbba19ca8864786c,0x3273974319a0ff,0x47ee833b82178b7f,0x4721202aa579719de,0x47ee82059e050c4e,0x32736181967ff9,0x47ee82059e050c4f,0x327355276e459b,0x47ee82059e050c50,0x10e4c309c2ac32,0x47eef7e94a1ceb34,0x47ee823f6d28ee77,0xfbba19cab0f02425,0x3273b427ff6bd4,0x327361aa4ae945,0x3273621df77804,0x47eef7e921cc20d7,0x4721202aa8022c597,0x327361aa07d3c3,0x47ee823f6d28e313,0x327361aa07d0e6,0x47ee823f6d28e314,0x32738ef6921c60,0x47ee823f6d28e315,0x10e4fcd8e682f7,0x47ee82059df6d1b0,0x47ee8205f7c46348]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_9_0 : LevelNA s20_T 9 s20_d_9_0 := levelStepA_fast (nl := 892) (nx := s20_x_8) (decHints s20_P 4157 [0xd9372c090b443814dd9372c090b448e5,0x456d3d4d855372cd9372c1e0b3e4346d,0x1d1aa0d1a001a51a58f6d372cd9090b4,0x2c09472c4814d1a8d7d1a5001a1a4a07,0x808d1a1a0e24f10de7d24fd9d924f857,0xd5351d010d4a0851da2d51d07d24f80a,0x910d10d572c09472c410de7d41d60d10,0x7553f0d7f0d0e10d41d60d17d51d51dd,0x76a7e9749710d9add910d572c09472c4,0xd7b277e5d0b76de5de5d297b22d4d371,0x97778acde5de5d297b222e7f0d79cde5,0x570ee5d1e7b3e25e717776a777e97774,0x95ccd9910d550848de5de5d297b221e7,0x999d968d10d10d572c09472c437d10d9,0x7d10d99f6d990010d9910d994a03a99a,0x10d4b3948d99992b1e10dc910d3910d0,0xdc910d3910ddad10d9910dfcd99010d,0xd99996b99010d3a0e99a90e9910dced1,0x910d39392b10dc94b39399910d1e99c7,0x2b10dc94b39392b9cd1e99510dc910d3,0x9191dd4488eadd9772c090978d448e5,0x72cd9772c1e0b1e40b4482ddd9772c0e,0xb44ae58f8d772cd9090b44888e8d557,0x2ac5dd90872c090b442a819dd9872c09,0x90b4488829d55872cd9872c1e0b3e40,0x90b445986d5949d2a3e54bd2a872cd9,0x2a2a090b44005954d595904dd2a594a0,0xbd32e454578d1e4592a2a0b45959d5d9,0xb4435ddd9972c381d19194565196645,0x7dd5d5d972c79d34334972c369dd92a3,0x3d2a2cd09a4d419d446cead814d1a7b5,0x5aa0d0a2a363d2ac56c5a5bd0a05dd96,0xd63d7bd766c8888dd0e63d096d4a071d,0xd1a63d1a5a546c1a0a47d1a8ddd51acd,0x6c5aa9d0a63d63d2ab66c5a99d0a2a3b,0x3d5a2a0a63d0a9bd2b02a8bd63d02ac6,0xbbd5a476c0a8888abd1a0e63d0e2a5a6,0xd2a37b5852a646c98d351d77d2a63d2a,0xa2a30934007b585087d2a34a0341d360,0xa9d4441dd1e432a2ab9d876c33cbdd92,0x5fd92a590b4459fddd9a72c5961d444,0xc5d546d1a0eda72cdbd5946b34a72c59,0x4d438bd563d8bd63d59c5d846c2dd7b5,0x599b2a976c5afdd0a05dd99b2a2cd09a,0xd53d3ed386c8882ed0e53de76c81ed2a,0xa1a53d1a5a1a0a1a54debd51a53d1ad9,0xd2a96d9b2ad56c5a5ddfb54ed06b4dd2,0x7a53d53d8a2af9786c1b2b195ed60a87,0x986c2a5a53d5ad0f2a0a53d0a6ed0a7a,0x9b2a01f5af86c0a88887ed1a0e9b2a2a,0x4a05941d5960d2a2a946cd8d35911f2a,0x9ed196c6b359d92a2a59095941ed2a59,0x6649bd3aed0b4445454440b1e4592a2a,0xdd9b72c193b59beda4d0cdf9b9b90919,0x4d0b4841f4b72c2acdfd92a0b1e4ea6e,0xa3d1963efd2ad5f2a45452e451fb72ca,0x44193b5974f2af13c0d0f2ac9d4a074d,0x54cd1e54cd50e2a61f4897d4d90e2a0b,0xe46bab8ddd9ecf090b4457cd1e509554,0xf1e0b3e479599b2edd9d9ecfecf1e0b1,0xaadecfd9090b44eed598ded55ecfd9ec,0xdd4d372a3d932cd09a4d455338d6b858,0xe0f383293236bd3b4d3293229da46ce8,0xf857380fd53e5fb4d71f8a6c3dedb4d3,0xb4d729b46c7257d78f5f3b4d3ca6c310,0x83ab90f6a31b4de932929493225b67d7,0xd7530eb4dd96c29b4d2997d2b4d241f2,0x8d595981fdb4db4dfad290b6c281f328,0xc46c3dd3592a59d9592cd09a4d455593,0xb6c359f4d59b0f59f4d9b29592edd39d,0xb591916f67b573f0dddf592fdf4d06f3,0xd75956d770826f597af4d8a59f96b6ca,0xbadd3f4d329325920f78759d46c7592b,0x90ef4de96c29f4d293cd2f4d2b13c23b,0x983fdf4df4d91f299b6c281f3eed7b55,0x692bbb7bdcafcf79d69ee09b909f93e0,0x694b4b890bab3edcacafcffcf9adbd69,0x43c694b1b6b71f0909509fcfcafcf61f,0x2a02a076f32a2a66f592a5856ffcfca0,0xcf8df6d99d9edf2a2a2cd09a4d44fd59,0xa03ac9a9392a77d2acdd2a4bd2a99e46,0xbabaad1cd1e2ac92a39002a11f2ad9d4,0x98b43c02a8943c2a886f992a56fdb6c7,0x93909d99c7d99992ac1f2a9c6cc996f3,0x39391cd2a066cc9d5d391cd99c9f46c9,0xcd3951f394a1cd02a3ac76cc9c9a90ed,0x1fc9eb6c395b0b7b1bfed9952a1cdc91,0x91e6385fdd9f72c0e09666de51cd2aa,0x72c1e093e603830f7ad98af72cf909b9,0x3cf72cd90909660d6c3d1f855f72cd9f,0x6fd9082c61d61d4e41e1978d448e6855,0xf4466082cd9082c61d61dd961d4e198a,0x53c1a51a58f1f082cd961d61d19198e1,0xad1a84df1a501a4a071d1a85fd1a1a8d,0xfd9d934f34f5a09191902f61aa0d1a8e,0x4f80a8363c1a1a0e34f5ad1de6f34fa6,0x98d0051d551d5051d4a0851d351d12f3,0x41d0919641dd1d8bbdd51d551da2d51d,0xf5530ed1d41d60d70f51d51dd9d1dd1d,0xd1d963cd9d1deb09196627557863c7f4,0xf49e1f274978e8d77176a7e97d1f31e7,0x2ff5d7b277f5d290b60ff5df5d2929b6,0x777825ff5df5d29294922777b63c7772,0xe29492492294924e7497717776a777e9,0xd550880ff5df5d297b2491e7570ef5d1,0xcd1dd1dab09196173cd1d995073c99d1,0x9a999f8d001e994a03a99553c99d9273,0x99992b0ed1dc9c9a939c9d1d8bf1f0e9,0x39473cd1d9999373c99099d1d4b3980f,0x90993a0e99a4f0e99d1d45fd1dc9c9a9,0xdc9c9b4fa9392e99a9999909d99996b9,0xa93b22f1e99599c9c9a939c9a9392bd1,0xd62e09380d80d0950e092bd1dc94b39,0xdca80d19819480d4f9b9b90980d1968,0xd773c09282c7ad673cd9282c093b1c8,0x19660aa0d1a6b7b59df282c7ad0980d8,0xfa0d0a0ad9d944f87ad091919a0d441b,0xa73c0a0e44f00a4a0a0d0e0a91df0f44,0x60d60d7b5a2d51d21f44fc73ca0da0d8,0x60d4a0a2d60d19660d660d60d91df0f3,0x2de73c60dd991d91d7ad098019460d40,0xf6cd2f94d94d09509090e91df73ca2da,0x47ad4091d4a0f95b1967ad691d097adc,0x1d0994d94dbdf09d991d91d090919819,0xd7ad0919194944319194967b57ad91d9,0x94949324924924924972791d283cd991,0x265d4926a1492221bb73c65d65d773c2,0x107c29494921e4927483c65d383c4949,0x94921e4924927272749778683c65d65d,0xe65dbdf2965d29494923b6a4910e4924,0x9f95e09842f65d65d32f291e49275490,0xe694b691bc73cca582c9a3e69ae09b90,0x383c0909509582cca582c9a0e69ca4b2,0x919a96d83c91d7b5807f582c4b1e693b,0x99a999d917f91d91d7ad091919a94401,0x9eb4a0a939a93939a93991d21fa90e39,0x991d07fa9a942f393b1e91dc900a9393,0x193c91dc07cc9a9a901ea9f83c91d399,0x939a9a939a939993999a99999399991d,0x4aa900ea9391ea939a93b91d9dfc9a9a,0xb91d52fc91ea94b483c39995a9a71cc9,0x909b9091946438293cd92a090b44ce53,0x682cd92a1e0b3e40353d4ed7ad98a2af,0xa5693c2a682cd9090b44593c3493c855,0x4a071d1aa0d1a8293c1a1a53d96d1a51,0xa04a05a090a4000819d1a8793c1a54a0,0x3c7b93c5530080a8993c1a1a782c4e04,0x7497493c31e70d93c4a0eb09247557c9,0x1a93c6fd1297b22177829d776a6a77e9,0xd1297b22777f93c77727f6fd7b2776fd,0x212216e76a6a1e7e97774977710a3c6f,0xa3c16fd1297b221e7576fd1112929112,0xa0e99a90e99693c0e996e09900099001,0xc94b39390001e994bd99994a04a0003,0xe45400c94b39391b27f1e9952e039390,0xa3caa1ad0aa4a01ad09196464432a3c2,0x1a0eaa37f1ad44a3c4d90eaa81d80193,0x7a3c62b1e05a1a0a1a849d1a54d6a3c5,0x7c5a2a3cfb50007a08a0f9327c1b2b19,0x5aa27c0a88889a3c1a8e08a3c2b3e0e1,0x1e4ea8a3c1ad67f0b1e4545441e0ea3c,0x190b3c81ad0ea4a0f9b909b90919646,0x44791e5796e50e81ad0b477f4d9eaea8,0x9d9795e0b7e479599a3c0e79d979090b,0x7b579590e79d9090b44872f55d9d90e7,0x3c21759d700187f83014a0f81c091ad4,0x6a11e92949218357f162f1e1027c294a,0xf2e1337c29b7f26b3c711197f137c72f,0x91292e149122e177f2177172972711c7,0x9f98e093e1d7f29537c282f7516a3e1e,0x4b4b8989ea3c0e89ab8937f696e09b90,0xf0909509caab0e89ab899a89694b8969,0x7c5e63e40e19446662e89cae7f692b97,0x882c8db3cd9882c4ebb3f7fd9882c373,0x3c882cd980c3c1919fb3c36644882cd9,0xdf9f972d5b198196860e72d472d0982c,0x7c40db1dd9b1d1919b1d6691c72dca72,0x2d982c5c3cb1d72d4c3cb1dbb3c72d73,0x40e80d097c3c982cb1d72d08fb1d72d7,0xdbb3c80d392f80dca80df9b9b980d80d,0x82c40d9c3cd940d18fbb319632d80db1,0xa1abc3ca82c32d32d80dac3c80d80da,0xcc3c6000a0a4a071d1b801960a60e0a4,0xd4c3ca0df7fd9d9b82c4b32db1d1919,0x2c58f0a838f0a0a0eb82c28f40ddc3c4,0x60d4a052d60d60d460d60d51d2d3cb8,0xd60dd90e40db1d19668f40ddc3ca2d3,0xe61e41e192e46660e40d5d3c60d4d3c6,0xdd9b1d3b28fd9c82c0e1932d5c3cb1d7,0x87d3c6644c82cd9c82c1e1932d6d3cb1,0xe1d4e1de1d09888fc82cd9191932db1d,0xc0e1d4a0f9f9e1db9757c9be1d686e1d,0x6d3c9be1d19b1d19618fcd3c9be1ddb3,0xd3ce1de1dd82c40db1db1dd9d9b1db1d,0xf9b994d494d94d0998fd82cb1d9be1dd,0xdfd3c94deb3cf9f994d694d6094d4a0,0x3c94d94dd90e40db1d19632d40d0e3c4,0xb32db1d19663191949240e4b32d94d1e,0x2b5bfb3c493126a1e92e2740d2e3cd94,0x24e3cc4d3e3c222c4d1b2b0d3cc4dc4d,0x87e3cc4dc4d6e3c167c1949221949492,0x9249278f49212226a212e97e24922272,0x4d8a8f2491e2620ec4d2bdd3cc4dc4d4,0xd1966696b32db969866f96948a2fc4dc,0x9694b69f9f969b9b92e69096b32dd940,0x2d6b32d6b32db1d696932db1d690c3c8,0x32db969f90e69de3c2ad69a8f6969fb3,0x890e694bbe6909696b32d6b32d0e696b,0x96690e2ad1e692b58f2ad2ad691c3c4b,0xd6606b48ee3c2ad2ad69695b3e3c1e6,0x2f3c40d4b32db1d1961f3c40d0f3c394,0x40d2d3ca92c3c001e394a03a2e3999d9,0xdee3c39a2f3939bb1e40d98fa93988f,0xd5f3c40da9394f3c40d3f3c3900e394,0xeb4a390393a5e39a92e39993940de8f4,0x40da939ad3ca939bb40d2b7c3ca93c3c,0xd3bb40d0bde3c39a96b4e3c1e39639bb,0xf8f81d80d3e82c81d380d33480d30961,0x9f3cca92f19819686f9b9b9309f19636,0x315d33b1c3af3ce82c3577cd9aa477c3,0xd196619fa0d1aa6f5bdcf3c4bf3ce82c,0xfa77caa3aaa0df7fa6dd9f82caa15d81,0xca0da0d8839f0ef82c05cd4a0a0d5a29,0xcaa33a2d334351dbdd60d504cf82c404,0xd8019636049faa34a0341d19636aa287,0xb909093aaaa59f3a2d3804cd9aaaa381,0xa092cf8f80d80d0eb91e090ef90e090e,0x980d80dca80d19819f9f92eb96bef3cc,0x80d80db9b98a04c0909092cca092c1ef,0x7c6663e40e19666448c04c092ccaf9f9,0x87cd9aa1e801e193e6aa29fd9aa09f44,0x2cd98e2f1919668f04c44192cd9aaaaa,0xa2f6c0a8414c51b191969d0a314caa19,0xadaa9f3c547c669f05cd1919aa0a3ad0,0x8aaaf9814cb9397c6e1961949faa5cd3,0x4c0a0e3ad0eaa597c3adaa7a7a3ad3ad,0x80d09a9faa3adaa889f8997c191988a1,0xb980d23d937c09f224c80d380d80d40e,0xd80d282cca80d80df9f980d680d6f9b9,0xc0914c4a0e04c92f80d80d1973d19673,0x1d424c292c73d73d80d80d324c80d292,0x196aa6aa81d31a7c94deb3caa4d2f096,0x90eaa81d19819624caad2f0aa4a0f95b,0xf3c61d6e455e40eaa15dd2fd2f8724cd,0x79392c62d62d0961d5e45b39fd9392ca,0x392c724c61dd961d7962da14c62dd9d9,0x92cd9b9f61d62d62d448924c64392cd9,0xf32aa3d9315d366319bb36e24c4813f3,0x4c687c3304c306d3647cfb3c49337e1,0xc3c9f06df24c349924c06d379f38329f,0x9b6f49334c306d3ea7c3623494963134,0xc1e49787c494a3c206d23f6c24937494,0x6d06d493c14c3b6a3149493294949014,0x843f4934949a24c2630e06d824cf97c0,0xf99a8191981d6315d81d48634c06d06d,0x3c61d81d61d0961d81d15dd9aa5b194b,0xf9f99ab9b981de2f9a0e81d15dcb690c,0xa9a43f61d9b15d81d15d81d9a89fab89,0x1df99a81dcb6981d15d81d61df9fa7d9,0x61d6961d61d79d61d81d15d81d15db98,0xa7da7d691c3c6937f61da7d61d9a9a09,0x9a99f9aca9a899a9af2f699a693b404c,0x7da7d0e9a694b2bb9f61d681d0ea7d9a,0xd1919a90a901919a963aab34c48934ca,0xa92c3caa39a999f1fd9c34caaaa15d81,0xfaaeb4a0a9c9a9314caaa9887caa504c,0xaa934ca9a98b13f48f1eaa0a7c00a9a9,0x44caabb7caaa9a901ea9e34caad34c39,0xf394f6c39a9a999a9a9b4fa9d5d39aa0,0xea9987ca948faabf3c747ca93c3ca948,0xea95b1b23f396a948faa4aa900ea9c91,0x4c1a4a4a1a071d1aa0d1a48faa0bf9f1,0xf10dd9d9492c10d5a090a46b7dd1a814,0x1a644c492c80a82af1a1a0e492c10d1a,0x7c5a744c0a793cbd6c4df89dd7d8144c,0xa0d0a2a844c2a63d89d63d00e54d2a3c,0xd4af9c7c888944c0e54d096d4a071d5a,0xe44c54]) s20_cfg s20_l_8 s20_n_8 rfl (by decide +kernel)
def s20_d_9_1 : List (List Nat) := decSt W_tab 365 [0x32736181bb1a31,0x47ee82059df72f85,0x47ee82f11f965a52,0xb07636204efb9f,0x47ee8205ddae77eb,0x47eeceaa9fd832d5,0x47ee8205f1f867de,0x47ee82059df6d172,0x327361817c1e0f,0x47ee82059df6d17f,0x327361817c12b4,0x47ee82059df6d16f,0x3273618188451a,0x47ee82059df6d170,0x32735527600abc,0x10e4c309b47153,0xfbba19ca88911ee9,0xfbba1a0049f9bd3b,0xfbba19ca88646310,0xb08dbf53d63165,0xfbba19ca8864630d,0xb08dbf53d62e88,0xfbba19ca8864630e,0xb08dbf4b2c570e,0x327362a91709f4,0x23629b5e84cc,0x47ee8205ddae6c87,0x32736181a8cbaa,0x47ee8205ddae6c89,0x10e4c3496c0c6b,0x2362757bc822,0x327361817c5436,0x3273974354825b,0x32748f361544ce,0x32739743116cd9,0x47eeceaa9fd82771,0x327397431169fc,0x47eeceaa9fd82773,0x1131680b95c755,0x32736252234ebe,0x47ee833b82526cdb,0x47ee8205f1f85c7a,0x32736181b70689,0x47ee8205f1f85c7b,0x3273557b6195c7,0x10e4c35db5fc5e,0x327361817c682c,0x1bd6095fbfe7085,0x27b02b5d849c663ad,0x1bd6095fbfe6da8,0x27b02b5d849c663ae,0x1bd6095f354962e,0x327361817c12bd,0x327361817c12d8,0x47ee82059de69822,0x32736181780bcd,0x47ee82059de69824,0x10e4c309a43806,0x327361817c1cb8,0x327361817c1cd3,0x327361817c1c9f,0x2362757bcf16,0x23626cd1f79c,0x327361817c1ca1,0xbd941f490cb,0x47ee82059de69415,0x47ee82059e0d2df2,0x327361817c2db7,0x47ee82059de693ff,0x47ee82af00ea9dde,0x47ee82059de693e8,0x327361817c12b1,0x1a369de108cff4353,0x47ee82059de693dc,0x327355274fcd28,0x47ee82059de693dd,0x10e4c309a433bf,0x327361817807c0,0x327361819ea19d,0x327361817807aa]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_9_1 : LevelNA s20_T 9 s20_d_9_1 := levelStepA_fast (nl := 892) (nx := s20_x_8) (decHints s20_P 4242 [0x893c1a591a59cd6c1a59e4f1a598ad1a,0x2a54d54d2a877c5acf3cfb55906a3c59,0x55953debd7a598a2a4b591b2b3b5960a,0xc5954d0e2a5a54d5a2a0a54d0af44cfb,0x54c2a54d2a5af5a0d7c0a354c5988054,0x886afa0d654c4a4a2b071d1e0a40a1a5,0xe592c7af40da54c40d19fd9d9592c40d,0x2f99d744c0a73f592c9af0a88af0a0a0,0xc0e54faa064c5d7c6afa0d654ca0d1a0,0xcd4a0a0d5aafded7caa164caaa0d0cc3,0xaf864c54f764ca0da0d88464c0e54f05,0x7c5ba54c1e05f6ced6cf0fe6f3e7d3b1,0x883f8e08964c003947c3dc3c4a005b6d,0x61e0a1a0a0a41e08074c8ce7cf64c388,0x4ff9f9264c5b1919ed7c6374c0a274c6,0xf1d964c64fef3ca77c474c0ad9d964f6,0xa0a8674c0a0e64f574c71da0d00a4a0,0xfa0d974ca0d1a0a5a9bdf44c46cd64f8,0x919a0d93fa0da74cf9b9b97d7c19667a,0xa0dbafa0dc74ca47c28f6add9892cea1,0xc0f74c4a0af7c7b574c71d6beaa64cea,0xa0a4384c892ca0d71da0d88084c0e892,0xa073d23d1919afd619195cd660e0a1a0,0xa04a071d2b00029f584c0a484c0a4a04,0xc5900884c0a0a8684c0a992c2e0e74c4,0xd84c4a01a5a1a0a1a8b84c1a51a58984,0x1a5a1a0a1aab8dd1a1a5b944c7b51a50,0x3d7983f79d9d9d3d795a090a4791ad3d,0xa0a1a8394c51a88094cd3d80a8a3f0ed,0xe7c095a62d464c40a1a594c1a791a5a1,0x79d77c5a39f0af3dd9d3dd3d797913d0,0x3d5a790ad3d0a084c0a79c64c79d3d79,0xaf5a618c0a888694c01a0ed3d0e795ad,0xc71d5aa0d2b001c94c1ab94c79d3d79f,0x7b8d7c7b8afc4f4b2af88e94c4a00d94,0x2d2a4ce18c9b694c0e22d1aaf10e22d1,0xb9328c198a4c67a4c01185a4c583a4c2,0xd08db2d8aa4c7a22d8a8a9a4c1f9428c,0x38f1993c22d16f6cfd6ca73c363cbb9d,0x9b674c1e64c122d22d11e77cb47c204c,0xc7ba3f01e22d111208c22d11684c22d1,0x2b0011bf1ad3f122d18ea4c8a28c8ca4,0x4926bd76d154c708f94c34a071d5aa0d,0xd2d1f77cc47c304c0d3c6a6ad2d1e929,0xb4cd2d2bfe28cca4c894c0ed2df64c83,0x44c0189b4cd2d018338c87b4c0118883,0x1a93cd2d17f6c0e6cb73c60f5bb44c75,0xad2dd2d11e92e7c299d7c49664c2d54c,0xd2d111308cd2d11784cd2d19b774c6a6,0xadb4c1d2d18bb4c8738cab6b8bb3f01e,0x1d4a0a0d71d5a71d1b5a4bf971df95a1,0x4d89f9f971db91b5a9a6971d0e5a0907,0x1d5a71d5a71d5a89074c8971d5acaca3,0x1d5a71dfb4c34da38cbbea4c5a0e34d7,0xf095a5a71d5a71d5a71d5a71d1b1bf97,0xc699af895a34d5ac73c5abb7bd5a5b4a,0xd8989404c58f04dca34d34d89899a764,0x71d0e34d0e89884c34d8989174c8934,0xf1e01c4c8934d890b0b8b1bbb6bfaf3b,0xfbbcdd07d5be44c99644c5e0e3f000e3,0xc9bd7ca9864c3973f009f6c1e6c21f12,0x187ce47c504c2d3c4a04a0003a4e7c,0xb4c0bb38c8b1bbb6b9b094c3e09b6cd0,0x287c3c4c60d360d60d40e60d51d000bf,0xda2d0060d660d6060d4a0f1d964c604c,0xd60d5c4c60dd9f1df1df95b1964c4c52,0xea4a2d6c4ca2d51d60d41d0ef1d41d60,0xa6ea4c4c52da2deaa64c37c4cf47c68f,0x198c4ceaa2d0ea4a0f9b9eab9ea196e,0x60d3bc4c0eeaa2d52da2d84bfd9eaea8,0xcbd51d505cc4c79590794a051d41d51d,0x9797b551d57951d7951d41d51d60d51d,0x941d60ddc4cd9797941d0960d47983f7,0x51d7951d7951d41d51d60d51dec4c0e7,0xc64c0e79487c41d804c60d551dfc4c79,0xd7941d7979460d7960d7960d4bf60d79,0xde48c60d80d4c051dd95e790941d7941,0x3300334a052d3a2d33d4c33e792d4c41,0x32932f64c83383057c34d3c37317db2d,0x258c36d4c35d4c33116bf058c0d4c318,0x8372e1af6c2e6ce73c70f1b2d3118383,0xc4c036a32e1e93292e149322e13b5c4c,0xd52d352d41d51d831e187d4c8358c2bd,0x41d0952d41d6b04bf952d0b052d4a0a2,0xd41d52d41d9a6952d41d89074c52d41d,0x58c7d4c41dab8989f952df9b941db952,0x52d41d52d41d52d41d52d41d52d0e895,0xd8941df73c41db9d41db941df952d41d,0x3e89174c0e8959f5d3c89890941d8941,0xe89882b0b2d4c41d052dab3e899a894b,0xcd90df0df0e86661e4b9b94454664443,0x6b038bd4c7ad98a0df1e87e63c4c3474,0xdfd9b9b9ed4c366dd4c3440dfd90df1e,0xcd9b92c0e196661e41e19666448fd4c0,0x681e4c44b92cd9b92c1e192e64c4c574,0x626e4c25e4c6632483e4cb92cd919196,0xc233e2722f1d7e4cd9f1df9b9b929196,0x26d26db04ce9a04c29787c49687c2dd4,0x26d7b22226d1e4ce949126a15c4c774c,0x8ae4c26d26de9292949229e4c2e28e4c,0x2e4ce9494912226a213e2e9224922272,0xd29e92491e2620e26de929e929492492,0x6fe4c39f1d660ee4cf1d6b487bf26d26,0x887cfd4c3e3999d90f4cf1df1df95b19,0x9a9393e4c3aa9001e394a0f1d6cdc04c,0xcf1d3939f1d4b39397bf392b0ef1d3ac,0x39f1d3f4cf1d3ac9a9392f4c390391f4,0x987ca9390e4c3e393a3939a90e39990e,0x394e4c3aa9eb4a390392bf1dd04c3ac9,0xdc93a39a939393b8e4c39396393ac9a9,0x3e196c4c974cd9c92cf9819cb7e52bf1,0x92cd9f98191984f4c55c92cd9c92c1e8,0xd72df981919aed72d88f4c572d86f4cc,0x7ab6d8ab6d6f94bf95b1961967f72db6,0xc4c8c74cb6db6d0e80e80bf4c93faf4c,0xdf9819198888cf4c72d0eb6d1e83e197,0xc23d6661e41e19444666448105cb6db6,0x5c23dd9ea5e6eae74cd9ea0e1973d257,0x3d23d668405c44d92cd9ea1e8019ea30,0xe1df981919cdfe1d8bfead92cd919197,0x5c93f905cf981919eae1d8fdea8705c5,0xf94b82e195b1960e19eaf74c8fdea8a0,0x5ce1d8fdeaea7a7a8fd8fd8aea2ef96,0x62d7e4115cea8fdea8f05cf98191988c,0xd9e92c62d62dcf4c62d0e0b4e454215c,0x2dc05c62dd9d97962d2e0b6e44bf084c,0x62d62d090b448315c64e92cd9e92c796,0x3f9f9e95b1919496715c48515ce92cd9,0x49722941f2ea915cd9ea191949815c49,0xf4ce9457ce9357c4978f497d3c494f4c,0xe4ce9495bf284c75d75d49493005c49f,0xdabe949315c75d49d05c6a1088c405c1,0xd75d4949c15cab0ee90e49b15c2f3f75,0x249495f4c497abe92e94929498d15c75,0xc0ee949505c0e492e4ce9494977f275d,0xc26490e75d4949e05c3b6a491abe9188,0xea125c489bf75d75d49abe9e94949415,0xaea1919a90a90f9f93a5b1919a96225c,0x557c88fea39a96f4ca99939c9d9325ce,0xa3aa98bfeaa93e4c3aa9ea384ca9105c,0x5cd02c0eea00a9115ceaeb4a03a288ce,0xe3a0ea9525cea425c39eaa93aa98b51,0x93a393aa9c9a951f39eabbfeaa9a90a9,0x57c3aa9ad3ca9d02c39a9a97f4ca999a,0x9a94e4c3aa9a9d02ceaa9a9205ca93a6,0xa3aa9a94b2b615c396eb4aa90a93a3aa,0x24c3857c6665e45466444d02ceaa9a93,0xf7ad98aaacb3b93a8c7e638484cd9aa2,0x6925c344f92cd9aaaa4a8cd9aa031969,0x4e1de1d09d25caaf92cd98b25c6a8c36,0x19819686e04c825c23da87c4a8c0ee1d,0x5c23de1d1923d1964a04a0f9f9e1d5b,0x23d23de1de1de25ce1d1e04a04a1e03,0x35c4a073d23d19662035c2f25c663240,0x24c957c014c49f04c2925c232e272201,0x224ad1491405c6a6a21e921784c4ad13,0x1635c1b8c4922435c2e2335c4ad235c2,0xa2211e9222122122249222721735c4ad,0x24ad111e25c4ad110e4911505c4926a6,0xf923d73d694a35c14ad18835c2491e26,0x2fb25c2e6909073d4a0196669b969866,0xd6969ca4b6969f9f969b9b96973d23de,0x69835c690af8923d73d8989696973d23,0x90e69b969f96923d73d6969b35c0af69,0x89f2f6969c25c9e69090e4b8973d23d8,0x6690af0e892e6904d4b1e4b89884c0af,0x83e0c35c890af891e695b235c6969,0x39d25c0e39000e39a90e39990e392e08,0x394a04a0003a0e3900424ca57c314ca9,0x8b35c39a939395b335c393963e08bfa9,0x19681e0adf1b19198d5f0a8d35c52b00,0xb57c0e1960007a08a0f9045cb9bb8c19,0x9198445c8eb8cebf2b4e03e83e0524c8,0xf0e79d9793a7c0a2c445ae41e08645c1,0x9d90e79d90e79090e79d9794e47979eb,0x3d196b45c42e79d92cf0a2c4480cf64d,0xc0e49797d2191949c45c493014a074da,0x11492910e493545c49445c1e14a7cd57,0x1e18bc8c4949e45c24911d45c490cf6a,0x29492e15e497491e1df6c21e49155c49,0xe18255c49491cf263b6a491491114949,0xf974d0b074d4a0196a3d74da3d449491,0xda3d9a645c74da3d9a0974da3d5b194b,0xf974df9b9a3db974da3d74da3d896974,0xd74da3d74d9a89899a255c0a2cab8989,0x69b9a3df974da3d74da3d74da3d74da3,0xf9a1e899a699a9a094b894b890e6961f,0x696a3dca9a899a1e8969699a699a9afb,0x90d8c46454cd59a9a1e899a694b1b2cf,0x5ccaf597ad98a59f9f9455c09b909191,0xbc4c8b84cd9dfd090b445e54cd555055,0x90b448655c55f0d59dfdd9dfd1e0b3e4,0x9194648a55ccaf7b57958855cdfdd90,0xb44797e57cd557a7a1dfd98a59f909b9,0x550591dfd9791e0b3e479d84cd979090,0x7557f4d6b3e55c791dfd9090b448c55c,0x55c779165cd979eb0924065c59f55c55,0xd7297278ded2e7c55c6a17297273786,0xd7b250ddc4cb3f50d50d297b2272f75,0x465c50d50d297b22365c2e781f7265c5,0x7772977722e7d55c76a7177729777278,0x50d297b22570e50d1e7b3e282f77750d,0x5c79865c59795599559905908665c50d,0x9c9993999855cd9a65c7979ab096b496,0x999c9993999aad990099e55c79994a09,0x65c0b0e79c94b393979094c79791ebb7,0x9c94b3939c65c794cf2e990bb794b396,0x9900e99c90e99390e99955cbb79d65c7,0x393933d0e99c90e99390e99fed0e996b,0x94b39393b265c599c94b1e390b79c94b,0x9f65c09e65c0e09be8c4ae8c4440b79c,0x9dfd090b448e579075c294c59d9d9795,0x5065c59dfdd9dfd1e0b3e4ec4c8394cd,0x575c294c598375cdfdd9090b448175c5,0x441e5795e5f3dd91dfd979591e0b1e48,0x5c591dfd9791e0b3e479594cd979090b,0x57eed8975c791dfd9090b448775c5586,0x5cd950d0b50d13d7f8c092962db75c42,0x24c227775c750d72972778175c7988c7,0x2315c280d4c8894c1e50d85a7c292989,0x9bf8c26a70e50d4c8c2950d290cf250d,0xd50dff8c29385c278804f50d50d5cf2,0xcf250d2415c27875c750d729728485c5,0xd6cf29209c26a751e50d5c8c2950d291,0xd4cfafca3a2cb9f6900fe0987cf50d50,0x5b5cfb9095093a2cca3a2c2cf694b692,0x9c85c0e795bb797989cf3a2cca985c69,0x375cd979d85c0e7913d7909c962d7943,0xcc913f399999975c79bb7999c9993999,0x97939397939515c397979b94c0e798a7,0xfc9609c395b04f09b0b4e79c9c979c97,0x95c79b09cc9f85c39e85c79bb0e799c,0x99a7cc923f39bb7999c9993999475c79,0x395b14f09957933dc933d39615c390b7,0x5ce933d09c4933b4d330b79acfc9709c,0x73737395c3d93eb0924295c73836a319,0x3495c5ad7b2735ad34b4c35ad3293277,0x30fd78695cf0df0d119c29595c2295c7,0xf0de9519c29419c49995c2895c777cad,0x5d4c5b4cf0df0dda7c29134c21a95c6a,0x38d877c95cf0db95c719c655cf55cf0d,0x9919c293b5966d95c25778759f0d8787,0xc29e24c20598e95c7a598af0d4b59b9b,0x5c2f0df0d715c23d4c3b1bff0df0daa7,0xdf0d559065c590ef0d7c8c29f0df0db4,0x3349332381a5cf0df0d0a5c29c19c2f0,0xa5c3d935a5c34a5c49324836a33a5ce9,0x5c22336d2237b4c336d35e3c32232326,0xb3d9a5c129c4a5c493595c28a5c36d7a,0x92494934949ca5c4974910f28aa5cb3d,0x9c2949496d4c8b4cb3db3d234c267c24,0xcb3dfa5c4949b75cb3d49ea5c6a14992,0xa5c3695c36a6a33e934938331b5c30b5,0x383367c37e3c3acd2b5c83b2d3629c3a,0x534b5cb2d3b5cf29cc75c3b2d389b4c3,0xdb2d8a3f9339cb93197b5c6308385b5c,0x2d1ef6c5e6c283c963cf5f39ad7a7ab2,0x5c7e4c838f94c3183e57c32e3c1d93cb,0xc165c03b2d111da8cb2d11135cb2d191,0x2b395cab5c1b2d188b5c8439cb2d3d75,0x1bb5c170ddbcd2b5c834a03b229c3bdb,0xc12d2d1d2d183111fa7c467c334c8e3c,0x5c939ce75c6a18df11e9839c12949cb5,0xe9abe92931ee9297b9294bcb3bb111db,0xb5cab89f9f9e9b9b9299a69eb091e95b,0xc70d70d0ee929e92943fa8fe90e29898,0xf70da39c2970de929e929e9297d4cbb4,0xe929e929e92929e9e929e9b929f9e9cc,0xeb70d2b70d9afa5c695b3bb95c092929,0x2970d29383c296b71f2929892b4b3b5c,0xd2b6bf8b2bf1e70d4bf24c5b3e3c97f,0xd0bbcf5cf295bbb0e70dd45c235c70d7,0xc5c31e13c5c722dca4c10308dcf70d70,0x4a03ac9a9391a5c996a5c5c11e914914,0x67c634ca2f127f1fd48d001ab5c14b5c,0xd1e1fa8c1335c111db4c13b4c112b7c7,0xc5c117c5c1d3f6c5c011dcfd39c04fa1,0x4b4bc95c99495c1bc5c1649c1ac5c188,0x2b9cddba1d013ac29cc9429ca90b5c39,0x9f6b4e3ca1d1007c6e6c483c22f7be5f,0xd1f3f8e4ca1da1d115bca7c6b067c5bc,0x3a1d11bccf1bb39c14f265c6a1a1d1a1,0xc5c717736a773cc5ce97773849c49777,0x30e5ad1e7b3e28e7ec5c35ad3293237d,0xd5c27dc5c78fc5c5ad5ad297b2277537,0xc7f0df0d29727882d5cf0df0dd49c291,0xde98259c29159c294986d5c25d5c26b3,0xf0de45c2f0df0db15c21888d5c6a0ef0,0x859c2755cbd5c365c72ef0dac8c29f0d,0x3fd5ce9222322738dd5cf0df0dcd5c29,0x2e5c336d31e5c3490e5c492312236a28,0x6df45c535c36d36d4922492495e24922,0x85e5c36d36d83e5c2492263230e3]) s20_cfg s20_l_8 s20_n_8 rfl (by decide +kernel)
def s20_d_9_2 : List (List Nat) := decSt W_tab 365 [0x327361f84992fd,0x32736181780793,0x12629fd3d67ca26,0x32736181780787,0x23626ccde283,0x32736181780788,0xbd941f07bb2,0x47ee82059de69dd7,0x327355274fd723,0x47ee82059de6954a,0x10e4c309a4352c,0x23627865e352,0x327355274fce96,0xbcce7c842c0,0x327361817c48ce,0x32736181aee7bb,0x236ab0a763cb,0x10e4c309f16da1,0x10e4c3521e058a,0x10e5f4cbea5af3,0x17959f21b2ae]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_9_2 : LevelNA s20_T 9 s20_d_9_2 := levelStepA_fast (nl := 892) (nx := s20_x_8) (decHints s20_P 1069 [0x88e5cb3db3d7e5cd59c490e5c491d5c2,0x6e49b7f2b3d2583c24949ae5c4971e49,0xcb3db3d4949ce5c3b6a4910e49769c29,0x3d8de5c1e49385c219490eb3d055c2b8,0x9f69c293493f5c2381f5c738fe5cb3db,0xd83469c38e5c382d5c36a6ab2db2d83e,0x10a3cb2d1207c8e6c683c25f14f5c1b2,0x3b2d1113b8cb2d11735cb2d1d15cae4c,0xc1b2d185f5c8179c485c465cb2d34c5c,0x3c15f14f5c1115be59c5bcb4bec5c7f5,0x2e1e15cbe4c118f5c172e1307c9e6c78,0xa1118df1e1e91579c1292e14919f5c12,0xe9290ee93e18af5c8679c585c565c016,0x8b3e5c292910ee95b0ee9ab0ee929e97,0xe9e929e929293b5f5c70d70de9e929e9,0xe929e9255c835c70d70de9e929e91e29,0x70d979ccf5c2929b9bb0e70de9e9290e,0x5c2929e929e929e929e929e98ef5c70d,0x7f2970d2932f293b6f5c70d70d8b6bcd,0xf29b970d5bbb0e70d355c935c70d70dd,0x6c171da4c1118106c70d70d1bdf5c6c,0xc8b6bcbfc5c6a1406c111e9111491113,0xc111507cae6c42f80f117f5c1118b169,0x1a1d4e16b8c2e1a35c1119bf7bf111a3,0x606c1506c1111bef5c1ba79c7cf665c0,0x8b269c8b6bcb0d5c1806c1389c1706c1,0x1d1abfde4ca1d1607cbe6cf6f35fa1d1,0xd11bff5c1bb79c8cf3cf0a1d6a1a1d1a,0xd19199a6669e3d83d694665b1919f9a1,0x9af9f969b9b969699a6909e3d83dd983,0x9a699a699a9a1e6983de3d9a3e699aca,0xf969906cc2dcf5c2bc2d83de3d83de3d,0xe3d83de3d83d9a0e69e3d83d6969b969,0x2d9ace699a694b699a0e699a0e690969,0x62b0ec2d9a0e699a0e699d4ceb4cc2dc,0x9b9c9f90b08a06cc2dc2ddf5cbcf6969,0xc8989f9f93ab9b9c99a69c06c89ab09b,0xc93ac9001e3a4a0a93ac93ac999cad06,0x3ac9c93a3ac989b35c3ac989fb4c3a0e,0xc890ec93a03a89689cef5cc92b0e890e,0x93a993a89016c893a3ac93af06c89e06,0x3a3ac93a1ec94a3a03aa90e3ac90e3ac,0x93a3ac93a2b893a3ac93af9fde3cc9c9,0x89789c8bff5cccfc9c9b90e3ac93a2b8,0x969e3d83de3d83de3d83de3d69699a2b,0xc2de7f2bc2d69043c69699a699a699a6,0x5c985c69b969683d0ec2dad4c0c4cc2d,0xc8909c9b9c9f93a8116cc2dc2d006c0c,0xaab89516c0e899a894b89416c0e89316,0x907fc956f0ec93a3ac93ac93ac93ac93,0xc2e891c4c0e89934cee3c8989c9c989c,0x89895b7b106cdcf9cfc903a2b4e89c35,0x3a89916c89816c89716c89616cc9c93a,0xc2f43dc952fc9a1fc9c93ac93ac93ac9,0x206c2c5cacfc903ab9892b892b89a34c,0x16c00991e05999599966f5982b895b7b,0x7a08a8a004b59b9c93b596394fd598a,0x65c598e0125c391e07b7cc9b34c39599,0xf337d1e0316cc9f89c39306c3c5c5598,0x3c1e0907cde6cd83c173c4fd85c16c76,0xb3b9999cbb36d16c00e3f1e03d67c31f,0x5c965c8e0225cee4c0e3f07a08a8a00c,0x7a7e8a1e06bc06c6b889cb2d34c5c3c8,0xcc34c2f3c00a07cee6c17f273cedf68d,0xd85ca65c7a8a1e0325c0f4c008b7ce67,0x999886f99be06bd06c6b989c406c5c5c,0xcc9c9a9126c3939b1f88e16c000c9993,0x93e0425c39009b7cc9d34c393e03ad99,0x616cc9299c39606c7c5ce55c226c4cf9,0xf83c473cb1f426c99326c8943cdadbe0,0x26c000ab7c077ce34c4f3c00b07c0f6c,0x525c1f4c3e03a2a9cc91a9ca9626c395,0x6c7ba89cab5c726c88c5ce85cc65c3e0,0xa900093c39a9a9991ea996f39be07be0,0x9c9a90000ea900f34c177ca9a9826c1e,0x7bf06c1ea9706cac5cf85c3986e0a9a,0x44ce8fd07c1f6c193c45fc1fced00fe,0xbc5c095cd65c8a000bbf3f4ccb7c277c,0x7b016c7bc89c806c]) s20_cfg s20_l_8 s20_n_8 rfl (by decide +kernel)
def s20_d_9 : List (List Nat) := (s20_d_9_0 ++ (s20_d_9_1 ++ s20_d_9_2))
theorem s20_l_9 : LevelNA s20_T 9 s20_d_9 := (LevelNA_append s20_l_9_0 (LevelNA_append s20_l_9_1 s20_l_9_2))
def s20_x_9 := toC16 s20_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_9 : 189 = s20_d_9.length := by decide +kernel
def s20_d_10 : List (List Nat) := decSt W_tab 365 [0x327361817c12b6,0x327361818a5059,0x327361817c12b9,0x327361ef979cb4,0x327361817c12cc,0x1ac9368917bec8c,0x327361817c2803,0x327361aa07d3bc,0x327361817c1e08,0xb08dbf53d6315e,0x32736181a8ce80,0x32739743116cd2,0x32736181b7095f,0x1bd6095fbfe707e,0x327361817c12a7,0x2362757bc7f8,0x327361817c12a4,0x2362757bc51b,0x327361817c12a5,0x23626cd1eda1,0x327361817c12a6,0xbd941f486d0]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_10 : LevelNA s20_T 10 s20_d_10 := levelStepA_fast (nl := 189) (nx := s20_x_9) (decHints s20_P 1228 [0x90b445e514d5505557a555db555cb555,0xd1e54a2cd94a2c1e0b3e4884dd94a2c0,0x73c54d7d514d558cb4a2cd9090b448d4,0x876d05d05d473c0908d488ad505d5091,0x889cd7a05d8a05df99dfb909199ad648,0xccd50e05d21f0905d0927d405d448d40,0x5547d555878d05d05dced09383c48888,0x90998d664e5655d7d5505557a555db5,0x55a2cd95a2c1e091e6096681ddd95a2c,0x5454565545857d5a2cd90909668d8d1e,0x619468f8dd96a2c2bd09191941919464,0x9d90919194197a198a0e195b19194619,0xd929d090e19683bd456a2cd96a2c19d0,0x57a7a1e5db555cb55520f555867d6a2c,0x2c001e0b3e404bd4a0090b4406e58ad5,0x9545e7d54dd07a2c0090b44849d1e57a,0x4045dd4005bd2e0c93c0959d4055050,0x48869d57a08a1e00b0b9090090098064,0xb666f96664e4664446563e07dd092a3c,0x1e67bd6686bdd98a2c88dd696d60666f,0x9d66889d66448a2cd98a2c8cddd98a2c,0x7f419cb5191998d608d489bd8a2cd98a,0xf6840fa6da6dc4f37f696d659d4a6d41,0x77d197a198a0e195b1919bbd61961987,0xe19688b9d40ea6dcbdb7fa6da6d1919,0xf5b1dd88b84d890f5881eda6da6d8dbd,0xf94c3cb93c3c193ed6b0f04bd4a05b32,0xd9d04a00ab6a3cab6bd7a7a9a2c4a8a0,0x886ed0e9a2c00018f4a005ed4a08ebd0,0x2f5b2dd9b46d11f09a2c0855f838f888,0x89ed0d9d000ab7a3cabadd0052e05b4,0xc878f8880cd7a08a1e00b06b2e08062e,0xf66d5f6662e4b9b94664656443e08b13,0x8660666fb666abebdd9aa2c50fb9b987,0xb981e68f13c44aa2cd9aa2c1e81e6efd,0x61fcb519f945b1909648d4897daa2cd9,0x94cd19f98a3c5b197bd65dd46ad41919,0x95b197cd6196efd866ab4ed6ad6ad191,0x40e6ad1919ded197a198a19f92e3c4bf,0x4656448fed6ad6ad1919f95b1968828d,0x6605ed4a087d9a3cbbd6671f6664e466,0xba2c000e5f4a002e67cd667afb1e6f96,0x3c419627d40dd0ba2c0810f1e680fd44,0x191981f81e0cbaa3c19619cb58040419,0xfad47a198a800019195b82e066196196,0xa555b95556555ddf51981e0806f19688,0x555f3d555095554555ccd2e516f57a58,0xdd9f3d1e0b3e49b6edd9f3d090b4469d,0x5f3d5095458891ff3dd9090b44826ff3,0x3d428d49bd0ff3df3dd7f09b9d45043c,0x5cd4856f7a50ef3d1f3c09f3d09fad4f,0x4c19a43c68886f58876ff3df3d66f09,0x8b8fb8d4d088b43c7a6a0b6af949fb96,0xe6a8cb847f8cb89b5b49d6a6a6bf6f6b,0x6a5ba2f6a6a5b0fd6a6a7b3b86b8fbd1,0x8e2f888886dd6a6a8c1f8b04c4b26f0e,0x7b74f5b86d6a6a6b07f6be8d8a4f6a6a,0x14c4b36f7a1e6a5bb2f6a6a5bcad6a6a,0xa0e860e4bf90eb95b98b6f6a6a8bdd85,0xdba9d1e09f90eb91e09b94bf9b9ebb98,0x5b10fca04df90eb97b55fca04df90eb9,0xc2b8bc1f090904dca04df90e4bf90eb9,0x4bf94bf94bf94bf94bf98d4f04dcaa14,0x1f04d04ddbab7dd0904d0929d09ced09,0x8bab66f09ebb90e04d5bf5f04d04d7b0,0x806060f000363c050802f04d04d1b2b,0x7b52f7b6b78df6d7a012f8a000b06b,0x7b97d0011f000db67fdb9bd004dd0,0x4f1b79f8bab5b91fca2c4e0c2f2e00dd,0xc7d0963c0524c0863c0f4f070f0001bd,0xcd4a0db0b3cdbabd4a07bd83c7b6bead,0x1b4df1bc14c8bab5b3fd7a04a04a07b3,0xca2c0]) s20_cfg s20_l_9 s20_n_9 rfl (by decide +kernel)
def s20_x_10 := toC16 s20_d_10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_10 : 22 = s20_d_10.length := by decide +kernel
def s20_d_11 : List (List Nat) := decSt W_tab 365 [0x2362757bc7f1]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_11 : LevelNA s20_T 11 s20_d_11 := levelStepA_fast (nl := 22) (nx := s20_x_10) (decHints s20_P 42 [0x88ad7a7a847d88856d7a7a8dad88814d,0x83bd8889ad0e7a857d7a7a807d7a7a88,0x8ccd7a7a848d]) s20_cfg s20_l_10 s20_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowNA s20_R s20_T 12 := lowSearchA s20_B s20_l_11 (by decide +kernel)

def T_raw : Nat := 11683360133545394176
def wit : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_aon (T := T_raw) (V := 12) s20_B (by change LowNA s20_R s20_T 12; exact s20_L) h hlt

end PEqualNP.Outside.V_meta_130621__k12

theorem PEqualNP.Outside.V_meta_130621__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11683360133545394176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11683360133545394176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130621__k12.upper, PEqualNP.Outside.V_meta_130621__k12.lower⟩
