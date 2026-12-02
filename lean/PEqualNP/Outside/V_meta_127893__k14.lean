import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127893__k14
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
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
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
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
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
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
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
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
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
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
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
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
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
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
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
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
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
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
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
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
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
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
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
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
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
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
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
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
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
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
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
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
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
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
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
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
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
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
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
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
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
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
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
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
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0:=0xaaaaaaaaaaaaaaaa
def w1:=0xf0f0f0f0f0f0f0f0
def w2:=0xcccccccccccccccc
def w3:=0xff00ff00ff00ff00
def w4:=0xffff0000ffff0000
def w5:=0xffffffff00000000
def w6:=0xf000f000f000f000
def w7:=0xff000000ff000000
def w8:=0xaaaa0000aaaa0000
def w9:=0xaa00aa00aa00aa00
def w10:=0xa0a0a0a0a0a0a0a0
def w11:=0xffff000000000000
def w12:=0xcc00cc00cc00cc00
def w13:=0xa0a0a0a0a0a0a0a
def w14:=0xcccc0000cccc0000
def w15:=0x8888888888888888
def w16:=0x2222222222222222
def w17:=0xc0c0c0c0c0c0c0c0
def w18:=0xa000a000a000a000
def w19:=0xfcfcfcfcfcfcfcfc
def w20:=0xaa000000aa000000
def w21:=0xaaaa0000aaaa
def w22:=0xc0c0c0c0c0c0c0c
def w23:=0x5500ff005500ff00
def w24:=0xf0f00000f0f0000
def w25:=0xaaa0aaa0aaa0aaa
def w26:=0x3030303030303030
def w27:=0xcccccccc00000000
def w28:=0x3300330033003300
def w29:=0xeeeeeeeeeeeeeeee
def w30:=0xdd00dd00dd00dd00
def w31:=0xf0f0f0f00000000
def w32:=0x4444444444444444
def w33:=0xf0f00000f0f0
def w34:=0xff000000ff00
def w35:=0x5050f0f05050f0f0
def w36:=0x55ff000055ff0000
def w37:=0x3333000033330000
def w38:=0xeccceccceccceccc
def w39:=0xf000f000f000f00
def w40:=0x5454545454545454
def w41:=0xcccc0000cccc
def w42:=0xfff00000fff0000
def w43:=0x4444cccc4444cccc
def w44:=0x4ccc4ccc4ccc4ccc
def w45:=0xfcfc0000fcfc0000
def w46:=0x30f030f030f030f0
def w47:=0xd0d0d0d0d0d0d0d0
def w48:=0xf0f00000f0f00000
def w49:=0x3300ff003300ff00
def w50:=0x3f003f003f003f00
def w51:=0xa2a2a2a2a2a2a2a2
def w52:=0xf0000000f0000000
def w53:=0xbb00bb00bb00bb00
def w54:=0xc000c000c000c000
def w55:=0xfcfcfcfc00000000
def w56:=0x5500550055005500
def w57:=0xfffff000fffff000
def w58:=0xf0000000f000
def w59:=0x22aa22aa22aa22aa
def w60:=0x3333333300000000
def w61:=0x5000f0005000f000
def w62:=0x5050505050505050
def w63:=0x50f050f050f050f0
def w64:=0xdddd0000dddd0000
def w65:=0xf0f0000000000000
def w66:=0xfcfcf0f0fcfcf0f0
def w67:=0xccc0ccc0ccc0ccc
def w68:=0x8800880088008800
def w69:=0xb0b0b0b0b0b0b0b0
def w70:=0xee00ee00ee00ee00
def w71:=0xfcfcfcfcf0f0f0f0
def w72:=0x2222aaaa2222aaaa
def w73:=0x3000300030003000
def w74:=0x3030f0f03030f0f0
def w75:=0x3333000000000000
def w76:=0xa0aaa0aaa0aaa0aa
def w77:=0xcc000000cc000000
def w78:=0xfcccfcccfcccfccc
def w79:=0xaaaaaa00aaaaaa
def w80:=0x5f005f005f005f00
def w81:=0xeeaacc00eeaacc00
def w82:=0xf5000000f5000000
def w83:=0x2200aa002200aa00
def w84:=0xaaaa8888aaaa8888
def w85:=0xeecceecceecceecc
def w86:=0xeeee0000eeee0000
def w87:=0xfaaaf000faaaf000
def w88:=0xfcfc000000000000
def w89:=0xffffccccffffcccc
def w90:=0x5555000055550000
def w91:=0xeaeac0c0eaeac0c0
def w92:=0xf3f30000f3f30000
def w93:=0xf500f500f500f500
def w94:=0xf500ff00f500ff00
def w95:=0xf5f50000f5f50000
def w96:=0xf5ff0000f5ff0000
def w97:=0xa000a000a000a00
def w98:=0xa0a00000a0a0000
def w99:=0xaaaaaaa0aaaaaaa
def w100:=0xf0000000f000000
def w101:=0xf0f000000000000
def w102:=0x44cc44cc44cc44cc
def w103:=0xa000aaaaa000aaaa
def w104:=0xaaaa00aaaaaa00aa
def w105:=0xaaaa0a0aaaaa0a0a
def w106:=0xaaaa0aaaaaaa0aaa
def w107:=0xcccc000000000000
def w108:=0xf4f4f4f4f4f4f4f4
def w109:=0x22aa000022aa0000
def w110:=0x22aaaaaa22aaaaaa
def w111:=0x33ff000033ff0000
def w112:=0x5500000055000000
def w113:=0x8080808080808080
def w114:=0x8888000088880000
def w115:=0xa0a0aaaaa0a0aaaa
def w116:=0xa0aaaaaaa0aaaaaa
def w117:=0xdd000000dd000000
def w118:=0xf000ff00f000ff00
def w119:=0xf0f00000ffff0000
def w120:=0xf0f03030f0f03030
def w121:=0xf0f0ffff00000000
def w122:=0xf0ff0000f0ff0000
def w123:=0xf2f2f2f2f2f2f2f2
def w124:=0xfaf0faf0faf0faf0
def w125:=0xfafafafafafafafa
def w126:=0xff003300ff003300
def w127:=0xffaaffaaffaaffaa
def w128:=0xa0a00000a0a0
def w129:=0xaa000000aa00
def w130:=0xaa00aa00aa00aa
def w131:=0xa0aaaaa0a0aaaaa
def w132:=0x2200ff002200ff00
def w133:=0x22ff000022ff0000
def w134:=0x2a2a2a2a2a2a2a2a
def w135:=0x2aaa2aaa2aaa2aaa
def w136:=0x3000f0003000f000
def w137:=0x3300000033000000
def w138:=0x5d5d00005d5d0000
def w139:=0xa0a00000a0a00000
def w140:=0xaaaaa000aaaaa000
def w141:=0xbbbb0000bbbb0000
def w142:=0xc000ccccc000cccc
def w143:=0xc0c0ccccc0c0cccc
def w144:=0xc0f0c0f0c0f0c0f0
def w145:=0xc4c4c4c4c4c4c4c4
def w146:=0xecececececececec
def w147:=0xee000000ee000000
def w148:=0xf0003000f0003000
def w149:=0xf0f0f0f000000000
def w150:=0xf300f300f300f300
def w151:=0xf3f3f0f0f0f0f0f0
def w152:=0xfff0ff00ff00ff00
def w153:=0x888800008888
def w154:=0x303000003030000
def w155:=0x303030300000000
def w156:=0xc0c00000c0c0000
def w157:=0x44cccccc44cccccc
def w158:=0x4c4c4c4c4c4c4c4c
def w159:=0x5d005d005d005d00
def w160:=0x5fff00005fff0000
def w161:=0x6666666666666666
def w162:=0x70f070f070f070f0
def w163:=0x7f007f007f007f00
def w164:=0x8a8a8a8a8a8a8a8a
def w165:=0xa0000000a0000000
def w166:=0xa200a200a200a200
def w167:=0xa2a20000a2a20000
def w168:=0xbb000000bb000000
def w169:=0xbb003300bb003300
def w170:=0xc0c0c0c0cccccccc
def w171:=0xcccc4444cccc4444
def w172:=0xcfcfcccccfcfcccc
def w173:=0xcfcfcfcfcccccccc
def w174:=0xeeeecccceeeecccc
def w175:=0xf000fcccf000fccc
def w176:=0xf0f000f0f0f000f0
def w177:=0xf0f050f0f0f050f0
def w178:=0xf0f0c0c0f0f0c0c0
def w179:=0xf3000000f3000000
def w180:=0xfafaf0f0fafaf0f0
def w181:=0xfc00fc00fc00fc00
def w182:=0xfcccf000fcccf000
def w183:=0xfcfccccccccccccc
def w184:=0xff000f00ff000f00
def w185:=0xff005f00ff005f00
def w186:=0xff00cc00ff00cc00
def w187:=0xff0a0a0aff0a0a0a
def w188:=0xa0000000a000
def w189:=0xcccccc00cccccc
def w190:=0xf0f0f000f0f0f0
def w191:=0xaaa8aaa0aaa8aaa
def w192:=0xc0c0c0c00000000
def w193:=0xe0e0e0e0e0e0e0e
def w194:=0xf00ff000f00ff00
def w195:=0x2020a0a02020a0a0
def w196:=0x20a020a020a020a0
def w197:=0x2a002a002a002a00
def w198:=0x33330000ffff0000
def w199:=0x3333ffff00000000
def w200:=0x4c4ccccc4c4ccccc
def w201:=0x5050f0505050f050
def w202:=0x50f0f0f050f0f0f0
def w203:=0x5500f5005500f500
def w204:=0x5f00ff005f00ff00
def w205:=0x7700ff007700ff00
def w206:=0x77ff000077ff0000
def w207:=0x88aa88aa88aa88aa
def w208:=0xa000a888a000a888
def w209:=0xa0f000f0a0f000f0
def w210:=0xaa00ff00aa00ff00
def w211:=0xaaaa2222aaaa2222
def w212:=0xaaff0000aaff0000
def w213:=0xaf000f00af000f00
def w214:=0xb0b03030b0b03030
def w215:=0xcc00ff00cc00ff00
def w216:=0xcececececececece
def w217:=0xcf00cf00cf00cf00
def w218:=0xdcdcdcdcdcdcdcdc
def w219:=0xdd005500dd005500
def w220:=0xdd550000dd550000
def w221:=0xe0e0e0e0e0e0e0e0
def w222:=0xeaeaeaeaeaeaeaea
def w223:=0xf3f3f0f0f3f3f0f0
def w224:=0xf3f3f3f300000000
def w225:=0xfcfc0000cccc0000
def w226:=0xfcfccccc00000000
def w227:=0xfcfcf0f0f0f0f0f0
def w228:=0xff22ff22ff22ff22
def w229:=0xff30ff30ff30ff30
def w230:=0xff44ff44ff44ff44
def w231:=0xffffa000ffffa000
def w232:=0xfcfcfcfcfcfc
def w233:=0xcc00cc00cc00cc
def w234:=0xf000f000f000f0
def w235:=0x808080808080808
def w236:=0xc0ccccc0c0ccccc
def w237:=0x1010101010101010
def w238:=0x105030f0105030f0
def w239:=0x10f010f010f010f0
def w240:=0x1100110011001100
def w241:=0x1100ff001100ff00
def w242:=0x11ff000011ff0000
def w243:=0x15003f0015003f00
def w244:=0x1f001f001f001f00
def w245:=0x2020202020202020
def w246:=0x20f020f020f020f0
def w247:=0x2200220022002200
def w248:=0x2f002f002f002f00
def w249:=0x3030b0b03030b0b0
def w250:=0x3300bb003300bb00
def w251:=0x3b003b003b003b00
def w252:=0x3b3b00003b3b0000
def w253:=0x3f3f00003f3f0000
def w254:=0x3f3f3f3f00000000
def w255:=0x4040c0c04040c0c0
def w256:=0x4400cc004400cc00
def w257:=0x5454505054545050
def w258:=0x5454545450505050
def w259:=0x5f0055005f005500
def w260:=0x5f5500005f550000
def w261:=0x7070707070707070
def w262:=0x8c8c8c8c8c8c8c8c
def w263:=0xa0a000a0a0a000a0
def w264:=0xa0a02020a0a02020
def w265:=0xa8a8a0a0a8a8a0a0
def w266:=0xa8a8a8a8a8a8a8a8
def w267:=0xaa000a00aa000a00
def w268:=0xaa002200aa002200
def w269:=0xb0003000b0003000
def w270:=0xb0f030f0b0f030f0
def w271:=0xbabababababababa
def w272:=0xbf003f00bf003f00
def w273:=0xc0c0f0f0c0c0f0f0
def w274:=0xcccc0000ffff0000
def w275:=0xccccffff00000000
def w276:=0xcfcccfcccfcccfcc
def w277:=0xcfcf0000cfcf0000
def w278:=0xcfcf0f0fcccc0000
def w279:=0xcfcfcccc0f0f0000
def w280:=0xcfcfcfcf00000000
def w281:=0xddccddccddccddcc
def w282:=0xe0a0c000e0a0c000
def w283:=0xea00c000ea00c000
def w284:=0xeeaaeeaaeeaaeeaa
def w285:=0xeeccaa00eeccaa00
def w286:=0xf0005000f0005000
def w287:=0xf000c000f000c000
def w288:=0xf0f05050f0f05050
def w289:=0xf3f0f3f0f3f0f3f0
def w290:=0xf3f3000000000000
def w291:=0xf3f30000ffff0000
def w292:=0xf3f3f3f3f0f0f0f0
def w293:=0xf3f3ffff00000000
def w294:=0xf444fcccf444fccc
def w295:=0xf5f0f5f0f5f0f5f0
def w296:=0xf5f5f0f0f5f5f0f0
def w297:=0xfa000000fa000000
def w298:=0xfa00fa00fa00fa00
def w299:=0xfafa0000fafa0000
def w300:=0xfc000000fc000000
def w301:=0xfcf0fcf0fcf0fcf0
def w302:=0xfcfc0000ffff0000
def w303:=0xfcfcccccfcfccccc
def w304:=0xfcfcfcfccccccccc
def w305:=0xfcfcffff00000000
def w306:=0xff005500ff005500
def w307:=0xffccffccffccffcc
def w308:=0xffffc0c0ffffc0c0
def w309:=0xffffcc00ffffcc00
def w310:=0xc0c00000c0c0
def w311:=0xcc000000cc00
def w312:=0xcccccccccccc
def w313:=0xa0a0a000a0a0a0
def w314:=0xcf00cc00cf00cc
def w315:=0xcf00cf00cc00cc
def w316:=0xff000000ff0000
def w317:=0xff00cc00cc00cc
def w318:=0xff00f000f000f0
def w319:=0x303000000000000
def w320:=0x30300000f0f0000
def w321:=0x3030000ffff0000
def w322:=0x3030f0f00000000
def w323:=0x303ffff00000000
def w324:=0x8aaaaaa08aaaaaa
def w325:=0xa0000000a000000
def w326:=0xa000f000a000f00
def w327:=0xa00aa000a00aa00
def w328:=0xa0f00000a0f0000
def w329:=0xaaaa0000aaaa000
def w330:=0xaaaceee0aaaceee
def w331:=0xc000c000c000c00
def w332:=0xc0c0c0ccccccccc
def w333:=0xcaeaeae0caeaeae
def w334:=0xd000d000d000d00
def w335:=0xd0d00000d0d0000
def w336:=0xe000e000e000e00
def w337:=0xe0e00000e0e0000
def w338:=0xf0f0000ffff0000
def w339:=0xf0f0c0c0c0c0c0c
def w340:=0xf0fffff00000000
def w341:=0xfff0ccc0fff0ccc
def w342:=0xffff0000ffff000
def w343:=0x2000a0002000a000
def w344:=0x2a222a222a222a22
def w345:=0x2a2a22222a2a2222
def w346:=0x3000b0003000b000
def w347:=0x30300000ffff0000
def w348:=0x30303030f0f0f0f0
def w349:=0x30303030fcfcfcfc
def w350:=0x3030fcfc3030fcfc
def w351:=0x3030ffff00000000
def w352:=0x30f000f030f000f0
def w353:=0x3222322232223222
def w354:=0x3232323232323232
def w355:=0x3322332233223322
def w356:=0x3b0000003b000000
def w357:=0x3b0a3b0a3b0a3b0a
def w358:=0x3c3c3c3c3c3c3c3c
def w359:=0x3ccc3ccc3ccc3ccc
def w360:=0x3f000f003f000f00
def w361:=0x3f3f000000000000
def w362:=0x4040404040404040
def w363:=0x4400440044004400
def w364:=0x4ccccccc4ccccccc
def w365:=0x5000500050005000
def w366:=0x50f0d0f050f0d0f0
def w367:=0x50f0dcfc50f0dcfc
def w368:=0x5444544454445444
def w369:=0x5d0000005d000000
def w370:=0x5d00ff005d00ff00
def w371:=0x5d0cff0c5d0cff0c
def w372:=0x5dff00005dff0000
def w373:=0x5dff0c0c5dff0c0c
def w374:=0x5f00df005f00df00
def w375:=0x5f00dfcc5f00dfcc
def w376:=0x5fffa0005fffa000
def w377:=0x7700770077007700
def w378:=0x8000800080008000
def w379:=0x8800000088000000
def w380:=0x8800cccc8800cccc
def w381:=0x88cc00cc88cc00cc
def w382:=0x88cc88cc88cc88cc
def w383:=0x8aaa0aaa8aaa0aaa
def w384:=0x9090909090909090
def w385:=0x9900990099009900
def w386:=0xa0000aaaa0000aaa
def w387:=0xa0002000a0002000
def w388:=0xa000aa00a000aa00
def w389:=0xa000eccca000eccc
def w390:=0xa0aa0000a0aa0000
def w391:=0xa0aa00aaa0aa00aa
def w392:=0xa0f0a0f0a0f0a0f0
def w393:=0xa2000000a2000000
def w394:=0xa200ff00a200ff00
def w395:=0xa222a222a222a222
def w396:=0xa2a2aaaaa2a2aaaa
def w397:=0xa2aaa2aaa2aaa2aa
def w398:=0xa2ff0000a2ff0000
def w399:=0xa888a000a888a000
def w400:=0xa888a888a888a888
def w401:=0xa8a0a8a0a8a0a8a0
def w402:=0xaa0a0a0aaa0a0a0a
def w403:=0xaa0aaa0aaa0aaa0a
def w404:=0xaa222222aa222222
def w405:=0xaa22aa22aa22aa22
def w406:=0xaa88aa88aa88aa88
def w407:=0xaaa0a0a0aaa0a0a0
def w408:=0xaaaa8080aaaa8080
def w409:=0xaaaa8800aaaa8800
def w410:=0xababaaaaababaaaa
def w411:=0xababababaaaaaaaa
def w412:=0xae000c00ae000c00
def w413:=0xae0c0000ae0c0000
def w414:=0xae0c0c0cae0c0c0c
def w415:=0xae0cae0cae0cae0c
def w416:=0xaeae0c0caeae0c0c
def w417:=0xaeaeaeaeaeaeaeae
def w418:=0xaf00af00af00af00
def w419:=0xafffa000afffa000
def w420:=0xb0a0b0a0b0a0b0a0
def w421:=0xb0f0b0f0b0f0b0f0
def w422:=0xb3a0b3a0b3a0b3a0
def w423:=0xba00ba00ba00ba00
def w424:=0xbb330000bb330000
def w425:=0xbbaabbaabbaabbaa
def w426:=0xbf00bf00bf00bf00
def w427:=0xc000c888c000c888
def w428:=0xc000f000c000f000
def w429:=0xc0ccc0ccc0ccc0cc
def w430:=0xc3c3c3c3cccccccc
def w431:=0xc3c3ccccc3c3cccc
def w432:=0xc444c444c444c444
def w433:=0xc888c888c888c888
def w434:=0xcccc00cccccc00cc
def w435:=0xcccc0c0ccccc0c0c
def w436:=0xcccc4ccccccc4ccc
def w437:=0xccff0000ccff0000
def w438:=0xceee0aaaceee0aaa
def w439:=0xcfcf000000000000
def w440:=0xcfcf0000cccc0000
def w441:=0xcfcfcccc00000000
def w442:=0xcfffc000cfffc000
def w443:=0xcfffc0c0cfffc0c0
def w444:=0xcfffcc00cfffcc00
def w445:=0xcfffcccccfffcccc
def w446:=0xd000d000d000d000
def w447:=0xd0c0d0c0d0c0d0c0
def w448:=0xd0f050f0d0f050f0
def w449:=0xd0f0d0f0d0f0d0f0
def w450:=0xdc00dc00dc00dc00
def w451:=0xdcfc50f0dcfc50f0
def w452:=0xdf005f00df005f00
def w453:=0xdf00df00df00df00
def w454:=0xdfcc5f00dfcc5f00
def w455:=0xe000eccce000eccc
def w456:=0xe222e222e222e222
def w457:=0xeccc4ccceccc4ccc
def w458:=0xeccca000eccca000
def w459:=0xeea2eea2eea2eea2
def w460:=0xeeeea2a2eeeea2a2
def w461:=0xeeeeeccceeeeeccc
def w462:=0xf000faaaf000faaa
def w463:=0xf0f030f0f0f030f0
def w464:=0xf0f0fcfcfcfcfcfc
def w465:=0xf100ff00f100ff00
def w466:=0xf1ff0000f1ff0000
def w467:=0xf222f222f222f222
def w468:=0xf300ff00f300ff00
def w469:=0xf3f0f0f0f3f0f0f0
def w470:=0xf3f30000f0f00000
def w471:=0xf3f3f0f000000000
def w472:=0xf3ff0000f3ff0000
def w473:=0xf5550000f5550000
def w474:=0xf5f0f0f0f5f0f0f0
def w475:=0xf5f0fff0f5f0fff0
def w476:=0xf5fff0f0f5fff0f0
def w477:=0xfa00f000fa00f000
def w478:=0xfaaa0aaafaaa0aaa
def w479:=0xfaaafaaafaaafaaa
def w480:=0xfaf00000faf00000
def w481:=0xfaf0f0f0faf0f0f0
def w482:=0xfccc00ccfccc00cc
def w483:=0xfccc0c0cfccc0c0c
def w484:=0xfccc0cccfccc0ccc
def w485:=0xfcccf444fcccf444
def w486:=0xfcfc0000f0f00000
def w487:=0xfcfcccccf0f00000
def w488:=0xfcfcf0f000000000
def w489:=0xfcfcf0f0cccc0000
def w490:=0xfcfcf0f0fffff0f0
def w491:=0xfcfcfffff0f0f0f0
def w492:=0xfdf0fdf0fdf0fdf0
def w493:=0xfdfdf0f0fdfdf0f0
def w494:=0xff003f00ff003f00
def w495:=0xffa0ffa0ffa0ffa0
def w496:=0xffaa0000ffaa0000
def w497:=0xffaaaaaaffaaaaaa
def w498:=0xffc0ffc0ffc0ffc0
def w499:=0xfff0f0f0fff0f0f0
def w500:=0xffff0aaaffff0aaa
def w501:=0xffff2222ffff2222
def w502:=0xffff3030ffff3030
def w503:=0xffff3300ffff3300
def w504:=0xffffa0a0ffffa0a0
def w505:=0xffffaa00ffffaa00
def w506:=0xffffcccccccccccc
def w507:=0xfffff0f0f0f0f0f0

def s0_T : Nat := 1880844493789993498
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,8,16]
def s0_QM : List Nat := [1,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1:=[[w0,w69],[w222,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2:=[[w26,w0,w1],[w32,w0,w1],[w0,w17,w1],[w0,w29,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [531]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 7668058320836127338
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,64]
def s1_QM : List Nat := [1,4,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,4]]
def s1_d_1:=[[w0,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2:=[[w22,w0,w2],[w26,w0,w1],[w0,w17],[w0,w17,w2],[w0,w17,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 2 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 5 = s1_d_2.length := rfl
def s1_d_3:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 5) (nx := s1_x_2) (decHints s1_P 5 [0x10243]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 4485090715960753726
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32]
def s3_QM : List Nat := [1,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1:=[[w2,w123],[w216,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2:=[[w13,w2,w1],[w16,w2,w1],[w2,w29,w1],[w2,w1,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [1]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [786]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 10995706271387654296
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,16,128]
def s4_QM : List Nat := [1,2,4,32,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1:=[[w354,w0],[w40,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2:=[[w26,w0,w2],[w62,w0,w2],[w0,w2,w125],[w0,w2,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [786]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 3182967604875373612
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32]
def s5_QM : List Nat := [1,2,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1:=[[w2,w221],[w218,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2:=[[w16,w2,w1],[w62,w2,w1],[w10,w2,w1],[w2,w29,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [1]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [0x1203]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 16782920098433788136
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,64,128]
def s6_QM : List Nat := [1,2,4,16]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 2170205185142300190
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16]
def s7_QM : List Nat := [1,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4]]
def s7_d_1:=[[w29,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2:=[[w16,w2,w1],[w32,w0,w1],[w0,w29,w1],[w2,w29,w1],[w29,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 2 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 5 = s7_d_2.length := rfl
def s7_d_3:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 5 [0x10432]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 12442509728149187756
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,128]
def s8_QM : List Nat := [1,2,16,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 13599952493558414524
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,16,32,128]
def s9_QM : List Nat := [1,2,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1:=[[w158,w1],[w261,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2:=[[w32,w2,w1],[w62,w2,w1],[w15,w2,w1],[w10,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [1]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [0x1302]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 9114861777597660798
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32,64]
def s10_QM : List Nat := [1,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 3 6 2 4 1365 4095 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,3,6,1,2,4,5,7,8,9,10,11,12,13,14]]
def s10_d_2:=[[w15,w29,w1],[w164,w2,w1],[w262,w0,w1],[w10,w2,w125],[w51,w2,w1],[w0,w69,w2],[w0,w17,w19],[w0,w145,w1],[w0,w2,w47],[w0,w2,w123],[w0,w2,w108],[w0,w216,w1],[w0,w218,w1],[w417,w2,w1],[w271,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 15 = s10_d_2.length := rfl
def s10_d_3:=[[w13,w0,w2,w1],[w22,w0,w2,w1],[w16,w0,w2,w1],[w26,w0,w2,w1],[w32,w0,w2,w1],[w62,w0,w2,w1],[w15,w0,w2,w1],[w10,w0,w2,w1],[w0,w17,w2,w1],[w0,w2,w29,w1],[w0,w2,w1,w125],[w0,w2,w1,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 15) (nx := s10_x_2) (decHints s10_P 18 [0x41b6a33b8952b70b,0x210210]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 12 = s10_d_3.length := rfl
def s10_d_4:=[[w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 12) (nx := s10_x_3) (decHints s10_P 12 [0x130b860a75492]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 1921377508921055914
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,7,9,11,12],[0,2,4,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,128,512,2048,4096]
def s11_QM : List Nat := [1,4,16,64,256,1024,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x8e0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 2228752873664945902
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096]
def s12_QM : List Nat := [1,16,256,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x7e0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 7692265538206067392
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[3,2,1],false) := mkSlice (w := 1) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[3,2,1],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[6,7,9,11,13,14],[0,1,2,3,4,5,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [64,128,512,2048,8192,16384]
def s13_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x7e0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 12388465707974437868
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(3689348814741910323,3,[0,3,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,6,7,8,9,11,13,15],[0,1,4,10,12,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,64,128,256,512,2048,8192,32768]
def s14_QM : List Nat := [1,2,16,1024,4096,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def s14_d_3:=[[w40,w2,w19,w3],[w0,w19,w3,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4:=[[w28,w0,w2,w1,w3],[w0,w2,w1,w3,w307],[w0,w2,w19,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 9 [0x231154243]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := rfl
def s14_d_5:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 3) (nx := s14_x_4) (decHints s14_P 13 [0x1e152320e16119e0]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 12310777428973234904
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,64,128,512,2048,8192,32768]
def s15_QM : List Nat := [1,2,4,32,256,1024,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x5e0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 4534068109244120812
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false),(6148914691236517205,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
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
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[]),(4,[]),(0,[(0,1,2)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(4,[(2,0,1)]),(3,[(2,0,1),(1,3,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5,6,7,9,10,11,12,13],[0,1,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32,64,128,512,1024,2048,4096,8192]
def s16_QM : List Nat := [1,2,16,256,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 10 10 63 10 6 64 18300341342965825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3,4,5,12,6,10,11,13,14,7,8,9,15],[16,17]]
def s16_d_3:=[[w2,w1,w467,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [59]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
def s16_d_4:=[[w25,w2,w6,w1,w3],[w16,w2,w6,w1,w3],[w73,w0,w2,w1,w3],[w26,w0,w2,w6,w3],[w28,w0,w2,w6,w1],[w0,w144,w2,w1,w3],[w0,w2,w217,w1,w3],[w0,w2,w1,w78,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 1) (nx := s16_x_3) (decHints s16_P 13 [0x213040217281b1]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 8 = s16_d_4.length := rfl
def s16_d_5:=[[w16,w2,w1,w3],[w26,w0,w2,w1,w3],[w28,w0,w2,w1,w3],[w0,w2,w6,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 8) (nx := s16_x_4) (decHints s16_P 73 [0x1272b795e05e2010,0x30e05b4460e0321,0xe04b3360421123a0,0x28215129540b0042,0x40b4a3606b045351,0x343e3]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 4 = s16_d_5.length := rfl
def s16_d_6:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 4) (nx := s16_x_5) (decHints s16_P 19 [0x4090305e1080e10,0x343a6]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 3080509149960743616
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[3,2,1],false) := mkSlice (w := 1) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[3,2,1],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [64,128,512,2048,8192]
def s17_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x4e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 12171163710188464360
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s18_B s6_B s6_L (by decide +kernel)
def s18_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,5,6,7,11,13,15],[0,1,2,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32,64,128,2048,8192,32768]
def s18_QM : List Nat := [1,2,4,16,256,512,1024,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [992]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 1925318218725464760
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[2,0,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[3,1,0],true),(71777214294589695,3,[0,2,1],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(4,[]),(3,[]),(1,[(0,1,2)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(2,[(3,1,2)]),(0,[(2,0,2)]),(1,[(2,1,2)]),(2,[(1,0,1)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,16,32,128,512,2048,4096]
def s19_QM : List Nat := [1,2,4,64,256,1024,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 12 12 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,3,2,5,4,6,12,13,14,17,8,15,16,18,19],[20,21,7,10,11,22,28,34,42,9,23,24,25,26,27,29],[30,31,32,33,35,36,37,38,39,40,41,43,44,45,46]]
def s19_d_3:=[[w63,w0,w85,w1],[w164,w9,w2,w1],[w266,w9,w2,w1],[w9,w406,w85,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [4]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 4 = s19_d_3.length := rfl
def s19_d_4:=[[w130,w26,w0,w2,w1],[w130,w0,w2,w1,w19],[w13,w26,w0,w2,w3],[w25,w0,w2,w1,w3],[w39,w26,w0,w2,w3],[w245,w0,w2,w1,w3],[w16,w26,w0,w1,w3],[w26,w10,w0,w2,w3],[w26,w9,w0,w2,w1],[w26,w0,w2,w6,w3],[w102,w9,w0,w1],[w158,w10,w0,w1,w3],[w63,w9,w0,w2,w1],[w63,w0,w2,w1,w3],[w207,w0,w2,w1,w3],[w164,w0,w2,w1,w3],[w10,w0,w2,w19,w3],[w10,w0,w146,w1,w3],[w76,w0,w2,w1,w3],[w266,w0,w2,w1,w3],[w9,w0,w2,w85,w1],[w9,w0,w2,w1,w124],[w9,w0,w2,w1,w19],[w9,w0,w85,w1],[w0,w144,w2,w1,w3],[w0,w2,w216,w1,w3],[w0,w2,w276,w1,w3],[w0,w2,w47,w1,w3],[w0,w2,w146,w1,w3],[w0,w2,w85,w1,w3],[w0,w2,w6,w19,w3],[w0,w2,w1,w78,w3],[w0,w276,w1,w3],[w0,w146,w1,w3],[w0,w85,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 4) (nx := s19_x_3) (decHints s19_P 62 [0xe4240b1480e06320,0x962033820076eb21,0x72427b20942010e4,0x9b66520b2041441b,0x9b2427b24]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 35 = s19_d_4.length := rfl
def s19_d_5:=[[w130,w0,w2,w1],[w13,w0,w2,w1,w3],[w39,w0,w2,w1,w3],[w16,w0,w2,w1,w3],[w26,w0,w2,w1,w3],[w28,w0,w2,w1,w3],[w10,w0,w2,w1,w3],[w9,w0,w2,w1],[w9,w0,w2,w1,w3],[w0,w2,w6,w1,w3],[w0,w2,w1,w19,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 35) (nx := s19_x_4) (decHints s19_P 228 [0x578b88b5e05e1010,0x2e0521120035bc30,0x3221dcc235c00295,0x30e122b51212113,0x32e032112dc55a0e,0x321120e353c00a3b,0xb30b335375b94b3b,0x3ac252112c0022b6,0xec4c305120e13121,0x50021120033fba2d,0x29c7c20104bbb0e0,0xb45e0400c28c2ab4,0x33223dfc23015b4c,0x120111e04001c252,0xd31201b02211221,0x621e1211216bdb23,0x50e38cb0506c5bb3,0x21125db3353]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 11 = s19_d_5.length := rfl
def s19_d_6:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 11) (nx := s19_x_5) (decHints s19_P 26 [0x104b5b0803b01b03,0x116ba1132b3ab307,9]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 551699372617238440
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (1085102592571150095,4,[3,1,0],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false),(1085102592571150095,4,[3,1,0],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,32,128,256,512,1024]
def s20_QM : List Nat := [1,2,4,16,64,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2]]
def s20_d_5:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 9 [0x1e24e1211be0]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 1848755856811235752
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s21_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (18374966859414961920,4,[2,1,0],true) := mkSlice (w := 8) s21_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,4,[2,3,0],false),(1085102592571150095,4,[0,1,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[2,1,0],true),(12297829382473034410,3,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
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
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(4,[]),(3,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(3,[(0,0,2)]),(3,[(3,0,2)]),(1,[(3,0,2)]),(1,[(3,1,2)]),(2,[(1,0,1)]),(2,[(3,1,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,5,7,8,11,12],[0,1,2,4,6,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,32,128,256,2048,4096]
def s21_QM : List Nat := [1,2,4,16,64,512,1024,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 13 13 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,3,2,1,4,13,14,16,5,6,15,17,18,19,7,8],[20,24,9,10,11,12,21,22,23,25,26,27,28]]
def s21_d_3:=[[w357,w0,w2,w3],[w0,w422,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 2 = s21_d_3.length := rfl
def s21_d_4:=[[w13,w16,w0,w2,w3],[w13,w28,w0,w2,w3],[w13,w9,w0,w2,w3],[w247,w0,w2,w1,w3],[w16,w28,w0,w1,w3],[w16,w10,w0,w2,w3],[w28,w10,w0,w2,w3],[w28,w9,w0,w2,w1],[w28,w0,w144,w2,w3],[w28,w0,w2,w289,w3],[w207,w0,w2,w1,w3],[w10,w9,w0,w2,w3],[w0,w2,w30,w1,w3],[w0,w2,w281,w1,w3],[w0,w2,w70,w1,w3],[w0,w2,w85,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 2) (nx := s21_x_3) (decHints s21_P 12 [0x200230610225]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 16 = s21_d_4.length := rfl
def s21_d_5:=[[w13,w0,w2,w3],[w16,w0,w2,w1,w3],[w28,w0,w2,w1,w3],[w56,w0,w2,w1,w3],[w10,w0,w2,w3],[w9,w0,w2,w1,w3],[w0,w2,w29,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 16) (nx := s21_x_4) (decHints s21_P 144 [0x914b1a15197e20e0,0xb44702203133694b,0xdb1170b351b3313e,0xb0e300bb0e2cb034,0x8b33433ab45b62b0,0x10e21031fb3114,0x87e020047b42e141,0x2b83b813b16b11b1,0xa6b110220371c344,0x3110e31335b41441,0x410c0221200139b1,1]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 7 = s21_d_5.length := rfl
def s21_d_6:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 7) (nx := s21_x_5) (decHints s21_P 26 [0x441b05220b0362b3,0x2020a34303207]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 139050760241283566
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64,128,256]
def s22_QM : List Nat := [1,16,512,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x8e0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 12159904539318724800
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s23_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s23_B s8_B s8_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[6,7,11,13,15],[0,1,2,3,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [64,128,2048,8192,32768]
def s23_QM : List Nat := [1,2,4,8,16,32,256,512,1024,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,3,4,2,7,8,5,6,9,10]]
def s23_d_2:=[[w67,w9,w1],[w46,w9,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 1) rfl rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 2 = s23_d_2.length := rfl
def s23_d_3:=[[w233,w9,w2,w1],[w234,w9,w2,w1],[w67,w0,w1,w3],[w46,w0,w2,w3],[w9,w12,w2,w1],[w9,w2,w6,w1],[w403,w2,w1,w3],[w405,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 2) (nx := s23_x_2) (decHints s23_P 4 [0x2332]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 8 = s23_d_3.length := rfl
def s23_d_4:=[[w233,w0,w2,w1,w3],[w234,w0,w2,w1,w3],[w9,w2,w1,w3],[w0,w17,w2,w1,w3],[w0,w12,w2,w1,w3],[w0,w2,w6,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 8) (nx := s23_x_3) (decHints s23_P 19 [0x84513625003902a0,0x716]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 6 = s23_d_4.length := rfl
def s23_d_5:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 6) (nx := s23_x_4) (decHints s23_P 17 [0x6121514181e076e0,0x434]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 10988950768865810560
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s24_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s24_B s4_B s4_L (by decide +kernel)
def s24_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(3,0,2)]),(0,[(3,1,2)]),(1,[(3,0,2)]),(1,[(3,1,2)]),(0,[(1,0,2)]),(0,[(1,1,2)]),(0,[(1,0,2),(3,1,3)]),(0,[(1,1,2),(3,0,3)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[7,11,12,15],[0,1,2,3,4,5,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [128,2048,4096,32768]
def s24_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,8192,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 10 10 4095 4 12 4096 68736258049 281474976710655 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2,3,59,12,4,5,10,52,63,72,20,43,76,13],[14,15,18,22,28,35,51,73,11,16,17,19,31,33,42,47],[48,53,65,66,80,21,25,29,34,44,45,49,50,56,62,64],[67,71,23,24,26,27,30,32,36,37,38,40,41,46,54,58],[60,69,74,77,79,81,94,108,39,55,57,61,68,70,75,78],[82,83,84,85,86,87,88,89,95,96,99,109,110,113,128,6],[7,8,9,90,91,92,93,97,98,100,101,102,103,104,105,106],[107,111,112,114,115,116,117,118,119,120,121,122,123,124,125,126],[127,129,130]]
def s24_d_2:=[[w239,w15,w3],[w244,w15,w1],[w15,w384,w3],[w15,w385,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 1) rfl rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 4 = s24_d_2.length := rfl
def s24_d_3:=[[w237,w15,w1,w3],[w239,w0,w2,w3],[w240,w15,w1,w3],[w244,w0,w2,w1],[w16,w46,w0,w3],[w16,w50,w0,w1],[w16,w0,w69,w3],[w16,w0,w53,w1],[w26,w15,w10,w3],[w26,w0,w30,w1],[w46,w15,w0,w3],[w353,w0,w1,w3],[w28,w15,w9,w1],[w28,w0,w47,w3],[w50,w15,w0,w1],[w32,w63,w2,w3],[w32,w80,w2,w1],[w32,w2,w47,w3],[w32,w2,w30,w1],[w62,w15,w17,w3],[w62,w53,w2,w1],[w63,w15,w2,w3],[w368,w2,w1,w3],[w56,w15,w12,w1],[w56,w69,w2,w3],[w80,w15,w2,w1],[w161,w15,w1,w3],[w161,w0,w1,w3],[w161,w2,w1,w3],[w161,w29,w1,w3],[w162,w0,w2,w3],[w163,w0,w2,w1],[w15,w0,w69,w3],[w15,w0,w53,w1],[w15,w2,w47,w3],[w15,w2,w30,w1],[w15,w221,w1,w3],[w15,w222,w1,w3],[w15,w146,w1,w3],[w15,w70,w1,w3],[w15,w284,w1,w3],[w15,w85,w1,w3],[w15,w29,w1,w3],[w10,w9,w2,w6],[w10,w53,w2,w1],[w400,w2,w1,w3],[w9,w69,w2,w3],[w0,w420,w2,w3],[w0,w69,w53,w2],[w0,w69,w2,w3],[w0,w69,w2,w230],[w0,w421,w2,w3],[w0,w423,w2,w1],[w0,w53,w2,w1],[w0,w53,w2,w108],[w0,w426,w2,w1],[w0,w17,w12,w6],[w0,w17,w30,w1],[w0,w433,w1,w3],[w0,w12,w47,w3],[w0,w2,w447,w3],[w0,w2,w47,w30],[w0,w2,w47,w3],[w0,w2,w47,w228],[w0,w2,w449,w3],[w0,w2,w450,w1],[w0,w2,w30,w1],[w0,w2,w30,w123],[w0,w2,w453,w1],[w0,w2,w123,w228],[w0,w2,w108,w230]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 4) (nx := s24_x_2) (decHints s24_P 10 [0x8db4b572f62fdb8,0]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 71 = s24_d_3.length := rfl
def s24_d_4:=[[w25,w0,w2,w1,w3],[w67,w0,w2,w1,w3],[w237,w0,w2,w1,w3],[w240,w0,w2,w1,w3],[w245,w0,w2,w1,w3],[w247,w0,w2,w1,w3],[w16,w26,w0,w1,w3],[w16,w28,w0,w1,w3],[w16,w32,w0,w1,w3],[w16,w32,w2,w1,w3],[w16,w15,w2,w1,w3],[w16,w0,w17,w1,w3],[w16,w0,w12,w1,w3],[w16,w0,w2,w47,w3],[w16,w0,w2,w30,w1],[w16,w0,w2,w1,w3],[w16,w0,w2,w1,w228],[w16,w0,w2,w123,w3],[w16,w0,w29,w1,w3],[w59,w0,w2,w1,w3],[w134,w0,w2,w1,w3],[w73,w0,w2,w1,w3],[w26,w28,w0,w1,w3],[w26,w15,w0,w1,w3],[w26,w10,w0,w2,w3],[w26,w0,w17,w2,w3],[w26,w0,w12,w1,w3],[w46,w0,w12,w2,w3],[w46,w0,w2,w1,w3],[w46,w0,w2,w3],[w28,w15,w0,w1,w3],[w28,w9,w0,w2,w1],[w28,w0,w17,w1,w3],[w28,w0,w12,w2,w1],[w50,w0,w17,w2,w1],[w50,w0,w2,w1],[w50,w0,w2,w1,w3],[w362,w0,w2,w1,w3],[w363,w0,w2,w1,w3],[w32,w62,w2,w1,w3],[w32,w56,w2,w1,w3],[w32,w15,w0,w1,w3],[w32,w10,w2,w1,w3],[w32,w9,w2,w1,w3],[w32,w0,w69,w2,w3],[w32,w0,w53,w2,w1],[w32,w0,w2,w1,w3],[w32,w0,w2,w1,w230],[w32,w0,w2,w108,w3],[w32,w2,w29,w1,w3],[w102,w0,w2,w1,w3],[w158,w0,w2,w1,w3],[w365,w0,w2,w1,w3],[w62,w56,w2,w1,w3],[w62,w15,w2,w1,w3],[w62,w10,w0,w2,w3],[w62,w9,w2,w1,w3],[w62,w0,w17,w2,w3],[w63,w9,w0,w2,w3],[w63,w0,w2,w1,w3],[w63,w0,w2,w3],[w56,w15,w2,w1,w3],[w56,w10,w2,w1,w3],[w56,w9,w0,w2,w1],[w56,w0,w12,w2,w1],[w80,w10,w0,w2,w1],[w80,w0,w2,w1],[w80,w0,w2,w1,w3],[w261,w0,w2,w1,w3],[w377,w0,w2,w1,w3],[w113,w0,w2,w1,w3],[w68,w0,w2,w1,w3],[w15,w10,w2,w1,w3],[w15,w9,w2,w1,w3],[w15,w0,w17,w1,w3],[w15,w0,w12,w1,w3],[w15,w0,w2,w1,w3],[w15,w0,w29,w1,w3],[w15,w2,w29,w1,w3],[w15,w29,w1,w3],[w207,w0,w2,w1,w3],[w382,w0,w2,w1,w3],[w164,w0,w2,w1,w3],[w262,w0,w2,w1,w3],[w18,w0,w2,w1,w3],[w10,w9,w2,w1,w3],[w10,w0,w2,w6,w3],[w10,w0,w2,w1,w495],[w392,w0,w2,w1,w3],[w9,w0,w2,w6,w1],[w9,w0,w2,w124,w3],[w0,w418,w2,w1,w3],[w0,w69,w2,w1,w3],[w0,w69,w2,w3],[w0,w271,w2,w1,w3],[w0,w53,w2,w1],[w0,w53,w2,w1,w3],[w0,w425,w2,w1,w3],[w0,w54,w2,w1,w3],[w0,w17,w12,w1,w3],[w0,w17,w2,w6,w3],[w0,w17,w2,w1,w498],[w0,w144,w2,w1,w3],[w0,w12,w2,w6,w1],[w0,w12,w2,w301,w3],[w0,w2,w217,w1,w3],[w0,w2,w47,w1,w3],[w0,w2,w47,w3],[w0,w2,w218,w1,w3],[w0,w2,w30,w1],[w0,w2,w30,w1,w3],[w0,w2,w281,w1,w3],[w0,w2,w221,w1,w3],[w0,w2,w222,w1,w3],[w0,w2,w146,w1,w3],[w0,w2,w70,w1,w3],[w0,w2,w284,w1,w3],[w0,w2,w85,w1,w3],[w0,w2,w29,w1,w3],[w0,w2,w1,w479,w3],[w0,w2,w1,w78,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 71) (nx := s24_x_3) (decHints s24_P 264 [0xc03b70f041f10b58,0x9badfdfbebed7d10,0xb160f6b5d0fcec90,0x6d80f1fc6dcb0ec5,0xf0b3bcb90f3b10b0,0xb83030b3b0980f90,0xb55b1b070707b747,0x146b8d130318b3a8,0xc90dc1bd0a01f07c,0xc0bc12d9d30f02b3,0x40f4d2b140f50f3,0x94d9c4a50f9ca14,0xcc0b6060cc82024a,0xc3b20212c5bc1c06,0xf010f19dab122,0x4c08b1cbb17bab5c,0xfded91b2c1d18dcc,0xc02650d820fd0fdd,0xc6266c002266c116,0xfb2b13d40dc2deb3,0x8c037a0f0f1bd30f,0xec7378c003378c11,0xfc131f0b07d60fad,0x20f3b021f10c5d9b,0x1ddb00d05c04c4b1,0xf042f1ac11f91bb1,0x52f1cde0]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_4 : 121 = s24_d_4.length := by decide +kernel
def s24_d_5:=[[w16,w0,w2,w1,w3],[w26,w0,w2,w1,w3],[w28,w0,w2,w1,w3],[w32,w0,w2,w1,w3],[w62,w0,w2,w1,w3],[w56,w0,w2,w1,w3],[w15,w0,w2,w1,w3],[w10,w0,w2,w1,w3],[w9,w0,w2,w1,w3],[w0,w17,w2,w1,w3],[w0,w12,w2,w1,w3],[w0,w2,w29,w1,w3],[w0,w2,w6,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 121) (nx := s24_x_4) (decHints s24_P 310 [0xe0ad5b32f9b91f1b,0xe19d6bb3fa3f7d0,0xc7b9b1bd3fe3f8d,0x2f523f5bfb8bebac,0xb2c93f111c0ab00a,0xb70cddd0e0ab0dce,0xf001c1182f4b53f6,0x3c110ffb00f12b73,0x1fbb32f431e12bcd,0xf03f30f0e040f4c9,0x43fe0f0e1f0f5c13,0xd6c0d90c7b4bb33f,0xd07cb2f5c3f4c001,0xc0e07c0d4df2f113,0x4bf3f5c116005da8,0xd6d1cbd2f003d92f,0xb21170f0e1cba0b1,0xf41f009c2dbbbc1,0xbc1fb1fa1f90f11a,0x71f6d61f4d51fbb1,0xb24f9c0000f81f2c,0xe1c2fb0f07c01f5,0xc0e0951f3b80f31f,0xf110e1fdc00bd1f7,0xe2fb0f50f6b54fa0,0xf1cb21f60f11f0e0,0xf1cb0e18cd1f6c61,0xf4cbd14f9c1f1f10,0xfc0f0ab005d0ac71,0xb0e0fc20fec0e163,0x44fa0f012f3c02fa,0xf1170f18b81f5ccc,0xbd0ffded0e083fc0,0x122f2b0e1dd02f12,0xc42d49bc1fb1fa1f,0x4b1134f50004f9bb,0xf1f0e1f3d864fb0f,0xf012f1cdb74fc0f1,0x13e01122]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 13 = s24_d_5.length := rfl
def s24_d_6:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 13) (nx := s24_x_5) (decHints s24_P 24 [0x17b5b00fb4b8aceb,0x8b5111bdb000c6b1,16]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 3073753647438899880
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s25_B s10_B s10_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,5,7,9,11,13],[0,1,2,4,6,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,32,128,512,2048,8192]
def s25_QM : List Nat := [1,2,4,16,64,256,1024,4096,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0xcfe0]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 3381129012182789868
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s26_B s10_B s10_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,5,6,7,9,10,11,13],[0,1,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,32,64,128,512,1024,2048,8192]
def s26_QM : List Nat := [1,2,16,256,4096,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x8fe0]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 863015447165537274
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s27_B s0_B s0_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,4,5,6,7,8,9,11],[0,2,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,16,32,64,128,256,512,2048]
def s27_QM : List Nat := [1,4,1024,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4:=[[w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x5e0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 139311344497127150
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,24,28),(3,16,24),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s28_B s11_B s11_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,24],[0,4,8,12,16,20,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,16777216]
def s28_QM : List Nat := [1,16,256,4096,65536,1048576,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_5:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [0xfe0]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 121030563521756328
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (3689348814741910323,7,[2,0,3,4],false) := mkSlice (w := 0) s29_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (1085102592571150095,7,[1,0,4,3],false) := mkSlice (w := 0) s29_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (6148914691236517205,6,[3,1,2,4],false) := mkSlice (w := 0) s29_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (18446462603027742720,6,[3,2,1,0],true) := mkSlice (w := 16) s29_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s29_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (18374966859414961920,5,[1,2,0,4],false) := mkSlice (w := 8) s29_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (1229782938247303441,4,[3,4,2],false) := mkSlice (w := 0) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (4919131752989213764,4,[3,2,4],false) := mkSlice (w := 2) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (361700864190383365,4,[4,3,1],false) := mkSlice (w := 0) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_12 : SliceProp true s29_R s29_T (3674993371882992384,4,[2,0,4],false) := mkSlice (w := 8) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_13 : SliceProp true s29_R s29_T (1080880403494997760,4,[1,0,4],false) := mkSlice (w := 8) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_14 : SliceProp true s29_R s29_T (71776119077928960,4,[2,1,0],true) := mkSlice (w := 16) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_15 : SliceProp true s29_R s29_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s29_B s2_B s2_L (by decide +kernel)
def s29_Z : List SliceD := [(3689348814741910323,7,[2,0,3,4],false),(1085102592571150095,7,[1,0,4,3],false),(6148914691236517205,6,[3,1,2,4],false),(18446462603027742720,6,[3,2,1,0],true),(14757395258967641292,5,[0,2,3,4],false),(71777214294589695,5,[0,1,4,2],false),(18374966859414961920,5,[1,2,0,4],false),(1229782938247303441,4,[3,4,2],false),(4919131752989213764,4,[3,2,4],false),(361700864190383365,4,[4,3,1],false),(6124988953138320640,4,[1,2,4],false),(14355442858917939,4,[0,2,4],false),(3674993371882992384,4,[2,0,4],false),(1080880403494997760,4,[1,0,4],false),(71776119077928960,4,[2,1,0],true),(3472328296227680304,3,[0,3,4],false)]
set_option maxHeartbeats 0 in
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_15
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(5,[]),(3,[]),(6,[]),(10,[]),(0,[]),(4,[]),(1,[]),(8,[]),(7,[]),(13,[]),(11,[]),(14,[]),(9,[]),(12,[]),(13,[(3,1,2)]),(1,[(3,1,2)]),(1,[(0,2,3)]),(1,[(0,2,3),(3,1,2)]),(15,[]),(1,[(0,3,2),(1,1,4)]),(1,[(3,1,3)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,5,7,10,11,12,13,14,15,16,18,19,21,23,24],[0,1,2,4,6,8,9,17,20,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,32,128,1024,2048,4096,8192,16384,32768,65536,262144,524288,2097152,8388608,16777216]
def s29_QM : List Nat := [1,2,4,16,64,256,512,131072,1048576,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 22 22 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[1,0,3,2,4,10,5,6,7,8,9,12,11,15,16,22],[17,18,23,24,25,13,19,20,26,14,21,27]]
def s29_d_5:=[[w90,w2,w1,w7,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 12 [0xb442b2b33112b2b,4]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 1 = s29_d_5.length := rfl
def s29_d_6:=[[w355,w0,w1,w3,w4],[w90,w0,w2,w1,w7,w3],[w90,w2,w1,w3,w127,w4],[w0,w2,w1,w7,w127,w4],[w0,w2,w1,w3,w496,w4],[w0,w2,w1,w3,w497,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 1) (nx := s29_x_5) (decHints s29_P 153 [0x41e71e20e75771e4,0xe21e51e21e41e21e,0xb224121216b6b331,0x6b6b444b0e410b10,0x33000b402b2b9933,0xb0b411442b2b1100,0x1014541b3430e44,0x5522554b0b0e40e,0x6554401012332202,0x1e210100e5858767,0x1bcb0b41e04cb41b,0x121010bb8bb87676,33]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 6 = s29_d_6.length := rfl
def s29_d_7:=[[w316,w0,w2,w1,w3,w4],[w56,w0,w2,w1,w3,w4],[w90,w0,w2,w1,w3,w4],[w0,w2,w1,w7,w3,w4],[w0,w2,w1,w3,w127,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 6) (nx := s29_x_6) (decHints s29_P 274 [0x60e270e210e24212,0xe40e00e380e250e2,0x2203e51e3400e205,0x33001e302201e30,0xe040e040e010130,0x40e030e00e140e04,0x91bafb9a4e108e1,0xb50b51e09a9a1e,0xab6a79796a13142e,0xb242400b8ab1e3b8,0x9a0e133e18bae100,0x40b1e3944a93ba3b,0xb41b41e37b2e30b4,0x1e0100c010545b41,0xb5b1b57b2e30e09b,0x1e33e06070e051b1,0x5b2e33e0805b0e0,0x2e1eb111e030032e,0x59a8b2e101106e15,0x272e26262022095a,0x52e28202209a9a4b,0x2db0e2029b00e12e,0x22323]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_x_7 := toC16 s29_d_7
theorem s29_n_7 : 5 = s29_d_7.length := rfl
def s29_d_8:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_8 : LevelN true s29_T 8 s29_d_8 := levelStep_fast (nl := 5) (nx := s29_x_7) (decHints s29_P 33 [0x317b1db181816161,0x32e86335e68668b1,0x4b339b83]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 9 := lowSearch s29_B s29_l_8 (by decide +kernel)

def s30_T : Nat := 1848913052614305952
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s30_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s30_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s30_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (3689348814741910323,5,[2,3,4,0],false) := mkSlice (w := 0) s30_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (9838263505978427528,5,[2,3,4],false) := mkSlice (w := 3) s30_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (3674993371882992384,4,[2,4,0],false) := mkSlice (w := 8) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (3689292520605548544,4,[2,3,0],false) := mkSlice (w := 16) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_14 : SliceProp true s30_R s30_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_15 : SliceProp true s30_R s30_T (18374686483949813760,4,[2,1,0],true) := mkSlice (w := 24) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_16 : SliceProp true s30_R s30_T (12249977906276641280,3,[1,2,4],false) := mkSlice (w := 9) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_17 : SliceProp true s30_R s30_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s30_B s2_B s2_L (by decide +kernel)
def s30_Z : List SliceD := [(1085102592571150095,7,[0,1,3,4],false),(18374966859414961920,7,[0,1,2,4],false),(18446462603027742720,7,[0,1,2,3],false),(12297829382473034410,6,[1,2,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(3689348814741910323,5,[2,3,4,0],false),(17361641481138401520,5,[0,1,3,4],false),(9838263505978427528,5,[2,3,4],false),(3472328296227680304,4,[0,3,4],false),(3674993371882992384,4,[2,4,0],false),(1080880403494997760,4,[0,1,4],false),(17294086455919964160,4,[0,1,4],false),(3689292520605548544,4,[2,3,0],false),(1085086035472220160,4,[0,1,3],false),(17361376567555522560,4,[0,1,3],false),(18374686483949813760,4,[2,1,0],true),(12249977906276641280,3,[1,2,4],false),(12297641735351828480,3,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_17
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(6,[]),(5,[]),(9,[]),(8,[]),(11,[]),(0,[]),(1,[]),(12,[]),(2,[]),(14,[]),(10,[]),(15,[]),(13,[]),(7,[(0,1,2)]),(16,[]),(17,[]),(1,[(0,0,3)]),(8,[(0,1,2)]),(2,[(0,0,3)]),(0,[(0,2,3)]),(7,[(2,1,2)]),(7,[(3,1,2)]),(0,[(0,0,3)]),(1,[(2,0,1)]),(0,[(0,0,2)]),(1,[(2,0,2)]),(2,[(2,0,1)]),(3,[(3,1,2)]),(2,[(2,0,2)]),(10,[(3,0,2)]),(0,[(0,0,3),(3,4,2)]),(7,[(3,0,1)]),(7,[(3,0,2)]),(0,[(0,0,2),(3,4,3)]),(1,[(0,0,2)]),(1,[(1,0,1)]),(15,[(3,0,2)]),(0,[(0,2,3),(0,0,3)]),(1,[(3,0,3)]),(2,[(0,0,2)]),(7,[(0,0,1)]),(7,[(0,0,2)]),(9,[(0,0,2)]),(0,[(0,0,2),(0,4,3)]),(2,[(1,0,1)]),(13,[(3,0,2)]),(0,[(1,0,1)]),(15,[(0,0,2)]),(0,[(0,2,3),(0,0,2)]),(1,[(3,1,3)]),(0,[(2,0,1)]),(2,[(3,0,3)]),(2,[(3,1,3)]),(12,[(0,0,2)]),(0,[(0,1,2)]),(0,[(0,1,3)]),(1,[(2,0,1),(3,4,3)]),(0,[(3,0,3)]),(10,[(3,1,2)]),(0,[(2,0,1),(3,4,2)]),(0,[(2,0,1),(3,4,3)]),(13,[(3,1,2)]),(0,[(0,2,3),(2,0,4)]),(2,[(2,0,1),(3,4,3)]),(0,[(0,0,3),(0,0,2)]),(0,[(3,0,1),(3,4,2)]),(0,[(3,0,1),(3,4,3)]),(1,[(0,0,3),(0,0,2)]),(0,[(3,0,2)]),(10,[(0,0,2)]),(0,[(0,0,3),(0,4,2)]),(1,[(1,0,1),(0,4,3)]),(7,[(1,0,1)]),(7,[(1,0,2)]),(2,[(1,0,1),(0,4,3)]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(3,1,2)]),(0,[(3,1,3)]),(7,[(1,1,2)]),(9,[(3,0,2)]),(0,[(0,1,2),(3,4,3)]),(0,[(0,1,3),(3,4,2)]),(0,[(0,2,3),(0,1,2)]),(0,[(0,2,3),(0,1,3)]),(1,[(2,0,2),(0,0,3)]),(2,[(0,0,3),(0,0,2)]),(3,[(3,1,2),(3,4,3)]),(3,[(3,1,3),(3,4,2)]),(7,[(1,1,2),(0,1,2)]),(0,[(0,2,3),(0,0,3),(0,0,2)]),(11,[(3,1,2)]),(15,[(3,0,1)]),(0,[(0,0,3),(0,4,1)]),(0,[(0,1,2),(2,0,4)]),(0,[(0,1,3),(2,0,4)]),(0,[(1,0,1),(0,4,2)]),(0,[(1,0,1),(0,4,3)]),(1,[(3,1,3),(0,0,3)]),(2,[(2,0,2),(0,0,3)]),(2,[(3,1,3),(0,0,3)]),(4,[(3,1,2),(3,4,3)]),(4,[(3,1,3),(3,4,2)]),(7,[(2,1,0),(3,3,2)]),(7,[(2,2,0),(3,3,1)]),(12,[(3,0,2)]),(14,[(3,1,2)]),(0,[(0,0,2),(0,4,1)]),(0,[(0,0,3),(3,4,1)]),(0,[(0,1,3),(0,1,2)]),(0,[(3,0,2),(0,0,3)]),(0,[(3,0,2),(0,4,3)]),(0,[(3,0,3),(0,0,2)]),(1,[(2,0,1),(0,4,3)]),(1,[(2,0,1),(3,1,3)]),(1,[(2,0,2),(3,1,3)]),(1,[(3,1,3),(0,0,2)]),(2,[(2,0,1),(3,1,3)]),(2,[(2,0,2),(3,1,3)]),(2,[(3,1,3),(0,0,2)]),(0,[(0,2,3),(0,1,3),(0,1,2)]),(0,[(0,0,2),(3,4,1)]),(0,[(0,1,2),(0,0,3)]),(0,[(0,1,2),(0,4,3)]),(0,[(0,2,3),(2,1,4)]),(0,[(0,2,3),(3,1,4)]),(0,[(2,0,1),(0,1,2)]),(0,[(2,0,1),(0,1,3)]),(0,[(3,0,2),(3,4,3)]),(0,[(3,0,3),(3,4,2)]),(0,[(3,1,2),(0,0,3)]),(1,[(0,0,3),(1,4,1)]),(2,[(0,0,3),(1,4,1)]),(2,[(0,0,3),(2,4,1)]),(0,[(0,0,2),(3,4,3),(0,0,3)]),(0,[(0,0,3),(3,4,2),(0,2,3)]),(0,[(0,2,3),(0,1,2),(0,0,3)]),(0,[(1,0,1),(0,4,2),(3,5,3)]),(0,[(1,0,1),(0,4,3),(3,5,2)]),(0,[(2,0,1),(0,1,2),(3,5,3)]),(0,[(2,0,1),(0,1,3),(3,5,2)]),(0,[(2,0,1),(3,4,2),(0,1,3)]),(0,[(2,0,1),(3,4,3),(0,1,2)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[7,11,13,15,19,21,23,24,27,28],[3,6,8,9,12,14,16,17,18,20,25,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [128,2048,8192,32768,524288,2097152,8388608,16777216,134217728,268435456]
def s30_QM : List Nat := [8,64,256,512,4096,16384,65536,131072,262144,1048576,33554432,67108864,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 144 144 32767 10 15 32768 (ofL [35185445863425,35185445863425,32769]) (ofL [1152921504606846975,1152921504606846975,1073741823]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,3,5,4,2,8,10,14,12,6,11,15,7,16,13],[9,17,18,33,19,21,22,20,23,32,28,31,24,25,42,41],[27,26,30,34,44,38,37,29,43,35,36,48,49,54,40,45],[39,50,57,68,52,53,63,218,55,56,60,64,66,59,61,62],[153,155,168,170,175,186,230,46,65,67,147,150,159,163,164,169],[178,188,195,196,199,220,226,228,235,47,51,58,72,145,146,148],[154,156,157,158,160,161,165,166,167,172,173,174,177,179,181,184],[185,194,210,211,214,222,225,227,241,242,243,245,75,88,89,151],[152,162,171,176,180,182,191,193,197,198,205,208,209,212,215,229],[233,237,240,244,250,73,74,144,149,187,189,190,192,200,201,203],[204,206,207,213,216,217,221,223,224,234,238,239,247,281,292,71],[76,80,81,82,83,84,85,86,87,90,91,183,202,219,231,236],[246,249,251,255,260,261,267,282,289,313,318,69,92,93,94,95],[96,99,100,101,102,103,104,105,112,232,248,253,256,257,258,262],[263,264,265,266,268,269,270,271,272,273,275,276,278,283,284,285],[286,287,293,294,314,315,316,319,320,321,332,335,350,353,356,366],[372,380,384,387,390,394,404,412,416,420,424]]
def s30_d_5:=[[w324,w0,w2,w1,w3,w4],[w97,w36,w0,w2,w1,w7],[w98,w23,w0,w2,w1,w7],[w13,w110,w2,w7,w3,w4],[w13,w356,w0,w2,w3,w4],[w13,w251,w0,w2,w7,w4],[w13,w252,w0,w2,w7,w3],[w13,w23,w0,w2,w93,w4],[w13,w36,w0,w2,w95,w3],[w13,w9,w0,w2,w82,w4],[w13,w9,w0,w2,w187,w4],[w13,w8,w0,w2,w82,w3],[w13,w8,w0,w2,w3,w187],[w22,w241,w0,w1,w3,w4],[w22,w242,w0,w1,w3,w4],[w22,w0,w147,w1,w3,w4],[w22,w0,w70,w1,w7,w4],[w22,w0,w86,w1,w7,w3],[w333,w0,w2,w1,w3,w4],[w39,w0,w2,w64,w1,w7],[w39,w0,w2,w86,w1,w7],[w24,w0,w2,w30,w1,w7],[w24,w0,w2,w70,w1,w7],[w83,w72,w0,w2,w1,w7],[w83,w0,w2,w219,w1,w4],[w83,w0,w2,w1,w7,w4],[w132,w0,w2,w117,w1,w4],[w132,w0,w2,w64,w1,w7],[w132,w0,w2,w1,w7,w4],[w72,w0,w12,w1,w7],[w109,w59,w0,w2,w1,w7],[w109,w0,w2,w220,w1,w3],[w109,w0,w2,w1,w7,w3],[w59,w0,w14,w1,w7],[w110,w20,w2,w1,w3,w4],[w110,w9,w2,w1,w7,w4],[w110,w8,w2,w1,w7,w3],[w133,w0,w2,w117,w1,w3],[w133,w0,w2,w30,w1,w7],[w133,w0,w2,w1,w7,w3],[w112,w76,w2,w1,w7,w4],[w112,w116,w2,w1,w3,w4],[w23,w36,w20,w0,w2,w1],[w23,w36,w0,w2,w1,w7],[w23,w114,w0,w2,w1,w7],[w23,w0,w2,w1,w150,w4],[w23,w0,w2,w1,w93,w4],[w36,w68,w0,w2,w1,w7],[w36,w0,w2,w1,w92,w3],[w36,w0,w2,w1,w95,w3],[w369,w0,w2,w1,w3,w4],[w159,w166,w0,w2,w1,w4],[w159,w0,w2,w1,w7,w4],[w370,w0,w2,w1,w3,w4],[w371,w0,w2,w1,w3,w4],[w138,w167,w0,w2,w1,w3],[w138,w51,w8,w2,w1,w3],[w138,w0,w2,w1,w7,w3],[w372,w0,w2,w1,w3,w4],[w373,w0,w2,w1,w3,w4],[w259,w9,w0,w2,w1,w4],[w260,w8,w0,w2,w1,w3],[w205,w20,w0,w2,w1,w4],[w205,w8,w0,w2,w1,w7],[w206,w20,w0,w2,w1,w3],[w206,w9,w0,w2,w1,w7],[w10,w9,w8,w2,w7],[w10,w0,w12,w14,w7],[w115,w9,w0,w2,w1,w7],[w76,w20,w2,w1,w7,w4],[w76,w8,w0,w2,w1,w7],[w116,w20,w2,w1,w3,w4],[w116,w9,w2,w1,w7,w4],[w116,w8,w2,w1,w7,w3],[w393,w0,w2,w1,w3,w4],[w394,w0,w2,w1,w3,w4],[w51,w8,w2,w1,w7,w3],[w51,w0,w459,w1,w3,w4],[w51,w0,w460,w1,w3,w4],[w398,w0,w2,w1,w3,w4],[w265,w2,w64,w1,w3,w4],[w20,w0,w12,w14,w1,w7],[w20,w0,w2,w1,w94,w4],[w20,w0,w2,w1,w96,w3],[w9,w0,w2,w1,w179,w4],[w9,w0,w2,w1,w82,w96],[w9,w0,w2,w1,w82,w4],[w9,w0,w2,w1,w96,w7],[w210,w0,w2,w1,w96,w3],[w8,w0,w2,w1,w179,w3],[w8,w0,w2,w1,w82,w94],[w8,w0,w2,w1,w82,w3],[w8,w0,w2,w1,w94,w7],[w0,w212,w2,w1,w94,w4],[w0,w412,w2,w1,w3,w4],[w0,w413,w2,w1,w3,w4],[w0,w414,w2,w1,w3,w4],[w0,w145,w2,w3,w187,w4],[w0,w12,w64,w1,w7],[w0,w12,w1,w45,w7],[w0,w14,w30,w1,w7],[w0,w14,w1,w181,w7],[w0,w2,w30,w118,w1,w4],[w0,w2,w64,w1,w122,w3],[w0,w2,w70,w1,w466,w3],[w0,w2,w81,w1,w7],[w0,w2,w285,w1,w7],[w0,w2,w86,w1,w465,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 266 [0x474077f90b97c4b0,0xb070330307701e13,0x600224b324b0b360,0x66008899332e2020,0x61e08899772e200,0xf0e12e7f0e918d32,0x22025266000e12e7,0x3d7f78d6020e0256,0x88370b4b0b0ef7f8,0x7b0e030b088074b0,0x87b970df7b970df8,0x74b0370b4b0b1e,0x62050767c332030b,0x6007c00c92828454,0x1132303320767077,0x8223300668822300,0x22883e20066883,0x6622002288786677,0xb22623b3b663b600,0x1b221b0e2336e7f3,0x66332e7f1b1e21b]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_5 : 108 = s30_d_5.length := by decide +kernel
def s30_d_6_0:=[[w79,w13,w0,w2,w1,w3,w4],[w79,w13,w0,w2,w3,w4],[w79,w22,w0,w2,w1,w3,w4],[w79,w10,w0,w2,w3,w4],[w189,w10,w0,w2,w3,w4],[w325,w20,w0,w2,w1,w3,w4],[w97,w36,w0,w2,w1,w3,w4],[w97,w20,w0,w2,w1,w3,w4],[w97,w9,w0,w2,w1,w7,w4],[w326,w210,w0,w2,w1,w3,w4],[w98,w23,w0,w2,w1,w3,w4],[w98,w20,w0,w2,w1,w3,w4],[w98,w8,w0,w2,w1,w7,w3],[w13,w49,w0,w2,w3,w4],[w13,w111,w0,w2,w3,w4],[w13,w251,w0,w2,w3,w4],[w13,w252,w0,w2,w3,w4],[w13,w23,w0,w2,w1,w3,w4],[w13,w23,w0,w2,w3,w4],[w13,w36,w0,w2,w1,w3,w4],[w13,w36,w0,w2,w3,w4],[w13,w115,w0,w2,w3,w4],[w13,w115,w2,w3,w4],[w13,w76,w0,w2,w3,w4],[w13,w76,w2,w3,w4],[w13,w51,w2,w3,w4],[w13,w20,w9,w0,w2,w3,w4],[w13,w20,w8,w0,w2,w3,w4],[w13,w20,w0,w2,w1,w3,w4],[w13,w20,w0,w2,w7,w3,w4],[w13,w20,w0,w2,w3,w4],[w13,w9,w0,w2,w1,w7,w4],[w13,w9,w0,w2,w93,w4],[w13,w9,w0,w2,w95,w3,w4],[w13,w9,w0,w2,w7,w4],[w13,w8,w0,w2,w1,w7,w3],[w13,w8,w0,w2,w93,w3,w4],[w13,w8,w0,w2,w95,w3],[w13,w8,w0,w2,w7,w3],[w13,w0,w145,w2,w7,w3,w4],[w13,w0,w77,w2,w7,w3,w4],[w13,w0,w12,w2,w7,w4],[w13,w0,w14,w2,w7,w3],[w13,w0,w2,w82,w7,w3,w4],[w13,w0,w2,w82,w3,w4],[w13,w0,w2,w94,w4],[w13,w0,w2,w96,w3],[w13,w0,w2,w3,w187,w4],[w328,w0,w212,w2,w1,w3,w4],[w22,w137,w0,w1,w7,w3,w4],[w22,w23,w0,w2,w1,w3,w4],[w22,w36,w0,w2,w1,w3,w4],[w22,w20,w0,w2,w1,w3,w4],[w22,w9,w0,w2,w1,w7,w4],[w22,w8,w0,w2,w1,w7,w3],[w22,w0,w53,w1,w4],[w22,w0,w141,w1,w3],[w22,w0,w70,w1,w3,w4],[w22,w0,w86,w1,w3,w4],[w22,w0,w29,w1,w7,w3,w4],[w334,w0,w2,w30,w1,w3,w4],[w335,w0,w2,w64,w1,w3,w4],[w336,w0,w2,w70,w1,w3,w4],[w337,w0,w2,w86,w1,w3,w4],[w193,w0,w2,w7,w3,w4],[w100,w137,w0,w2,w1,w3,w4],[w100,w112,w0,w2,w1,w3,w4],[w100,w20,w0,w2,w1,w3,w4],[w100,w9,w0,w2,w1,w7,w4],[w100,w8,w0,w2,w1,w7,w3],[w39,w16,w0,w2,w1,w7,w4],[w39,w137,w0,w2,w1,w7,w4],[w39,w112,w0,w2,w1,w7,w4],[w39,w20,w0,w2,w1,w7,w4],[w39,w8,w0,w2,w1,w7],[w39,w0,w2,w64,w1,w3,w4],[w39,w0,w2,w86,w1,w3,w4],[w39,w0,w2,w29,w1,w7,w4],[w24,w16,w0,w2,w1,w7,w3],[w24,w137,w0,w2,w1,w7,w3],[w24,w112,w0,w2,w1,w7,w3],[w24,w20,w0,w2,w1,w7,w3],[w24,w9,w0,w2,w1,w7],[w24,w0,w2,w30,w1,w3,w4],[w24,w0,w2,w70,w1,w3,w4],[w24,w0,w2,w29,w1,w7,w3],[w241,w0,w2,w1,w3,w4],[w242,w0,w2,w1,w3,w4],[w83,w72,w0,w2,w1,w3,w4],[w83,w9,w0,w2,w1,w3,w4],[w83,w0,w2,w1,w3,w4],[w132,w0,w2,w64,w1,w3,w4],[w132,w0,w2,w1,w3,w4],[w16,w49,w0,w1,w3,w4],[w16,w111,w0,w1,w3,w4],[w16,w0,w77,w1,w7,w3,w4],[w16,w0,w77,w1,w3,w4],[w16,w0,w12,w1,w7,w4],[w16,w0,w14,w1,w7,w3],[w16,w0,w2,w118,w1,w3,w4],[w16,w0,w2,w1,w122,w3,w4],[w72,w0,w12,w1,w3,w4],[w72,w0,w2,w219,w1,w3,w4],[w72,w0,w2,w1,w7,w3],[w109,w59,w0,w2,w1,w3,w4],[w109,w8,w0,w2,w1,w3,w4],[w109,w0,w2,w1,w3,w4],[w59,w0,w14,w1,w3,w4],[w59,w0,w2,w220,w1,w3,w4],[w59,w0,w2,w1,w7,w4],[w110,w0,w2,w1,w7,w3,w4],[w110,w0,w2,w1,w3,w4],[w133,w0,w2,w30,w1,w3,w4],[w133,w0,w2,w1,w3,w4],[w344,w0,w2,w1,w3,w4],[w345,w0,w2,w1,w3,w4],[w28,w0,w2,w118,w1,w4],[w28,w0,w1,w92,w3,w4],[w49,w10,w0,w2,w3,w4],[w49,w9,w0,w2,w1,w4],[w49,w0,w1,w19,w3,w4],[w37,w0,w2,w1,w122,w3],[w37,w0,w1,w150,w3,w4],[w111,w10,w0,w2,w3,w4],[w111,w8,w0,w2,w1,w3],[w111,w0,w1,w19,w3,w4],[w43,w20,w0,w2,w1,w3,w4],[w43,w8,w0,w2,w1,w7,w3],[w102,w20,w0,w2,w1,w3,w4],[w102,w9,w0,w2,w1,w7,w4],[w157,w20,w0,w2,w1,w3,w4],[w56,w0,w2,w118,w1,w4],[w23,w114,w0,w2,w1,w3,w4],[w23,w381,w0,w2,w1,w3,w4],[w23,w10,w0,w2,w3,w4],[w23,w20,w9,w0,w2,w1,w4],[w23,w20,w0,w2,w1,w7,w4],[w23,w20,w0,w2,w1,w4],[w23,w9,w0,w2,w1,w4],[w23,w8,w0,w2,w1,w7],[w23,w0,w2,w1,w475,w3,w4],[w90,w76,w2,w1,w3,w4],[w90,w0,w2,w1,w122,w3],[w36,w68,w0,w2,w1,w3,w4],[w36,w380,w0,w2,w1,w3,w4],[w36,w10,w0,w2,w3,w4],[w36,w20,w8,w0,w2,w1,w3],[w36,w20,w0,w2,w1,w7,w3],[w36,w20,w0,w2,w1,w3],[w36,w9,w0,w2,w1,w7],[w36,w8,w0,w2,w1,w3],[w36,w0,w2,w1,w476,w3,w4],[w159,w51,w0,w2,w1,w3,w4],[w159,w0,w2,w1,w3,w4],[w138,w51,w0,w2,w1,w3,w4],[w138,w0,w2,w1,w3,w4],[w259,w0,w2,w1,w3,w4],[w260,w0,w2,w1,w3,w4],[w205,w8,w0,w2,w1,w3,w4],[w206,w9,w0,w2,w1,w3,w4],[w379,w20,w0,w2,w1,w3,w4],[w68,w20,w0,w2,w1,w3,w4],[w68,w9,w0,w2,w1,w7,w4],[w114,w20,w0,w2,w1,w3,w4],[w114,w8,w0,w2,w1,w7,w3],[w388,w9,w0,w2,w1,w3,w4],[w10,w20,w9,w0,w2,w3,w4],[w10,w20,w8,w0,w2,w3,w4],[w10,w20,w0,w2,w7,w3,w4],[w10,w20,w0,w2,w3,w4],[w10,w9,w8,w2,w3,w4],[w10,w9,w0,w2,w7,w4],[w10,w8,w0,w2,w7,w3],[w10,w0,w77,w2,w7,w3,w4],[w10,w0,w77,w2,w3,w4],[w10,w0,w12,w14,w3,w4],[w10,w0,w12,w2,w7,w4],[w10,w0,w14,w2,w7,w3],[w115,w9,w0,w2,w1,w3,w4],[w115,w0,w2,w1,w7,w3],[w390,w8,w0,w2,w1,w3,w4],[w76,w8,w0,w2,w1,w3,w4],[w76,w8,w2,w1,w3,w4],[w76,w0,w2,w1,w7,w4],[w116,w0,w2,w1,w7,w3,w4],[w116,w0,w2,w1,w3,w4],[w166,w51,w0,w2,w1,w3,w4],[w166,w9,w0,w2,w1,w3,w4],[w166,w0,w2,w1,w3,w4],[w167,w51,w0,w2,w1,w3,w4],[w167,w8,w0,w2,w1,w3,w4],[w167,w0,w2,w1,w3,w4],[w51,w8,w2,w1,w3,w4],[w51,w0,w12,w1,w3,w4],[w51,w0,w14,w1,w3,w4],[w51,w0,w2,w1,w7,w3,w4],[w396,w0,w2,w1,w3,w4],[w397,w0,w2,w1,w3,w4],[w401,w0,w2,w1,w3,w4],[w265,w0,w2,w1,w3,w4],[w20,w0,w77,w2,w1,w3,w4],[w20,w0,w12,w2,w1,w7,w4],[w20,w0,w14,w2,w1,w7,w3],[w20,w0,w2,w1,w481,w3,w4],[w20,w0,w2,w1,w124,w3,w4],[w20,w0,w2,w1,w180,w3,w4],[w9,w8,w0,w2,w1,w7],[w9,w0,w424,w2,w1,w3,w4],[w9,w0,w77,w2,w1,w7,w4],[w9,w0,w14,w2,w1,w7],[w9,w0,w2,w1,w150,w4],[w9,w0,w2,w1,w92,w3,w4],[w9,w0,w2,w1,w93,w4],[w9,w0,w2,w1,w95,w3,w4],[w9,w0,w2,w1,w96,w3],[w9,w0,w2,w1,w96,w3,w4],[w9,w0,w2,w1,w480,w3,w4],[w9,w0,w2,w1,w124,w7,w4],[w404,w0,w2,w1,w3,w4],[w407,w0,w2,w1,w3,w4],[w8,w0,w169,w2,w1,w3,w4],[w8,w0,w77,w2,w1,w7,w3],[w8,w0,w12,w2,w1,w7],[w8,w0,w2,w1,w150,w3,w4],[w8,w0,w2,w1,w92,w3],[w8,w0,w2,w1,w93,w3,w4],[w8,w0,w2,w1,w94,w3,w4],[w8,w0,w2,w1,w94,w4],[w8,w0,w2,w1,w95,w3],[w8,w0,w2,w1,w477,w3,w4],[w8,w0,w2,w1,w180,w7,w3],[w0,w415,w2,w1,w3,w4],[w0,w416,w2,w1,w3,w4],[w0,w168,w53,w2,w1,w4],[w0,w168,w141,w2,w1,w3],[w0,w168,w2,w1,w7,w3,w4],[w0,w168,w2,w1,w3,w4],[w0,w53,w2,w1,w7,w4],[w0,w141,w2,w1,w7,w3],[w0,w77,w1,w19,w7,w3,w4],[w0,w12,w14,w1,w7],[w0,w12,w64,w1,w3,w4],[w0,w12,w1,w45,w3,w4],[w0,w12,w1,w19,w7,w4],[w0,w14,w30,w1,w3,w4],[w0,w14,w1,w181,w3,w4],[w0,w14,w1,w19,w7,w3],[w0,w2,w117,w30,w1,w3,w4],[w0,w2,w117,w64,w1,w3,w4],[w0,w2,w117,w1,w7,w3,w4],[w0,w2,w117,w1,w3,w4],[w0,w2,w219,w1,w3,w4],[w0,w2,w30,w1,w492,w3,w4],[w0,w2,w30,w1,w7,w4],[w0,w2,w220,w1,w3,w4],[w0,w2,w64,w1,w493,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_0 : LevelN true s30_T 6 s30_d_6_0 := levelStep_fast (nl := 108) (nx := s30_x_5) (decHints s30_P 4141 [0xbc1aa1bda11a1aa1,0x8bd3003700740048,0x501964f18bc8bc0e,0x7400480da1bda1a,0xdbd88bd0b0034b0,0xdf480d80dbd0dbd,0x44b000e48004a4d7,0x35fa848448440b00,0x8c97c4b9c1c3fb1f,0x1c3f98da10b122f3,0xf77338f9b0f90b0b,0xb1b1e9f94c7c0a22,0xb1f9a19132f30c90,0xe348f9d1f94b4b1,0xab1e4ab4414132f,0xab403300e4004ab0,0x414177f770df440e,0x4004bb00bb1e4bb4,0xdf440ebb0e40330,0xe4eb40101a60df47,0x42f4410010b002c1,0xd5f443ebeb477f77,0xb00db1e48b401013,0x4a60df3342f10014,0xb1701f4478b8b0e,0x10e0ca11a06f90b1,0x744fc7f3b0c3b10b,0x3b033083b4004700,0xca11ac4f9914b11e,0x79f1b8c1b14b10e8,0xb03304004300354f,0x4b104b00e11e1b81,0xa00a1e340041e171,0x11011331e71e31e4,0x5e41e71e31e4be10,0x1310b100b00e13e3,0x1e41e7300340041e,0xbe101101132e71e3,0xe3735e41e71e31e4,0xe71e342e06e18e01,0xbc71e31e042e0401,0x13b3b1bbc31b1b3b,0xc81b3b09ca11aa1a,0x48bc89ca1a1c7fb,0xb0f9231b1b3b3b40,0xc3311b1331d701e3,0x3307701010441e34,0xb77a170df350f0e0,0x2f81d1e350f54f71,0x1b07070881e350f5,0x8800880bc801b0e7,0xc303377d1f94b1e3,0x4f33b33af60df77a,0xe73c7713b17760f4,0xe07703301010441,0x760f62f8ac33760f,0x3b0e33b03030881e,0xd3f778800880bc80,0x1f7d5f342f4bc41,0x470df770df0f0f83,0x37b7b1e387b77f48,0xe77b07070333e83,0x33887b7b807b807b,0x3e8777b7b773387b,0x807b0e37b0303077,0x13bc77887b7b807b,0xa1e3bc3d9f0e3737,0xb0404760f350f0a0,0x10c11373e3777b37,0xe35e41e71e31e49e,0xe31e71e49e18c111,0x2e3d3f30d2e35e41,0x2f0a0a352f70e3bc,0xb0bc0404bc437b76,0x11e371e313177377,0xb293b13c65f9a313,0x1e4f1229f19f2650,0x91b146f105f5f93b,0xa150cd175f10516f,0x80e20600e2c1f922,0x60ac2026655f9a1f,0x2be01e50e01e53e0,0xe50e01e53e01e45e,0x22005e21e4be01,0xf82f11f00aa3e022,0xaa3e066006600292,0x1f0b6a2f0072f11f,0x4ca2e1f4a2f92f01,0x14f4ca30f13cafd1,0x13c78f12fa1b1f9f,0x808082e31310b33b,0x73e3778380404783,0xb120f40f2001203,0xb17cc0f53f0010b0,0xb4b0b135f8a00b10,0x6f80b0b770b96f84,0x7b21f76630b334ba,0x9943f30b20b36636,0xb39986f30b96b0b3,0x6693f2e70b3b75d0,0x7ac20e3227765b77,0xf60b10b1979977ac,0x31f0b10b121fa117,0x234b731f30b660b3,0xb60b31e27bb2f32,0xb39930b99b0b3993,0x2225f0e34b1b39d0,0x1d65b33663322b33,0x158f24b14b193993,0x4b3c2f4b14b1b2fa,0x560063c2f30b22,0x3e3b022083ba11a5,0xb3b12fb80df72fab,0x220a11a500520023,0xdf82fbb3e1b81b0,0xf70f0e21b1b14fa8,0xfa11a500522825d2,0x680dfabab0660270,0x200274f7d80f6022,0x220880fa11a5005,0x553b27d680df1eab,0x20eab005500ab244,0x51b62670df2d80df,0x60ebb551e0bb6445,0xf0996370df6c80df,0x4458552370df670d,0x9933682265254800,0xe60060e8e3f6866,0xf28229977281e27b,0x267b0e20020e885,0xb070a9f58f34b03,0x2244550599f17f7,0xe2f2f62550e061e,0x3e2d2f99332e270f,0x7b0e2f2f220020e8,0x6686503f90f0e626,0x690f0220a11a5005,0x4455056270dfbbbb,0x3f62005502006600,0xf99331e2690f6221,0xf620060e8221e603,0x41f8900227b66213,0xf23f851ff0f684f2,0x241145000e5294,0xe6221e485560062,0x56006a4f00f33f20,0xb833f0220a11a500,0x15500f270df1eb,0xb551e6200201101,0x2011010015526254,0x5660e44b5560061e,0x50e154334f34f226,0x340fa9f440f40f11,0x52240f1e4535440f,0x63c23c63c33c225,0xa97fdca225522440,0x7300e4004ab00ab,0x41eabdc40fdcab44,0x250e05dc870df4,0x9f40f40f55221e02,0xe240021eab289f8,0x52ab4ab4ab005524,0x4f24f2b60df24245,0x20f20f50e1511472,0x7544720f420f99f4,0xc74c55626220f445,0x6255420064c24c24,0x4bb00bba87f2da62,0xf2dbb1e40330400,0x2d570df441ebb2d2,0x55661e0600650e05,0xebb669f69f20f20f,0xbb55000e46440061,0x619f1e4556bb4bb4,0xab3b2082668988bb,0x38501b6080e28988,0x13c0f0e1334fa9f3,0x67f3c0f0e31ec0f1,0x7a3b3a3b5061f205,0xc073083b40044b00,0xbab0c3b0e0cab3b0,0xe92a0f3b1b9902e3,0xf0c0c9901e9e5f0,0x3b0093b0e090e3ba,0xb1b1b3b0c0c991e0,0x65b77665b62990e3,0x3b9932f3b3b61f99,0xca13b993b3b880df,0x7cfbfb0e10e790c0,0x99f1e76767c007fb,0x1e7c0e177c11724f,0x4f20567f0e77c0e7,0x40b003a1b731b50b,0xbb1b8c81b0330400,0x2e1bbb7c7c8c1b8c,0x5f0e92a0f1b3b990,0xba0f7c7c0e901e9e,0x22b33222b26990e1,0x1b9922f1b1bb4f99,0x1b0091b0e00e91b,0x1b3b1b1b7c7c991e,0x97ca10e1b780df1b,0x71feb20105298c8c,0xeb11305005100132,0xebc6f6663f271f00,0x16281f23eb22eb3,0x126f7691f8b60105,0xf008b11705005100,0x8b78b691f28f2263,0x51001636f678b66,0xb34b004b113050,0x51001356f34b0b0,0xb000b000b117050,0x6009207f4f70b70b,0x5f20096076f266f,0x5805f66f51f015f6,0xf9001c5005f90505,0xf905052b4f602815,0x202876f9005c5066,0xb0d7c0f56f31661f,0xb03b3b1b0d31b1b3,0x89c1a9ca8d0d81b3,0x3b3b400480d2e9c8,0xf03d0f7d0f881b1b,0xb1e0370b4b0b2ed0,0x3e03b333b001b771,0xd7ec8d8d73fd7f8d,0x4b0880b0b2e1d881,0xd80881b74b71b070,0xb88008873fd7f800,0x4b2eac88ac3ac0b0,0x30b33b0300b0884b,0x873f8d800d80883b,0xf870df04b4b88008,0xc70df0e4dc48570d,0x4ab0e4840804484a,0x4e60df4e60df04bb,0xe47400440b441e0,0xdcdc83f2ddc00443,0xa7f2d2d82da7f87b,0x72d0704b00b0b3e8,0x83f2d800d802d74b,0xc8dcb7f87b0b0b88,0xb04b4b3e8b7fdcd,0xdc80dc30b3dc030,0x12134b4b8883fdc8,0x34b223325f356f20,0xf1e34b22324b990e,0xf7137334b337b325,0xfb7f4f6016177cf4,0xdf667001616193f,0xe78d7fb8d8d1164,0x760b0b92730b2233,0x3f43f86f73730b66,0xa0b1e30b777b0e79,0x3f35f360b24b0b90,0x51130d1a6f96f5,0x7300300e100bd5,0xc2502277331e1bd7,0xe24ceb221371f24,0x271f3003552004c5,0x664c234c18f66cd,0x3c8b661791f63c65,0xda00a556003c50e6,0x3c673c691fd4f22c,0x26f0e6006016161,0xf056a1f060011060,0x42e066221e00e5b6,0xa3f0526650055064,0x5442e066221e00e5,0x3f99cd0b0e20020e,0x605a1f336f681f26,0x8b5005112f1f12,0x18b5560061e200e1,0xeb5005110e25661e,0xb551e6200200e100,0xf511266566221e1e,0xe100a5f540e0a5,0x771e1a5f76670220,0xb5f5113717137414,0x2300e100b5f540e0,0x331e1b5f440aa032,0x85331713341477,0x282869f89f51f858,0xf999d2828b3f995d,0x2b947f0b4ba19cb3,0x5b0776699262b5b,0xe80202b033229906,0x90e09908873ff7f0,0x41f828081b685060,0x5f21b226d023f866,0xe82826677282e29,0x90280202b0232299,0x101011524c52202,0x1f4c20e022034c66,0x1f3c16f61b66cd2c,0x10101b113443322c,0xf330e033034c770,0x170dfc4f7977a3b,0x34b9fb9f40e32b0f,0x38c324f8c777c311,0x76a345fb9f324f1e,0x338f2b0f8c77c3f9,0x331b7731d1b7a679,0x6200241145000e5,0x5005116525485560,0x7aa7322300e1009c,0x7131477331e19c44,0xf868083b28502091,0x63b66ad094f82284,0x86223328220e668f,0x67669988980df886,0x22cd0690680605b0,0x55f4c380dff5f23b,0x20101011563c51e6,0x55f3c60e066073c2,0xf60df06f30b33a6,0xc33b1f932a76d1f,0x9fc9f40e748f6d1f,0x734f0c330c71174c,0x7e6fc9f734f3e70c,0x33010103b117440e,0xd1f770e07700e73c,0xe3ac47f3b3a2397,0x1b0202774b5bac3b,0x7f0110300350053,0x573b0606221b66,0x1103b22f6fa00a5,0x52661e8228080866,0x7b2e210f4410f500,0x8087b60e28260e2,0xe0f50050e21e8268,0x61e27b60e26e0f44,0x9092262607b1e28,0x6a11a50056821e82,0x60e27b67b3e280e2,0xe2680801e8222b2,0x528260e206202023,0x7b6410f410f22050,0xe280801e8265b22,0x52861e2022020233,0x7b24e0f4e0f22050,0x2e29419fb60df026,0x883f7b2f2f2e213f,0x2b1e2899b3f87b7b,0x2200e25b02e273e2,0xb997b00e22b02e23,0x22446600663e07,0xe066e3f67d6f80df,0x3002244554400443,0x3668383833f3f6,0x233f3f6390e32266,0xf660044001e23e02,0xe02285f00f22e80d,0x7266004255001e23,0x200722878782204f,0xb6262204f279772e,0x80f7dbb233f00fa,0x53e805057d08fe2f,0xb33fab80fa11a050,0x11a050520e80505b,0xfda1fdbb008270fa,0xf00f200223e86220,0xe600f06060338285,0x22b2f00ffdfda4f0,0xa11a050560e80505,0x30f0d6f690fab008,0x6030fa1]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_1:=[[w0,w2,w64,w1,w7,w3],[w0,w2,w147,w70,w1,w3,w4],[w0,w2,w147,w86,w1,w3,w4],[w0,w2,w147,w1,w7,w3,w4],[w0,w2,w147,w1,w3,w4],[w0,w2,w70,w1,w7,w4],[w0,w2,w81,w1,w3,w4],[w0,w2,w285,w1,w3,w4],[w0,w2,w86,w1,w7,w3],[w0,w2,w29,w118,w1,w3,w4],[w0,w2,w29,w1,w122,w3,w4],[w0,w2,w1,w179,w7,w3,w4],[w0,w2,w1,w179,w3,w4],[w0,w2,w1,w468,w4],[w0,w2,w1,w472,w3],[w0,w2,w1,w82,w7,w3,w4],[w0,w2,w1,w82,w3,w4],[w0,w2,w1,w94,w4],[w0,w2,w1,w96,w3],[w0,w2,w1,w297,w7,w3,w4],[w0,w2,w1,w297,w3,w4],[w0,w2,w1,w298,w7,w4],[w0,w2,w1,w299,w7,w3],[w0,w2,w1,w300,w7,w3,w4],[w0,w2,w1,w300,w3,w4],[w0,w2,w1,w181,w7,w4],[w0,w2,w1,w45,w7,w3],[w0,w2,w469,w7,w3,w4],[w0,w2,w108,w7,w3,w4],[w0,w2,w474,w7,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_1 : LevelN true s30_T 6 s30_d_6_1 := levelStep_fast (nl := 108) (nx := s30_x_5) (decHints s30_P 629 [0x6e3f7d600223e822,0x74f0e27d02020338,0x3b0e621f7d30f30f,0x1b3b03b3b1b21b1b,0x805058809098812f,0x81b1b3b3ba11a11f,0x92f82288008822b8,0xe61b06060332200,0x6063b622c2f14f1b,0x67f3b0505653b3b0,0xf05500220a11a0e6,0x2021b26668f6480d,0x67f1b0505251b1b0,0x206600550a11a0e2,0x865b882295f580df,0x36600a2f82288008,0x12f3b0e23b020203,0x4f310b0304b6631f,0xf3324f70700b10b3,0xcd3e70df22626129,0x505655f2c1f0c5f0,0xe32029f303031e20,0xe197f11e5263e260,0x5e15e51e11e61e21,0x1e61e187f11e51e2,0x31e25e15e51e11e2,0xa0a3d9f337371bc3,0x37b05057d1f3b0f0,0x371e30bc3030377b,0x1e31e10c11e4373e,0x41e35e15e41e11e7,0xe11e31e71e18c11e,0x3833701e35e15e41,0x71e3131305050909,0x22780022b380e3,0xe30603033113378,0x2380065b0e380e36,0x202033110e38002,0x8083833703770e23,0xe371e3131305050,0x4f72002278003838,0xe306030331123720,0x223800783822360,0x2033112233f3f360,0x808383670e23020,0x1313783804047838,0x80830b373e371e3,0x213131e205056828,0x80830b263e260e3,0x1313783804047838,0x373e371e3]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6 : List (List Nat) := (s30_d_6_0 ++ s30_d_6_1)
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := (LevelN_append s30_l_6_0 s30_l_6_1)
def s30_x_6 := toC16 s30_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_6 : 286 = s30_d_6.length := by decide +kernel
def s30_d_7:=[[w79,w0,w2,w1,w3,w4],[w189,w0,w2,w1,w3,w4],[w235,w13,w0,w2,w3,w4],[w235,w0,w2,w1,w3,w4],[w97,w13,w0,w2,w3,w4],[w97,w9,w0,w2,w1,w3,w4],[w97,w0,w2,w1,w3,w4],[w98,w13,w0,w2,w3,w4],[w98,w8,w0,w2,w1,w3,w4],[w98,w0,w2,w1,w3,w4],[w13,w22,w0,w2,w3,w4],[w13,w39,w0,w2,w3,w4],[w13,w24,w0,w2,w3,w4],[w13,w9,w0,w2,w1,w3,w4],[w13,w9,w0,w2,w3,w4],[w13,w8,w0,w2,w1,w3,w4],[w13,w8,w0,w2,w3,w4],[w13,w0,w145,w2,w3,w4],[w13,w0,w12,w2,w3,w4],[w13,w0,w14,w2,w3,w4],[w13,w0,w2,w1,w7,w3,w4],[w13,w0,w2,w93,w3,w4],[w13,w0,w2,w95,w3,w4],[w13,w0,w2,w7,w3,w4],[w13,w0,w2,w3,w4],[w331,w0,w2,w1,w3,w4],[w156,w0,w2,w1,w3,w4],[w22,w28,w0,w1,w3,w4],[w22,w37,w0,w1,w3,w4],[w22,w32,w0,w1,w3,w4],[w22,w51,w0,w2,w1,w3,w4],[w22,w9,w0,w2,w1,w3,w4],[w22,w8,w0,w2,w1,w3,w4],[w22,w0,w12,w1,w3,w4],[w22,w0,w14,w1,w3,w4],[w22,w0,w2,w1,w7,w3,w4],[w22,w0,w29,w1,w3,w4],[w193,w0,w2,w1,w3,w4],[w193,w0,w2,w3,w4],[w100,w0,w2,w1,w7,w3,w4],[w100,w0,w2,w1,w3,w4],[w39,w16,w0,w2,w1,w3,w4],[w39,w37,w0,w2,w1,w3,w4],[w39,w90,w0,w2,w1,w3,w4],[w39,w8,w0,w2,w1,w3,w4],[w39,w0,w2,w29,w1,w3,w4],[w39,w0,w2,w1,w7,w4],[w24,w16,w0,w2,w1,w3,w4],[w24,w28,w0,w2,w1,w3,w4],[w24,w56,w0,w2,w1,w3,w4],[w24,w9,w0,w2,w1,w3,w4],[w24,w0,w2,w29,w1,w3,w4],[w24,w0,w2,w1,w7,w3],[w16,w0,w12,w1,w3,w4],[w16,w0,w14,w1,w3,w4],[w16,w0,w2,w1,w7,w3,w4],[w72,w0,w14,w2,w1,w3,w4],[w72,w0,w2,w1,w3,w4],[w59,w0,w12,w2,w1,w3,w4],[w59,w0,w2,w1,w3,w4],[w137,w0,w2,w1,w7,w3,w4],[w28,w0,w14,w1,w3,w4],[w49,w0,w2,w1,w3,w4],[w37,w0,w12,w1,w3,w4],[w111,w0,w2,w1,w3,w4],[w32,w0,w2,w1,w7,w3,w4],[w43,w8,w0,w2,w1,w3,w4],[w43,w0,w2,w1,w3,w4],[w102,w9,w0,w2,w1,w3,w4],[w102,w0,w2,w1,w3,w4],[w112,w0,w2,w1,w7,w3,w4],[w23,w8,w0,w2,w1,w3,w4],[w23,w0,w2,w1,w3,w4],[w36,w9,w0,w2,w1,w3,w4],[w36,w0,w2,w1,w3,w4],[w68,w9,w0,w2,w1,w3,w4],[w68,w0,w2,w1,w3,w4],[w114,w8,w0,w2,w1,w3,w4],[w114,w0,w2,w1,w3,w4],[w15,w0,w12,w1,w3,w4],[w15,w0,w14,w1,w3,w4],[w15,w0,w2,w1,w7,w3,w4],[w10,w9,w0,w2,w3,w4],[w10,w8,w0,w2,w3,w4],[w10,w0,w12,w2,w3,w4],[w10,w0,w14,w2,w3,w4],[w10,w0,w2,w7,w3,w4],[w115,w0,w2,w1,w3,w4],[w76,w0,w2,w1,w3,w4],[w51,w0,w2,w1,w3,w4],[w20,w9,w0,w2,w1,w3,w4],[w20,w8,w0,w2,w1,w3,w4],[w20,w0,w2,w1,w7,w3,w4],[w20,w0,w2,w1,w3,w4],[w9,w8,w0,w2,w1,w3,w4],[w9,w0,w14,w2,w1,w3,w4],[w9,w0,w2,w1,w124,w3,w4],[w9,w0,w2,w1,w7,w4],[w210,w0,w2,w1,w3,w4],[w8,w0,w12,w2,w1,w3,w4],[w8,w0,w2,w1,w180,w3,w4],[w8,w0,w2,w1,w7,w3],[w0,w212,w2,w1,w3,w4],[w0,w53,w2,w1,w3,w4],[w0,w53,w2,w1,w4],[w0,w141,w2,w1,w3],[w0,w141,w2,w1,w3,w4],[w0,w143,w2,w1,w3,w4],[w0,w429,w2,w1,w3,w4],[w0,w145,w2,w1,w3,w4],[w0,w77,w2,w1,w7,w3,w4],[w0,w77,w2,w1,w3,w4],[w0,w12,w14,w1,w3,w4],[w0,w12,w2,w1,w7,w4],[w0,w12,w1,w19,w3,w4],[w0,w215,w2,w1,w3,w4],[w0,w14,w2,w1,w7,w3],[w0,w14,w1,w19,w3,w4],[w0,w2,w437,w1,w3,w4],[w0,w2,w30,w1,w3,w4],[w0,w2,w64,w1,w3,w4],[w0,w2,w70,w1,w3,w4],[w0,w2,w86,w1,w3,w4],[w0,w2,w29,w1,w7,w3,w4],[w0,w2,w118,w1,w3,w4],[w0,w2,w1,w122,w3,w4],[w0,w2,w1,w123,w3,w4],[w0,w2,w1,w150,w3,w4],[w0,w2,w1,w289,w3,w4],[w0,w2,w1,w92,w3,w4],[w0,w2,w1,w223,w3,w4],[w0,w2,w1,w108,w3,w4],[w0,w2,w1,w93,w3,w4],[w0,w2,w1,w295,w3,w4],[w0,w2,w1,w95,w3,w4],[w0,w2,w1,w296,w3,w4],[w0,w2,w1,w298,w3,w4],[w0,w2,w1,w124,w3,w4],[w0,w2,w1,w299,w3,w4],[w0,w2,w1,w180,w3,w4],[w0,w2,w1,w125,w7,w3,w4],[w0,w2,w1,w181,w3,w4],[w0,w2,w1,w301,w3,w4],[w0,w2,w1,w45,w3,w4],[w0,w2,w1,w66,w3,w4],[w0,w2,w1,w19,w7,w3,w4],[w0,w2,w1,w3,w499,w4],[w0,w2,w108,w3,w4],[w0,w2,w295,w3,w4],[w0,w2,w296,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 286) (nx := s30_x_6) (decHints s30_P 7546 [0x19a9590909596b99,0x9295b9090969a919,0xf8f0fbd1e82b9090,0x832f8bd9e9822fc5,0x61df50500e502fe9,0x50500e5451513e5a,0x2f41e52b50500e52,0xe526e51e61e21e44,0x11e01e21e41e262,0xe130e130e101041f,0xe06e14e01070e170,0x101e31e042e04c,0x60e120e120e11e01,0xe052e0509fe060e1,0x70fd2f2e11e25e11,0xc71e1311410100e1,0x33e12c1106f71e1c,0x35e41e71e31e45e1,0x20020b0b3a0b2e37,0x1df339b9333cf1e3,0x34ebeb433661df76,0x7744f3fb2c31b113,0xf33eb3fb1e32c01f,0x1510100e10b11354,0x1df71e15b61e132e,0xe71e31e12c11e42a,0x732e131e15e41e11,0xe1c2fb2f2e11e3,0x5f31e16c31e14101,0x41e177e1db11711f,0xb73e35e41e71e31e,0xb91e760064b4b7a4,0xf77371df271df776,0x3b117748b8b4775c,0xdb78b52f3360fdb7,0x11762f778b78b3e7,0x2b24e1510100e14b,0x11e47111a1df31e1,0xe41e11e71e33e1db,0x5e019e03e3175e15,0xe101041f015e06e1,0xe070e170e130e130,0xe11e31e042e04c,0x9e124e1a1101e101,0x100e170fd2f11010,0xe470e170e1311410,0x11e3735e41e71e31,0x68e1a1101e10100e,0xe1c2fb2f110105e1,0x1130e130e1410100,0x3e35e41e71e31e4a,0x3a0b3121a2b3131,0x3933cf3322b2334e,0x113a32c2e03561df,0x1f77e2f00a31b113,0xc1e34e032e02c302,0x13a1b13390f32c32,0xf336c332e02c0a2c,0xf9e03013f379f384,0x1f1b779f71b03f80,0x6c351f6cde035e03,0x4ba161a5ba1716c3,0x171df7973e04b07a,0xb2e075cf7765b677,0xe2faa3b117117aad,0x72e0db70e0a2f33,0x17723f2e7db7db4e,0xf72e0db0adb17a3b,0x33f77cc7794f7c7,0xc7f33b03f74f6e07,0xfcc9e07ce064f3b3,0xe012e040cccc77a4,0x105fe0414141412,0xe470e411f0e430e4,0x4037308f5e092f0,0x7e41e0404410e414,0xe470e41e0405fe0,0x6c1e040e041e082f,0xe4140406c36c353f,0x5fe07e41e0404410,0x1e072f0e430e4040,0xcc77a0fcc0045e04,0x931313323820b3cc,0x733dcff91df31319,0x3cb70e361e32b232,0x90f0c5f0e2f383cb,0x7b0404833cb723f3,0x1acb3131acb377b3,0x370e3770e370e313,0x14109f0e373e370e,0x4313131133110e34,0x4f300e303a344c4c,0x403444c7794f1e38,0xe14c474344344034,0x77373e370e361f30,0x1131310e7414102f,0x707a743c3c471177,0xe733f73c3313f07a,0x443c434074407441,0xe1771e361f77447,0x8f3830ecb337337,0x361fe5f13b4fbc13,0x2f1e873370e37337,0xf6c0822fbc0803ff,0xcc77a4fcc86c3351,0x3f6c084bc08443f8,0x8cc77a0fcc86c335,0xa033776c72e30e7,0xc02fe0717131312e,0x551df10100e13736,0x1e15b61e122e1511,0x21e1dd11e5e91df6,0x25e166e51e11e61e,0x451df10100e11e26,0x1df21e12b24e1511,0xe21e1ed11e5611d9,0xe11e522e51e11e61,0x52252257e0203e25,0xe050028e0a8f2522,0x1e243431e2de022,0x56658af252657e06,0xde050062e0a8e066,0x500262646464227,0x47e05e51e057e0a,0xbe026f64e091f24e,0x1010e01e21e41e2,0x1616121211e011e,0xe01e61e25e05053e,0x5050e0106110e051,0x2121771df1b21210,0x20e021e0fbfb41df,0xf292261df0e22b0e,0x31135023e02361d,0x2023e071f6681f0,0x61612d4f021e020e,0xe41df6161871df3b,0xe06051df062e00cf,0xe65b0e6f61df6960,0x11a5063e06071df0,0xdb72e063f2281fa,0x4f1e06060e06061e,0xa1e5151df500556e,0x566e520e50e01e5,0x602020440dd40050,0xe262e50e044e5060,0xdf500551e2621e41,0x2e50e01e5a1e5251,0xed4005002e560e52,0x44e5060602020440,0x4e21e41e20e022e5,0x9212130e2351df28,0x622ccfb91df21219,0x46f60e261e22b0e2,0x2d4f032f081f3cb2,0x4f05052530e26e4f,0xcb3131363e26220c,0xf4e0263e260e321a,0xfe0656525251e0f1,0x18f2e036f3e0aa01,0xf464e1f422e1f1e0,0xe120e101fe026246,0x112fe070e160e130,0x31170e170e130e13,0xfe0717131317e01e,0x841df38337305f02,0x734b33a0b0e32382,0x25f73f9983f3cb0b,0x7b37b15f494786f3,0x73e371e399313137,0xe1941df10100e13,0x11e471132e151010,0xe41e11e71e31e1cb,0x10beb40011e35e15,0x225005eb00400414,0x144fb2285f4641c4,0x228f77eb1c221c41,0x424eb41c44eb24fb,0x41416640011c93f2,0x250040654eb00400,0xeb7af74466444b42,0x22eb411447ebfbfb,0xe47eb4ebeb4226d,0x70017724244272eb,0x70e0770071710bfb,0x774b0e760064bffb,0xfbeb2775bf7765b6,0x5d22fbaafb0e17a2,0x3e7fb7702f7fb7fb,0xf71710b3b7171779,0x41df70e0770b441d,0x74b0e76006641df5,0xba11a2ebeb20e766,0x2e7db7db7fb6b226,0x77cd76b90e7eb7fb,0x10041415005fb004,0xf464fc4220bfb400,0xb44fb0e2fb24a91d,0x22fc41141a4fb44f,0xb6f2424fb77a1ffb,0x3763741df73773fc,0x763a5ba732b2b367,0xb6f7b77635b6773a,0x9a6f7733cb77b93f,0x97b7332e7cd796f9,0x9a773a2e77b735f9,0x4b8b40012e373373,0x450058b004004141,0x448b445c4f3f220e,0x5c665cc3f338b411,0xe45c48b448b448b4,0x1212240015ca3f60,0x500402548b004004,0x8b0b498f340e21e4,0xad668b0e4114431e,0xe430e438b48b8b4,0x4b8b30013360e48b,0x320028b003003131,0x330b3faf3322b21e,0xba38b0e13348b8b4,0x3e38b38b9d668b38,0xf31314b1b3131339,0x2241df0034b531d,0x8b4330b33220e320,0x9b669b38b311348b,0xb390e38b38b1e32c,0x150058b00433b1f9,0xe44b8b400100414,0xe48b443c4991df22,0x141a48b448b448b0,0x48b664d8b33c1f41,0x341df2e34d45f60e,0xe323a2b3e320e323,0xa3f45f7b33232b22,0xd6f99b3f1e3cb37b,0xb3c6f997b5e3b1f3,0xfc2e035b5e397e37,0x181df5e022e0400,0x675f50e0454502fe,0x4f70df4221cf6f65,0xd2e01c262d3f1c46,0x600481df5e04004,0xf25275f5454505fe,0x45c422080df0e065,0x880e25c62e3f5c46,0x80909980800b330b,0xc822b288acf981df,0xf5c865b688d81df1,0xe80800e82882091d,0x1c60805075f07f51,0xf1f82e3f5c286d3f,0x6a3f5c93f1c4f1f4,0x5051e05261c60e26,0xe0552e01e21e42e0,0x254545050642e053,0x5022050e0551e025,0xfa59f1414a59f6e0,0xb81df58f1e2e6fe9,0x4f6e05c3e0402fe0,0xc4645c42259f7e00,0x5051e0525c6217f5,0x5501e61e01e42e0,0xe0454505021e053e,0x260505005065650,0xa49f1414a49f6e05,0xf0df1e695ff9f5e0,0x1fe01cae0e81dfc,0x6449f4221c1e078f,0x991e81c2620af1c4,0x2cb0b83ba1df380b,0x980902e80e20e652,0x2669920902c4f898,0x935f915f99e70df2,0x5e0266d60e266c6f,0x8fe020e052e02002,0xe02252252253250,0x2e6f4e2464ad1e2,0x12a2550202552202,0x22b0e2020e52212,0x444af97f565f0e25,0x66ad1e25af2ab72f,0x2552552256af25ab,0x464ad1e297f22525,0x3e040065e01e2ad2,0x46574504fe053e02,0x464226d6656650e0,0x60695f662626646,0x1414a65506065566,0xf0e61e5061e206a6,0xbb82f44b8f87f5f6,0xf451e69af6bb226d,0xd6556552525465aa,0x26d6466487f64226,0x22ca1df31e282266,0xdf2020992020cb0b,0xdf0e22b0e26cfb71,0xe71df6225b622d71,0x2868280800e82822,0x2410f410f1e20505,0x64e0263e267b67b,0x5e0c61df6964b676,0xb44d60df1e050606,0xd60df2e03b22baf3,0x6caf1e0660061e0,0x20e5451510e5056e,0xe053e0511fe020e5,0x2024e03e21e41e23,0x2f51df2925e00b23,0x1b44a70df1e05020,0x20023e01b66daf00,0xe5056e02eaf1e02,0x60e560e58e045151,0x41e27e0500506fe0,0x80b2882991e2621e,0x6b98cb0b83da1df3,0xe90900e86b989b98,0xd9f9898090898980,0x3e9d6f996f973f99,0xb60065b00621e95d,0x3b6003b6b3b4b774,0xc3bab3b0bf9905b6,0x927f6b3b3b52f3b0,0x92e3b0c0e3b6b93b,0xf3b6b6b0cab3b3b9,0xb3b03b09693b3b2b,0x5511df03b0ab53b5,0xf6ba0c13b13bfa3b,0xb03b2b92903b6b27,0x2f3b1bf0c3bab3ba,0xb6b99c8f6b3b64fa,0xab63fab0c3b993b3,0xc6bab999d6b996b,0x99d99d990c6b6b99,0x20022b0026996b0e,0x2b21b2001b0b330b,0x1bbb1b6bf996b1b0,0x37f9b1e1b01f1b8c,0x1e1b990e1b9b91b9,0xb1b7bf9b1b9b8cbb,0xb51b2b1b01b09291,0xdfa1b5021df01b0b,0x92901ba8c11b1721,0xb1bbb6b37f9b01b2,0x31f21f1bd8f8c1bb,0xb998bf9b1b991b1b,0x995dbb71fbb8c1b9,0x9b5d998c9b999bbb,0x99b995d99b9b998c,0xe00b232021c020e0,0x5022e02f21df2920,0xdf00c60df44c60df,0x20e021e06bf66131,0xe50500502231df0,0x60e560e50e045151,0x21e41e21e050bfe0,0x676065c060e01e26,0xe060e0e21df6964b,0x31df39f4439f5062,0x61e039f0e00bf223,0x500506431df0e060,0xe520e5451510e50,0x1e41e27e0508fe02,0x53e053e056e03e2,0xe01e5de056e050e,0x1e2621e41e262e5,0xe056e050053e056e,0x41e20e026e5de055,0x5250b230e284e21e,0xb0e2622080525090,0xe80e2860e261e22,0x2080505256828080,0xb2457f457f63e262,0xc1ba0b263e267b67,0x2c3e02c02c2ca0b2,0x2c0b2c0b0b2c0b0b,0xf631df9e00b02c0b,0xd8f1b4bd7f4b1be8,0xecbe09bf0e00b7e0,0x3ba4bec0bec0babf,0xb3e0db0dbdba4bdb,0xbdb4b4bdb4bdb4bd,0x731df6e04b0db4b4,0x1bf3b0b8d0b3be8f,0x3d9e04b5e09bf7e0,0xa40403d3d4b4bbbf,0xbdd2e0dd4a0bdddd,0xb05fe0dd0b2d2e0,0x2d4b44b2df8f41e0,0xe0cbf0e00b1e0b8f,0x40ec0bec0bdbfec1,0x2e0ed4a4bededa40,0xe01e4bed4bdc4bed,0xb40bdcf8f404b05f,0xb5e0cbf1e04afdc0,0x3d3d4b4bebf3d004,0xbcb0bcb80b6ccbcb,0xbcbcba0bcbcba0bc,0xb4b0bcb0b0bcb0b0,0xf831df1e8cb4b0bc,0xabfec08f0f0d08e8,0x4b4bbbf3d8ec0b0b,0xf0d08f8fd31df83d,0x8ec0b0bdbfec0842,0xe4b83d4b4bebf3d,0xb0b4b4bec4b2e0b,0xb4b5404b04b540e1,0x4b4b04b14b0e1004,0x7a4bc21df4b2323,0x14b4b48b8b4a4b07,0x241df4bc2f1b2f0e,0x144b4b774b4b8b33,0x13134b4748b43441,0x3341df4b14b74b17,0x400b00b540e134b7,0xb10b0e1000b0b5,0x670b0ba0b0303a0b,0xb4ebfb4d21df0b67,0xe0b70f1d2f0e10b0,0x41df541df0b0b330,0xb43441144bffb776,0x1710b30b13eb4740,0x100b373741df0b17,0xa41df8e0a0f1f6e0,0x921df821df1e2fbf,0xa21df1e60cfd41df,0xf3e041f1be0b21df,0xf2e0151df8e0051d,0xf161712131e0251d,0x20e9699262351d,0x8f6b711df0b330b2,0xaf88131df991b1bc,0xb889c44fc51df9cd,0x31df37f9b1b99b91,0x996b9b0e899880f6,0x3b4b774b60060e92,0xdf998bf9b221df3b,0xfd51df9cbaf88331,0x7f6b3b96b93b9c60,0x7f74f47f731df882,0x882996b6b0e89984,0x9811df0980b330b2,0xf831df5d9321df9d,0x51df96b99b83e9f2,0x9a51df9951df8998,0x9b3f9a6f983f999c,0x8085031df2e96b3e,0x1b51dfa9c5211df0,0x9b6b27f6ba9c1d5f,0x2f8e8f9c1e89b37f,0xc8996b8996b803fe,0x8999b8996b881f89,0xb1e99b999b6b996b,0x92926692b5b2b0e6,0x61b6b004b774b2e0,0xb2e098bf9b1b65b,0x6b3b22b23b6b0b33,0x91e09bfd0f2e0c8f,0x6b1cf9b6b2e091e0,0xf791df21b552026b,0xb2e0502552e6f255,0x7e09b669b004b444,0xe22b0e20b2320202,0xb2023e0220e05af0,0xb4a5f1b433222cf9,0xf31ba30b31132c31,0x202b31b1b77c51d,0x1e3a5f302021b0e3,0x61df393861df0220,0xaf886231df0e2b39,0x1d754f7961df1d6e,0x9b99b086905b099b,0xf1d1e87bf9b695b6,0xe9099b851f90f8ab,0x81d89b991cf9b080,0x9b08909061df8d4f,0xb25f991d89b992cf,0xe00e2bb1f9b99b99,0x1b150f11ba280dfd,0xb1b2b9296b9b0e0a,0x999b5d995d12fe09,0xb556069b0e99b99b,0x5695f668f691df63,0x26b0b440b2e05065,0x61e0b70df6e06b2,0xe65b0e6004b67606,0x6b1e060600609af0,0xb4b5f3b477664cf6,0x51dfa74b7117db73,0xb77db73b73b3b33d,0x63b0e7070605b75,0x97571df1e7b5f706,0xf0e5b7671df06607,0x1dfac2caf882431d,0x2b096bac362f367,0x6b292b26b96b0829,0x3f8acbbfac1e82bf,0x80e9096bac8a4f2,0xe4f8ac86b991cf6b,0x4cf6b08909d61df8,0xb96b86f99ac86b99,0xf14fe00e5bcd6b96,0xba3b116f13ba180d,0x6bee06b3b29296b6,0xb996b99d999d6b99,0x221212a216fe096,0x21e02260e26cf20e,0x6410f42e210f2ae0,0xfe02260e2d71df24,0x262971df24210f06,0x46410f2e091f1e0,0x2a71df644e0f06fe,0x22e0f2e026f1e062,0xf6a61414a616fe04,0xfae064e0661e26c,0xf6446644e0f6422e,0xf500e5226622e71d,0x44114b41e505301d,0x51e1050e11e61e2,0xa50500e520e520e5,0x1414121267e51e15,0x1e5053af500e53e2,0xe11e61e244110b4,0x5250500e5051e105,0x523e51e1560e560e,0x1e262141412121e,0x20e520e59e010bfe,0x27e012e060e560e5,0xef0df82e21414121,0x1df43fd31df07f22,0xd61df2061df89985,0x2ad220920b230e26,0x25259922f71df6d6,0x7b67b2494c70df2e,0x588f500e5263e26,0xe21e4f8f4575f1e5,0x5255451513e51e61,0xe21e41e28e545565,0x4f5055078f50551,0x60602020440cbf40,0xe00e543e52b1e50,0x1e523e543e560e5,0xe27cf6221e41e20e,0x2d3f0e6220af0e63,0x1df853f7b8dbfa7f,0xb2b21e64cf689995,0x66205b0626627622,0x8cf620e625b0e620,0xcf62206629062662,0x2e67b99a7f662267,0x44544508fe00e27b,0x50aaf454451e040,0x81df0021e02e4224,0x4fe032328cf31e02,0x22520e0a61616a61,0x226dae061e0662b6,0x217f1e262623e66d,0xf7b8ebfb7f2e3f2e,0x22cf2899a51df8a0,0xe200e202b02e236e,0xe2902e29cf3e22b1,0x99b7f2e27cf0e200,0x508fe02627b2e27b,0x6af2524504044544,0x81df02e4224051e0,0xe027629cf7065e05,0x2a21210e2ae0218f,0xad66ad1e20e03e25,0x1e0481df1dfe03e2,0xafd156f1c81dfafd,0xf600facf781df0e0,0xc22fd1c2af1af600,0xf1cc3ffd00ffd1c1,0xf17fe01c21c2d81d,0xf81dfa30f7e0181d,0xcf881dfa30f1f4f1,0xe048fd1f27d27da,0x630f5c28f7d7d30f,0x5c5c66091df0e5c6,0x160df8e036f18fe0,0xdf0e0a1b166f11ba,0xf1b614f61bbcf191,0x14f160dffc22fc38,0xfc2591dffcc1f14f,0xdf8e018f18fe0fc2,0xdfa3b176f13ba260,0xf3b212f23bbcf291,0x12f12f260df0e0b0,0x891df4d4d664da1f,0xe80e28284d4d66,0x2266050546f4e808,0xdf80b05f383cb0b8,0x8080998090bcf391,0x4d882b282591dffc,0xf4e1f85b686891df,0x26645f4db6ffc4e1,0xf3f991df426fc60e,0x3114b300e3034b34,0x403544b774bfaf4e,0x498f343344114035,0xa30e1231e1334b47,0x313113110e32b323,0x85fa91df41e34b31,0xe7070b0e7110b74,0x1145bf2e70b330b0,0x740b434075407544,0x1311a711a77af747,0xa72323a711711713,0x419fe037730b70e1,0x120e136e14e042e0,0x52251e31160e170e,0x2fbf23311e40df3,0x1df1e2261df200e2,0x55025521154c66f6,0x8af2522525525502,0x1311211201220132,0x63e260e2ccf21e13,0x75e1214e021bfe02,0x160e170e120e1211,0x11f40df756651e21,0x61df00e6060cf677,0x151e6071df63c223,0xf252650655065541,0x1a601a6655655a8,0xe2ccf61161161213,0x7fe02262260e1661,0x32e161131e18e041,0xe311a0e160e120e1,0x70e120e13125fe01,0x70e120e130e160e1,0x44c4c423231160e1,0xe303a0e31109f3,0x4c77171df1e33cf3,0x4344035403544114,0x3230301334c47434,0x1e1313110e311301,0xfe0373e360e3dcf3,0x70e170e130e13125,0x60e170e120e130e1,0x702f743c3c41e311,0x61df07a707a1e711,0x41141e75cf73c335,0x7443c43407540754,0x13017a70701a7744,0x23dcf7110e711713,0x3e03373370e17723,0x13119fe016e002f1,0x130e170e170e130e,0x1e311a0e170e120e,0x1131123113320fe0,0xe3ecf30e01313113,0x1e41e35a1df0e360,0xe300e1012b2e12c1,0xe400e10152e11e71,0x10120e106e131e15,0x73e01e3731160e17,0x31311a711a71bfe0,0x72323ecf71171171,0xe437736a1df70e07,0xe1015b15b4e1db11,0x10152e11e71e3100,0xe132e175e15e400e,0x83e301a0e100e120,0x327838080830b0e3,0x136c337838040482,0x30ecf3a1df2e313,0x2325a1df33030993,0x35b6336a1df7332b,0x581df1dfe0373e37,0x12113112211331e0,0x60e3fcf30e013131,0x544532329a1df0e3,0xe101651df2e1dd1,0x152e151766732230,0x1745445252500e10,0x120e102e172e131e,0x3232731160e1710,0x11a77e0281df17fe,0xf7116117131311a6,0xa1df70e0772323fc,0xf2e1ed154453763a,0x67322300e101751d,0x4500e10152e15176,0x72e131e145453252,0xa0e100e120e132e1,0x833830e823323301,0x530b323278380808,0x8cf36080504f71df,0x3131322729cf7233,0x993030fcf7a1df2e,0x32b2329a1df33030,0x23635b633aa1df73,0x31e1cb11e426330e,0xe700e101b61df11e,0xe101511e41e1411,0xe132e175e1311e40,0xe011a0e12b11e322,0xca1df161712130cf,0x171713130cfe0262,0x7fe002f3e03736c,0x373cc17171313]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_x_7 := toC16 s30_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_7 : 150 = s30_d_7.length := by decide +kernel
def s30_d_8:=[[w13,w0,w2,w1,w3,w4],[w13,w0,w2,w3,w4],[w22,w0,w2,w1,w3,w4],[w39,w0,w2,w1,w3,w4],[w24,w0,w2,w1,w3,w4],[w16,w0,w2,w1,w3,w4],[w28,w0,w2,w1,w3,w4],[w37,w0,w2,w1,w3,w4],[w32,w0,w2,w1,w3,w4],[w56,w0,w2,w1,w3,w4],[w90,w0,w2,w1,w3,w4],[w15,w0,w2,w1,w3,w4],[w10,w0,w2,w3,w4],[w9,w0,w2,w1,w3,w4],[w8,w0,w2,w1,w3,w4],[w0,w12,w2,w1,w3,w4],[w0,w14,w2,w1,w3,w4],[w0,w2,w29,w1,w3,w4],[w0,w2,w1,w125,w3,w4],[w0,w2,w1,w19,w3,w4],[w0,w2,w1,w7,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 150) (nx := s30_x_7) (decHints s30_P 1089 [0xe00af41e0f0f10ea,0x10bf32b12b301f10,0x1e01bf75b15b750f,0x11f03072fa1e01ea,0x4040052f100a4070,0x60f1a36c1a304040,0x7331f62f1aacc1aa,0xc42fa2f0032f0ea3,0xc2fcccc44fb2f6c6,0xcc092f06c082f1e0,0xf0cc021f06c064f0,0xf1e0f0f16ccc6cd2,0x241f10e0aa555f03,0x5b680f1caf22b12b,0x2f0094f00eaf65b1,0xf02090f052f10aaf,0x13f5a1e0a506084,0x3e2f05051f574f05,0x1f126223f1a1a121,0x441f1e9f0b0100b0,0xaa3a2b1cf0df4010,0xf4aaf75b15b743f1,0x2ba60f11aa453ff5,0x4114e5f7761f2b33,0x2b1a3a0f4742b434,0x32b306f2b1a10ea3,0x38f4b0104b50f12b,0xa5b178f4010480f1,0xea9af32b12b343f1,0x62f11aa4b4f71f40,0x1141e5bc4f3363fa,0x3135b45b416f4344,0xb381f5b0ea5b1aa1,0xe0a0e0baf6e035b5,0xe05b0e05af0e02b0,0xf2e0d4f08fe06af0,0xf53f1c1cf1f1e0e4,0x5c1c91fb4f5c5cf1,0x2b00a0e0dafbe01c,0x8fe04af0e05b0e0,0xb1e0f4f02b4e074f,0x6fadade40df2b222,0x211dfbe022b22b1,0x301df0e02b0e0a0e,0x6f00e2f08fe05b00,0xf6d6df40df5b7e07,0xe05b665b5b665ba0,0xe0aa1e0321dffaf7,0xe0f9f17f1e02b2b1,0xe068f95f1e05b5b1,0x22d40df6e0f2f07f,0x26215f464d40df4,0xaa1e037f511dfce,0xe058f0e05b0e02b0,0xd9d09f1e2bde02bd,0x711dfce01e2bc4f9,0xe02b0e0aa1e07bf,0xce002f3e05b00e3f,0xbe5f5d5d02f9e05b,0xe0f0f0e0a4e05e5,0xe0a3f0e02b0e0a1f,0x6f2e0c6f0afe05b0,0x46457f42257f1e0d,0xa0a0a70faa262b3f,0xc3f0ec0b1f1e07e,0x3d045f0ec0c1f03d,0x8f0e2bec3decb0f0,0xa2c86f25f1e0a1f2,0xa2c01fd5f27f75f,0x5b9b5b9b65fe6f0e,0x2f0b1f2c1e0cda6f,0xf6f000e2b0e082f7,0xb002b090f02c09b0,0x2c1e2b09b007f002,0x1e2bd3f2b63f9b9b,0x73f1e0a3fb6f0e5b,0xf54f2bf85fadb83f,0xb2b6b65fd1fadb50,0x3fdb4e096f35f2b6,0xf6fdb092f11f0dbc,0xf0db000e5b0e06b0,0x5b005b06b0f3f084,0xf2e5b61f6b6bdb00,0xf18f00a1f51e5b04,0xdd0d4f00c6f0e046,0x3f0202b064f40c1f,0x55bf4a52b2b5060f,0x55b688f50e0a441f,0x13f53af0505f65b,0x501af5002b52b0e,0xf2b464dd4222b76f,0x6f00a3f52b22b22a,0xe4f00d6f0e036f2,0x2007f021f4045fed,0xdf4a55b5b50605b0,0x2b288f5a480f5021,0x5a8f050e066f22b5,0xf4f0501af5051f,0x645b422ed005b55b,0xdfe025b6298f5b4,0x4f33f1e0aa8e094f,0xf0e02b0e07af0e0a,0xfcfce1f005b0e08a,0xb8f71f4d4de1ff5f,0xa12fe0a3e0fc4dfc,0x1df01a1a131370f0,0xe0c8f0e02b0e081,0xa0cfe03733bf005b,0xa2e0a8f2e03af5e0,0xe04bf01a1a13130,0xf005b0e06bf0e02b,0x5f91fb8fb3f373d8,0xbd2f31f3bfb0fcb1,0x93fc5f90965f48fc,0xb04f5b1e2bd3f2b0,0xdfcb23fd8fcb1e5,0xb056f22f90988fef,0xe5b98f5b1e2b2af2,0xf08fa9221df9acb1,0x81f2e5b06f2e2b43,0x2b2b5b6e2b5b2b]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
def s30_x_8 := toC16 s30_d_8
theorem s30_n_8 : 21 = s30_d_8.length := rfl
def s30_d_9:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_9 : LevelN true s30_T 9 s30_d_9 := levelStep_fast (nl := 21) (nx := s30_x_8) (decHints s30_P 42 [0x62fa54fd5fa2f60f,0xb2b72fa22fc5f64f,0xfa52f5b5b82f50f2,0x1f2b2b11fa32f21,0xfa2ba44f5b5b92f,0xb5b2b31f42fa5baf,2]) s30_cfg s30_l_8 s30_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 10 := lowSearch s30_B s30_l_9 (by decide +kernel)

def s31_T : Nat := 1921551051369658496
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,7,[1,4,3,2],false) := mkSlice (w := 1) s31_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (17361641481138401520,7,[0,1,3,4],false) := mkSlice (w := 4) s31_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s31_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (281470681808895,6,[0,2,3,1],false) := mkSlice (w := 0) s31_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s31_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s31_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (9838263505978427528,5,[2,3,4],false) := mkSlice (w := 3) s31_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (2459565876494606882,4,[4,3,2],false) := mkSlice (w := 1) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SliceProp true s31_R s31_T (3472328296227680304,4,[3,0,4],false) := mkSlice (w := 4) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SliceProp true s31_R s31_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_11 : SliceProp true s31_R s31_T (3674993371882992384,4,[2,0,4],false) := mkSlice (w := 8) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_12 : SliceProp true s31_R s31_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_13 : SliceProp true s31_R s31_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_14 : SliceProp true s31_R s31_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_15 : SliceProp true s31_R s31_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_16 : SliceProp true s31_R s31_T (17294086455919964160,3,[4,1,0],true) := mkSlice (w := 12) s31_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_17 : SliceProp true s31_R s31_T (264913582878960,3,[0,3,1],false) := mkSlice (w := 4) s31_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_18 : SliceProp true s31_R s31_T (280375465148160,3,[0,2,1],false) := mkSlice (w := 8) s31_B s8_B s8_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,7,[1,4,3,2],false),(17361641481138401520,7,[0,1,3,4],false),(18374966859414961920,7,[0,1,2,4],false),(281470681808895,6,[0,2,3,1],false),(3689348814741910323,5,[0,2,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(9838263505978427528,5,[2,3,4],false),(2459565876494606882,4,[4,3,2],false),(11574427654092267680,4,[1,3,4],false),(3472328296227680304,4,[3,0,4],false),(12249977906276641280,4,[1,2,4],false),(3674993371882992384,4,[2,0,4],false),(187647121205930,4,[1,2,3],false),(3689292520605548544,4,[0,2,3],false),(17361376567555522560,4,[0,1,3],false),(18374686483949813760,4,[0,1,2],false),(17294086455919964160,3,[4,1,0],true),(264913582878960,3,[0,3,1],false),(280375465148160,3,[0,2,1],false)]
set_option maxHeartbeats 0 in
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_18
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(4,[]),(3,[]),(5,[]),(7,[]),(9,[]),(8,[]),(14,[]),(0,[]),(10,[]),(1,[]),(11,[]),(2,[]),(13,[]),(15,[]),(12,[]),(6,[(0,0,1)]),(16,[]),(3,[(0,1,2)]),(0,[(0,2,3)]),(9,[(0,1,2)]),(17,[]),(18,[]),(7,[(0,1,2)]),(13,[(0,1,2)]),(11,[(0,1,2)]),(1,[(0,0,3)]),(2,[(0,0,3)]),(0,[(3,1,2)]),(0,[(3,1,3)]),(1,[(2,0,1)]),(1,[(0,0,2)]),(2,[(2,0,1)]),(3,[(0,0,3)]),(6,[(0,0,2)]),(6,[(0,1,2)]),(2,[(0,0,2)]),(1,[(0,2,3)]),(1,[(3,1,2)]),(2,[(0,2,3)]),(0,[(3,1,2),(0,2,3)]),(0,[(3,1,3),(0,2,3)]),(3,[(0,1,3)]),(3,[(0,2,3)]),(6,[(2,0,2)]),(6,[(2,1,2)]),(2,[(3,1,2)]),(1,[(2,0,3)]),(2,[(2,0,3)]),(6,[(2,0,1)]),(6,[(3,0,1)]),(0,[(2,0,1)]),(3,[(2,1,3)]),(3,[(2,2,3)]),(0,[(2,0,1),(0,2,3)]),(1,[(3,1,3)]),(0,[(0,3,2),(3,4,0)]),(0,[(3,1,3),(0,4,2)]),(1,[(0,0,3),(3,4,2)]),(8,[(1,0,1)]),(10,[(1,0,1)]),(0,[(0,3,2),(1,1,4)]),(2,[(0,0,3),(3,4,2)]),(1,[(0,0,3),(1,4,1)]),(2,[(3,1,3)]),(8,[(2,0,1)]),(9,[(2,1,2)]),(10,[(2,0,1)]),(1,[(0,2,3),(3,1,2)]),(3,[(0,3,1),(3,4,2)]),(3,[(0,3,2),(3,4,1)]),(1,[(2,0,2)]),(2,[(0,2,3),(3,1,2)]),(2,[(2,0,2)]),(14,[(3,1,2)]),(0,[(3,1,2),(3,4,3)]),(0,[(3,1,3),(3,4,2)]),(1,[(2,0,1),(3,4,2)]),(2,[(0,0,3),(1,4,1)]),(6,[(2,0,2),(3,3,1)]),(6,[(1,0,2)]),(6,[(1,1,2)]),(15,[(3,1,2)]),(1,[(0,0,3),(3,4,1)]),(6,[(2,1,2),(3,3,0)]),(11,[(2,1,2)]),(1,[(0,0,2),(1,4,1)]),(1,[(3,1,2),(0,0,2)]),(2,[(2,0,1),(3,4,2)]),(2,[(3,1,2),(0,0,2)]),(14,[(2,0,1)]),(15,[(2,0,1)]),(1,[(0,0,3),(1,4,2)]),(1,[(0,2,3),(2,0,4)]),(1,[(1,1,2),(0,2,3)]),(1,[(2,0,1),(0,4,2)]),(1,[(2,0,1),(3,1,2)]),(1,[(2,0,2),(3,1,2)]),(1,[(2,0,3),(3,1,2)]),(1,[(3,1,2),(0,0,3)]),(1,[(3,2,3),(3,1,2)]),(2,[(0,0,3),(3,4,1)]),(2,[(2,0,1),(3,1,2)]),(2,[(2,0,2),(3,1,2)]),(2,[(2,0,3),(3,1,2)]),(2,[(3,1,2),(0,0,3)]),(1,[(1,1,2)]),(1,[(3,2,3)]),(8,[(2,0,2)]),(10,[(2,0,2)]),(14,[(1,0,1)]),(15,[(1,0,1)]),(1,[(0,0,2),(3,4,1)]),(1,[(3,1,3),(3,4,2)]),(1,[(3,2,3),(1,4,1)]),(1,[(3,2,3),(3,4,0)]),(2,[(0,0,2),(1,4,1)]),(2,[(0,0,2),(2,4,1)]),(2,[(0,0,3),(1,4,2)]),(2,[(0,2,3),(2,0,4)]),(0,[(2,0,1),(0,3,2),(1,4,5)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[7,11,12,13,15,19,21,23,25,27,28],[3,4,5,6,8,9,10,14,18,20,24,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [128,2048,4096,8192,32768,524288,2097152,8388608,33554432,134217728,268435456]
def s31_QM : List Nat := [8,16,32,64,256,512,1024,16384,262144,1048576,16777216,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 121 121 16383 11 14 16384 (ofL [72061992352890881,4503874522055680,1048640]) (ofL [1152921504606846975,1152921504606846975,17179869183]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,5,3,7,1,2,4,6,9,11,14,13,16,15,20,17],[18,10,12,22,19,21,24,25,23,26,27,8,34,35,28,29],[30,31,32,36,45,57,44,40,41,37,39,42,43,38,122,47],[49,50,56,33,46,61,48,51,54,125,58,70,136,59,60,79],[128,132,137,62,69,84,127,129,131,177,263,63,124,134,135,138],[139,141,193,65,66,67,68,123,130,143,144,152,153,155,163,181],[189,213,216,232,55,126,133,142,156,157,159,162,167,176,178,179],[182,190,192,196,210,217,219,223,227,233,235,237,239,249,253,280],[52,53,71,75,76,121,140,145,148,149,150,151,154,158,164,165],[170,171,173,174,175,180,183,185,195,197,200,212,214,215,231,234],[246,248,250,251,254,257,264,267,268,273,300,64,72,73,74,77],[78,146,147,160,161,168,169,172,184,186,187,194,199,205,206,207],[208,209,211,218,221,222,224,225,226,228,229,230,236,238,241,242],[243,247,252,255,256,258,259,261,262,265,271,276,279,281,284,290],[80,81,82,83,88,166,188,191,198,201,202,203,204,240,245,260],[266,269,270,272,274,275,278,282,283,294,295,298,299,313,317,341],[85,86,87,89,220,244,277,285,288,289,291]]
def s31_d_4:=[[w191,w43,w8,w1,w3],[w191,w8,w2,w1,w3],[w329,w0,w2,w1,w3],[w99,w140,w2,w1,w3],[w99,w38,w1,w3,w4],[w43,w208,w8,w1,w3],[w35,w0,w2,w81,w6],[w23,w0,w2,w91,w6],[w376,w0,w2,w1,w3],[w386,w0,w2,w1,w3],[w208,w8,w2,w1,w3],[w103,w104,w2,w6,w1],[w103,w105,w2,w6,w3],[w103,w106,w2,w1,w3],[w0,w455,w1,w3,w4],[w0,w457,w1,w3,w4],[w0,w38,w177,w3,w4],[w0,w38,w1,w185,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x3b3b]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 18 = s31_d_4.length := rfl
def s31_d_5:=[[w188,w160,w0,w2,w1,w3],[w188,w0,w38,w1,w3,w4],[w21,w135,w2,w6,w1,w3],[w21,w346,w0,w2,w1,w3],[w21,w136,w0,w2,w1,w3],[w21,w249,w0,w2,w6,w3],[w21,w74,w0,w2,w6,w3],[w21,w250,w0,w2,w6,w1],[w21,w49,w0,w2,w6,w1],[w21,w0,w427,w6,w1,w3],[w21,w0,w142,w6,w1,w3],[w21,w0,w2,w1,w182,w3],[w21,w0,w2,w1,w485,w3],[w58,w103,w0,w2,w1,w3],[w58,w0,w38,w1,w3,w4],[w33,w25,w9,w2,w6,w4],[w33,w42,w9,w0,w2,w6],[w33,w103,w0,w2,w6,w3],[w33,w0,w2,w30,w6,w4],[w33,w0,w38,w6,w3,w4],[w34,w25,w10,w2,w6,w4],[w34,w42,w10,w0,w2,w6],[w34,w103,w0,w2,w6,w1],[w34,w0,w2,w47,w6,w4],[w34,w0,w38,w6,w1,w4],[w79,w134,w2,w1,w3,w4],[w79,w50,w0,w2,w1,w4],[w131,w59,w2,w1,w3,w4],[w131,w46,w0,w2,w3,w4],[w25,w72,w2,w1,w3,w4],[w25,w74,w0,w2,w3,w4],[w25,w49,w0,w2,w1,w4],[w25,w44,w18,w1,w3,w4],[w25,w44,w10,w1,w3,w4],[w25,w44,w9,w1,w3,w4],[w25,w18,w38,w1,w3,w4],[w25,w10,w12,w2,w6,w4],[w25,w10,w38,w1,w3,w4],[w25,w9,w17,w2,w6,w4],[w25,w9,w38,w1,w3,w4],[w191,w0,w2,w1,w3,w4],[w99,w18,w2,w1,w3,w4],[w99,w10,w2,w6,w3,w4],[w99,w9,w2,w6,w1,w4],[w99,w0,w2,w1,w3,w57],[w330,w0,w2,w1,w3,w4],[w42,w44,w0,w1,w3,w4],[w42,w104,w0,w2,w6,w1],[w42,w105,w0,w2,w6,w3],[w42,w106,w0,w2,w1,w3],[w42,w0,w38,w1,w3,w4],[w342,w0,w2,w1,w3],[w238,w8,w0,w2,w1,w3],[w238,w0,w2,w1,w3,w4],[w243,w8,w0,w2,w1,w3],[w243,w0,w2,w1,w3,w4],[w343,w0,w2,w1,w3,w4],[w195,w0,w2,w6,w3,w4],[w196,w0,w2,w6,w3,w4],[w246,w0,w2,w6,w3,w4],[w83,w0,w2,w6,w1,w4],[w16,w46,w0,w48,w3,w4],[w16,w50,w0,w1,w7,w4],[w197,w0,w2,w6,w1,w4],[w135,w18,w2,w1,w3,w4],[w135,w10,w2,w6,w3,w4],[w135,w9,w2,w6,w1,w4],[w248,w0,w2,w6,w1,w4],[w136,w10,w0,w2,w3,w4],[w136,w9,w0,w2,w1,w4],[w74,w80,w0,w2,w3,w4],[w74,w18,w0,w2,w3,w4],[w74,w9,w0,w2,w6,w4],[w46,w84,w1,w3,w4],[w49,w63,w0,w2,w1,w4],[w49,w18,w0,w2,w1,w4],[w49,w10,w0,w2,w6,w4],[w359,w0,w1,w3,w4],[w50,w84,w1,w3,w4],[w43,w8,w0,w269,w1,w3],[w43,w8,w0,w1,w294,w3],[w157,w18,w0,w1,w3,w4],[w157,w9,w0,w6,w1,w4],[w200,w18,w0,w1,w3,w4],[w200,w10,w0,w6,w3,w4],[w44,w160,w0,w1,w3,w4],[w44,w165,w0,w1,w3,w4],[w44,w18,w0,w1,w3,w4],[w44,w139,w0,w1,w3,w4],[w44,w20,w0,w1,w3,w4],[w44,w0,w52,w1,w3,w4],[w364,w18,w0,w1,w3,w4],[w61,w15,w8,w2,w1,w3],[w61,w10,w0,w2,w3,w4],[w61,w9,w0,w2,w1,w4],[w61,w0,w2,w1,w87,w3],[w61,w0,w2,w1,w3,w57],[w201,w10,w0,w2,w3,w4],[w35,w15,w8,w2,w6,w3],[w35,w8,w0,w272,w2,w1],[w35,w8,w0,w12,w2,w6],[w35,w0,w272,w2,w1,w4],[w35,w0,w12,w2,w6,w4],[w35,w0,w2,w91,w1,w3],[w35,w0,w2,w81,w1,w3],[w35,w0,w2,w6,w87,w3],[w35,w0,w2,w6,w3,w57],[w35,w0,w2,w1,w87,w3],[w63,w0,w2,w120,w3,w4],[w366,w0,w2,w1,w3,w4],[w367,w0,w2,w1,w3,w4],[w202,w18,w0,w2,w3,w4],[w202,w9,w0,w2,w6,w4],[w203,w9,w0,w2,w1,w4],[w23,w15,w8,w2,w6,w1],[w23,w8,w0,w270,w2,w3],[w23,w8,w0,w17,w2,w6],[w23,w0,w270,w2,w3,w4],[w23,w0,w17,w2,w6,w4],[w23,w0,w2,w91,w1,w3],[w23,w0,w2,w81,w1,w3],[w23,w0,w2,w6,w1,w87],[w23,w0,w2,w6,w1,w57],[w23,w0,w2,w1,w87,w3],[w80,w0,w2,w1,w126,w4],[w374,w0,w2,w1,w3,w4],[w375,w0,w2,w1,w3,w4],[w204,w18,w0,w2,w1,w4],[w204,w10,w0,w2,w6,w4],[w160,w0,w38,w1,w3,w4],[w162,w18,w0,w2,w3,w4],[w162,w9,w0,w2,w6,w4],[w163,w18,w0,w2,w1,w4],[w163,w10,w0,w2,w6,w4],[w15,w209,w8,w2,w1,w3],[w15,w8,w213,w2,w1,w3],[w15,w8,w2,w1,w87,w3],[w15,w8,w91,w1,w3],[w15,w8,w81,w1,w3],[w383,w0,w2,w1,w3,w4],[w165,w0,w2,w1,w3,w231],[w165,w0,w38,w1,w3,w4],[w387,w0,w2,w1,w3,w4],[w18,w106,w2,w1,w3,w4],[w18,w0,w142,w1,w3,w4],[w18,w0,w436,w1,w3,w4],[w18,w0,w2,w177,w3,w4],[w18,w0,w2,w1,w185,w4],[w208,w0,w2,w1,w3,w4],[w389,w0,w2,w1,w3,w4],[w10,w106,w2,w6,w3,w4],[w10,w0,w142,w6,w3,w4],[w10,w0,w2,w148,w3,w4],[w10,w0,w2,w6,w185,w4],[w10,w0,w2,w175,w3,w4],[w10,w0,w2,w182,w3,w4],[w399,w0,w2,w1,w3,w4],[w9,w106,w2,w6,w1,w4],[w9,w0,w142,w6,w1,w4],[w9,w0,w2,w148,w1,w4],[w9,w0,w2,w6,w177,w4],[w9,w0,w2,w175,w1,w4],[w9,w0,w2,w1,w182,w4],[w8,w0,w269,w2,w1,w3],[w8,w0,w214,w169,w1,w3],[w8,w0,w2,w282,w1,w3],[w8,w0,w2,w283,w1,w3],[w8,w0,w2,w91,w6,w3],[w8,w0,w2,w81,w6,w1],[w8,w0,w2,w148,w1,w3],[w8,w0,w2,w175,w1,w3],[w8,w0,w2,w1,w294,w3],[w84,w54,w6,w1,w3,w4],[w84,w17,w6,w3,w4],[w84,w12,w6,w1,w4],[w140,w0,w2,w52,w1,w3],[w140,w0,w461,w1,w3,w4],[w0,w419,w2,w1,w3,w4],[w0,w17,w6,w186,w4],[w0,w12,w6,w178,w4],[w0,w2,w438,w1,w3,w4],[w0,w2,w442,w1,w3,w4],[w0,w2,w443,w6,w3,w4],[w0,w2,w444,w6,w1,w4],[w0,w2,w448,w1,w3,w4],[w0,w2,w451,w1,w3,w4],[w0,w2,w452,w1,w3,w4],[w0,w2,w454,w1,w3,w4],[w0,w2,w282,w1,w3,w4],[w0,w2,w283,w1,w3,w4],[w0,w2,w91,w6,w3,w4],[w0,w2,w458,w1,w3,w4],[w0,w2,w81,w6,w1,w4],[w0,w2,w6,w1,w482,w4],[w0,w2,w6,w483,w3,w4],[w0,w2,w1,w478,w3,w4],[w0,w2,w1,w484,w3,w4],[w0,w456,w6,w1,w3,w4],[w0,w38,w52,w1,w3,w4],[w0,w38,w1,w3,w4,w231],[w0,w38,w1,w3,w4,w57]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 18) (nx := s31_x_4) (decHints s31_P 391 [0x291f41f70f10fc0f,0x1f91f91f75768586,0x30f30f3abb2f21fd,0xf5420f20f38b60f,0x3d080701e400f549,0xf1941b11fc1fed0,0xf31f021fd1fb2f6,0xcb03bd1fc1f20f3,0x100101610708640,0xb5d3b0b006600140,0xb740b0b3b7af63b3,0xcb6dcb0b661e01b1,0xf03b0b0bcb37f6cb,0x3b3b8b0a2f3b3ba4,0x10f96430f16420f,0x6404f60df4e60df,0xb3b883b00ab08b0e,0x31ab63bb0f3bab3,0x10144ab0b0f663b,0xb50f3b8bcbcb773b,0x8bcb050f66a18b6c,0xa0f607010701440,0x3b660065af0640f6,0x66af3b0ecb003b,0x3b3b003b3bcbcb66,0x431f0b0400bedc0f,0xd0f02040f2070f40,0xe101640191790960,0x3bcb3b3b53b3d081,0x8dbcb50fdb0cb00e,0xf3b33d7db3bb0f3b,0xb850d0f3b37850d0,0x30e1b3b37f7af073,0xa0e1b1e3bbbb00,0xb0411fc1f1ea3b3b,0x1e1990030e1b0400,0xbb011881100a0e1b,0xdbdbbb00bb1bbbb3,0x11bb13bdb3b0bb8,0xed01]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_n_5 : 201 = s31_d_5.length := by decide +kernel
def s31_d_6_0:=[[w153,w43,w8,w1,w3],[w153,w8,w2,w1,w3],[w188,w18,w0,w2,w1,w3,w4],[w128,w18,w0,w2,w1,w3,w4],[w128,w10,w0,w2,w6,w3,w4],[w129,w18,w0,w2,w1,w3,w4],[w129,w9,w0,w2,w6,w1,w4],[w21,w67,w0,w2,w6,w1,w3],[w21,w42,w0,w2,w6,w1,w3],[w21,w249,w0,w2,w1,w3],[w21,w74,w0,w2,w1,w3],[w21,w46,w0,w2,w1,w3],[w21,w250,w0,w2,w1,w3],[w21,w49,w0,w2,w1,w3],[w21,w50,w0,w2,w1,w3],[w21,w8,w2,w6,w1,w3],[w21,w104,w2,w1,w3],[w21,w105,w2,w1,w3],[w21,w211,w2,w1,w3],[w21,w0,w54,w2,w6,w1,w3],[w21,w0,w17,w2,w6,w3],[w21,w0,w12,w2,w6,w1],[w21,w0,w14,w2,w6,w1,w3],[w21,w0,w171,w2,w6,w1,w3],[w21,w0,w2,w52,w6,w1,w3],[w21,w0,w2,w286,w6,w1,w3],[w21,w0,w2,w6,w462,w1,w3],[w41,w25,w0,w2,w1,w3,w4],[w41,w73,w0,w6,w1,w3,w4],[w41,w63,w0,w2,w1,w3,w4],[w41,w80,w0,w2,w1,w3,w4],[w41,w18,w0,w2,w1,w3,w4],[w41,w10,w0,w2,w6,w3,w4],[w41,w9,w0,w2,w6,w1,w4],[w41,w8,w0,w2,w6,w1,w3],[w58,w25,w0,w2,w1,w3,w4],[w58,w42,w0,w2,w1,w3],[w58,w73,w0,w2,w1,w3,w4],[w58,w18,w0,w2,w1,w3,w4],[w58,w10,w0,w2,w6,w3,w4],[w58,w9,w0,w2,w6,w1,w4],[w58,w8,w0,w2,w6,w1,w3],[w58,w8,w0,w2,w1,w3],[w58,w0,w2,w1,w78,w3,w4],[w33,w25,w0,w2,w6,w3,w4],[w33,w42,w0,w2,w6,w3],[w33,w16,w0,w2,w6,w3,w4],[w33,w73,w0,w2,w6,w3,w4],[w33,w18,w0,w2,w6,w3,w4],[w33,w9,w0,w2,w6,w4],[w33,w8,w0,w2,w6,w3],[w33,w0,w2,w30,w1,w3,w4],[w33,w0,w2,w6,w78,w3,w4],[w34,w25,w0,w2,w6,w1,w4],[w34,w42,w0,w2,w6,w1],[w34,w16,w0,w2,w6,w1,w4],[w34,w73,w0,w2,w6,w1,w4],[w34,w18,w0,w2,w6,w1,w4],[w34,w10,w0,w2,w6,w4],[w34,w8,w0,w2,w6,w1],[w34,w0,w2,w47,w1,w3,w4],[w34,w0,w2,w6,w1,w78,w4],[w313,w10,w0,w2,w1,w3,w4],[w79,w16,w2,w1,w3,w4],[w79,w0,w17,w2,w1,w3,w4],[w190,w16,w0,w2,w1,w3,w4],[w190,w15,w0,w2,w1,w3,w4],[w327,w9,w0,w2,w1,w3,w4],[w131,w16,w2,w1,w3,w4],[w131,w0,w12,w2,w1,w3,w4],[w25,w18,w10,w2,w1,w3,w4],[w25,w18,w9,w2,w1,w3,w4],[w25,w18,w2,w1,w3,w4],[w25,w10,w2,w6,w3,w4],[w25,w9,w2,w6,w1,w4],[w25,w0,w54,w2,w1,w3,w4],[w25,w0,w17,w2,w6,w3,w4],[w25,w0,w432,w2,w1,w3,w4],[w25,w0,w12,w2,w6,w1,w4],[w25,w0,w14,w2,w1,w3,w4],[w25,w0,w2,w52,w1,w3,w4],[w25,w0,w2,w1,w473,w3,w4],[w25,w0,w2,w1,w3,w4,w500],[w99,w0,w2,w6,w1,w3,w4],[w67,w73,w0,w1,w3,w4],[w67,w18,w0,w2,w1,w3,w4],[w67,w10,w0,w2,w6,w3,w4],[w67,w9,w0,w2,w6,w1,w4],[w67,w8,w0,w2,w6,w1,w3],[w67,w0,w2,w52,w1,w3,w4],[w194,w16,w0,w2,w1,w3,w4],[w194,w15,w0,w2,w1,w3,w4],[w42,w73,w0,w2,w1,w3,w4],[w42,w18,w0,w2,w1,w3,w4],[w42,w10,w0,w2,w6,w3,w4],[w42,w9,w0,w2,w6,w1,w4],[w42,w0,w54,w2,w1,w3,w4],[w42,w0,w17,w2,w6,w3,w4],[w42,w0,w12,w2,w6,w1,w4],[w341,w0,w2,w1,w3,w4],[w195,w10,w0,w2,w1,w3,w4],[w195,w0,w2,w1,w3,w4],[w196,w10,w0,w2,w1,w3,w4],[w196,w0,w2,w1,w3,w4],[w246,w0,w2,w1,w3,w4],[w83,w9,w0,w2,w1,w3,w4],[w83,w0,w2,w1,w3,w4],[w16,w46,w0,w1,w3,w4],[w16,w50,w0,w1,w3,w4],[w16,w0,w54,w6,w1,w3,w4],[w16,w0,w17,w6,w3,w4],[w16,w0,w17,w1,w7,w3,w4],[w16,w0,w12,w6,w1,w4],[w16,w0,w12,w48,w1,w3,w4],[w16,w0,w2,w176,w1,w3,w4],[w16,w0,w2,w1,w184,w3,w4],[w72,w0,w2,w6,w1,w3,w4],[w59,w0,w2,w6,w1,w4],[w59,w0,w2,w48,w1,w3,w4],[w197,w9,w0,w2,w1,w3,w4],[w197,w0,w2,w1,w3,w4],[w134,w0,w2,w6,w3,w4],[w134,w0,w2,w1,w7,w3,w4],[w135,w0,w2,w6,w1,w3,w4],[w248,w0,w2,w1,w3,w4],[w73,w0,w2,w52,w1,w3,w4],[w73,w0,w2,w1,w3,w4,w57],[w136,w0,w2,w6,w1,w3,w4],[w136,w0,w2,w1,w3,w4],[w26,w0,w2,w176,w3,w4],[w26,w0,w1,w126,w3,w4],[w74,w10,w0,w2,w3,w4],[w74,w9,w0,w2,w1,w3,w4],[w74,w0,w2,w6,w3,w4],[w352,w0,w2,w1,w3,w4],[w46,w10,w0,w2,w3,w4],[w46,w8,w0,w2,w1,w3],[w46,w8,w0,w2,w1,w3,w4],[w46,w0,w2,w48,w3,w4],[w46,w0,w1,w3,w4,w89],[w28,w0,w2,w1,w184,w4],[w28,w0,w120,w1,w3,w4],[w49,w10,w0,w2,w1,w3,w4],[w49,w9,w0,w2,w1,w4],[w49,w0,w2,w6,w1,w4],[w360,w0,w2,w1,w3,w4],[w50,w9,w0,w2,w1,w4],[w50,w8,w0,w2,w1,w3],[w50,w8,w0,w2,w1,w3,w4],[w50,w0,w2,w1,w7,w4],[w50,w0,w1,w3,w4,w89],[w255,w35,w8,w0,w2,w1,w3],[w255,w35,w0,w2,w1,w3,w4],[w256,w23,w8,w0,w2,w1,w3],[w256,w23,w0,w2,w1,w3,w4],[w43,w15,w8,w1,w3],[w43,w8,w0,w214,w1,w3],[w43,w8,w0,w169,w1,w3],[w43,w8,w0,w2,w6,w1,w3],[w43,w8,w0,w6,w1,w3],[w43,w0,w6,w1,w3,w4],[w157,w9,w0,w1,w3,w4],[w200,w10,w0,w1,w3,w4],[w44,w18,w10,w0,w1,w3,w4],[w44,w18,w9,w0,w1,w3,w4],[w44,w18,w0,w2,w1,w3,w4],[w44,w18,w0,w6,w1,w3,w4],[w44,w18,w0,w1,w3,w4],[w44,w10,w0,w1,w3,w4],[w44,w9,w0,w1,w3,w4],[w44,w0,w6,w1,w3,w4],[w44,w0,w1,w3,w4],[w61,w35,w8,w0,w2,w1,w3],[w61,w35,w0,w2,w1,w3,w4],[w61,w23,w8,w0,w2,w1,w3],[w61,w23,w0,w2,w1,w3,w4],[w61,w8,w0,w2,w6,w1,w3],[w61,w8,w0,w2,w1,w3],[w61,w0,w2,w6,w1,w3,w4],[w61,w0,w2,w1,w3,w4],[w201,w104,w0,w2,w1,w3,w4],[w201,w0,w2,w1,w3,w4],[w35,w15,w8,w2,w1,w3],[w35,w8,w0,w12,w2,w1,w3],[w35,w8,w0,w2,w6,w3],[w35,w0,w12,w2,w1,w3,w4],[w35,w0,w2,w6,w3,w4],[w63,w0,w14,w2,w1,w3,w4],[w202,w9,w0,w2,w1,w3,w4],[w203,w105,w0,w2,w1,w3,w4],[w203,w0,w2,w1,w3,w4],[w23,w15,w8,w2,w1,w3],[w23,w8,w0,w17,w2,w1,w3],[w23,w8,w0,w2,w6,w1],[w23,w0,w17,w2,w1,w3,w4],[w23,w0,w2,w6,w1,w4],[w80,w0,w14,w2,w1,w3,w4],[w204,w10,w0,w2,w1,w3,w4],[w160,w18,w0,w2,w1,w3,w4],[w162,w9,w0,w2,w1,w3,w4],[w163,w10,w0,w2,w1,w3,w4],[w378,w18,w0,w2,w1,w3,w4],[w113,w18,w0,w2,w1,w3,w4],[w113,w139,w0,w2,w1,w3,w4],[w113,w10,w0,w2,w6,w3,w4],[w68,w18,w0,w2,w1,w3,w4],[w68,w20,w0,w2,w1,w3,w4],[w68,w9,w0,w2,w6,w1,w4],[w15,w8,w17,w1,w3],[w15,w8,w12,w1,w3],[w15,w8,w2,w6,w1,w3],[w15,w8,w2,w6,w1,w3,w4],[w165,w18,w0,w2,w1,w3,w4],[w18,w139,w0,w2,w1,w3,w4],[w18,w10,w0,w38,w1,w3,w4],[w18,w20,w0,w2,w1,w3,w4],[w18,w9,w0,w38,w1,w3,w4],[w18,w0,w54,w2,w1,w3,w4],[w18,w0,w17,w2,w6,w3,w4],[w18,w0,w12,w2,w6,w1,w4],[w18,w0,w14,w2,w1,w3,w4],[w18,w0,w2,w52,w1,w3,w4],[w18,w0,w2,w1,w3,w4,w231],[w18,w0,w2,w1,w3,w4,w57],[w18,w0,w38,w6,w1,w3,w4],[w18,w0,w38,w1,w3,w4],[w103,w0,w2,w6,w1,w3,w4],[w139,w10,w0,w2,w6,w3,w4],[w263,w10,w0,w2,w1,w3,w4],[w263,w0,w2,w1,w3,w4],[w264,w10,w0,w2,w1,w3,w4],[w264,w0,w2,w1,w3,w4],[w10,w0,w54,w2,w6,w3,w4],[w10,w0,w12,w2,w6,w4],[w10,w0,w14,w2,w6,w3,w4],[w10,w0,w2,w52,w6,w3,w4],[w10,w0,w2,w6,w3,w4,w57],[w10,w0,w2,w120,w3,w4],[w10,w0,w2,w1,w126,w3,w4],[w10,w0,w2,w1,w185,w3,w4],[w391,w0,w2,w1,w3,w4],[w209,w8,w0,w2,w1,w3],[w209,w0,w2,w1,w3,w4],[w395,w0,w2,w6,w1,w3,w4],[w20,w9,w0,w2,w6,w1,w4],[w267,w9,w0,w2,w1,w3,w4],[w267,w0,w2,w1,w3,w4],[w268,w9,w0,w2,w1,w3,w4],[w268,w0,w2,w1,w3,w4],[w9,w0,w54,w2,w6,w1,w4],[w9,w0,w17,w2,w6,w4],[w9,w0,w14,w2,w6,w1,w4],[w9,w0,w2,w52,w6,w1,w4],[w9,w0,w2,w6,w1,w4,w57],[w9,w0,w2,w120,w1,w3,w4],[w9,w0,w2,w177,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6_0 : LevelN true s31_T 6 s31_d_6_0 := levelStep_fast (nl := 201) (nx := s31_x_5) (decHints s31_P 3682 [0xe63b2e60e05e64e0,0xbcb2b3b2b3b2bcb2,0x5e2021e01e3bcb2,0x62e0601ea1e362e,0x6f5bf1bb6f51e31e,0x5282a4f20b3dd6fc,0x2b8eb2b20bbcd6f8,0xcc6f752721e79bf8,0x32af72b7fb2b20b9,0xfdbdb1b687780383,0x3872d0f1b3a2b391,0x60060e3663020237,0xe691f8811f662002,0x6335502023a2f3,0xe691f88ed5520026,0xb660b0b20b23b0f1,0x7700e600660060e0,0x20291f860df3e60,0x200260060e0b660b,0x2a50f5e65cf7711f,0x260060b0b55020,0xc0f1e6555cf77ed2,0x60e0b660b0b20b2a,0xdf5e607706006600,0xe32323b3775cf260,0xba5b35b55b55b5b2,0xe738abb3bb06065,0xe0bbe20220227833,0xb880b1e3a88a1e31,0xe0bbe20220223e30,0x1e0b37731ea37731,0x62e06e28e03737a3,0xf71e31e062e0606e,0x61b260df860df0c1,0x773e1b3e31bbb91f,0xb1b0db0e8db08080,0xbb771b1bdbdb1b0d,0x70883e1b1ea331b,0xb0db1b0db0e7db07,0x560f5881b1bdbdb1,0x2f63b3c0f8b0f7ed,0x36050f8a2f711f6b,0xb0e3a232b33a232b,0xf43377821bd1f3a2,0xf4119414b404b4aa,0x7469f404f8f78436,0x40f0f47bf4043bf8,0xe10900e1e6fabf11,0x23901017944fcbf0,0x63b1b337a4af2fcf,0x7f4b324b2b33bdb0,0x4b21f4ba0e355f3c,0xf17f10041033a34b,0x31fb6f750725b2b1,0xaaecf9f78b75b20b,0xab8b533fcbbf7ab7,0x2ac0025b234b4b,0xa0f0e0b5b22a2326,0x4ba10e833a40f3cf,0xa55b7fa4ba10fdc3,0xf4b0e34b4b41f4ba,0x1fa883db33abba70,0xf88385b319939bb5,0xdcaa0e8a5b37bbb4,0xdc331311aa778899,0xaeba7770faadc10f,0x5b33a0e8a58585db,0xadcbbbb5ba4b4b5b,0x951f5262ab277abb,0x80e7113bb9b31df3,0xa7f34b361fcc34b3,0xe34b4be1f4b3355,0x113db3a3bb3c2f4b,0x1e75b391e1bbf1f3,0xc330e735b38bbc4f,0xc3387b991e31711c,0xfb383c2f33cc61fc,0xb0e30e73575753b3,0xccbbbb5b34b4b5b5,0xf1f52628b2383bb3,0xab537bbba31df311,0xc8842b2b450e452b,0x42cb50df55b50df2,0x7f80d67f80044a2b,0x8b58d400406605a7,0xc7742b2b450e452b,0x41ca50df55a50df1,0x4f71dd4f7004432b,0xe7815f25f7053e,0x2f077887822f87f7,0x74b0e710e78812fd,0xf4b774be2f1b1b1e,0xb1b88784b8778761,0xb4010f4b884bf2f1,0x1b181160df760df1,0xdf71b40db88f2f91,0x181b171160df7760,0x44bd21df4db77e2f,0x31df02f805f7f4f7,0xa3702524b4b5235c,0xb35f32f2b03f7731,0xdaf1b1d50df545f5,0x11b0e1966137f1b1,0xe101141b01b1b91b,0x1b1617800e11b960,0xb3bdb1b63b877809,0xb8d400406603cf3,0x9f1b0cf460df1910,0xf1b873513f65f78e,0xaf1b78c2f0ea738b,0x1be21df70f0e3871,0xb1f21df90f00f194,0x1031dfbbbbaa1311,0xb001bbbbb339111b,0x1300344b0e01b41,0x3aa0e30e1b544510,0xf6640046116141e,0x66160220331df88e,0x66400461614133f,0x61570df665225077,0x2250110664004600,0x969447f570df1e65,0x131df11e0f400469,0x66942f6696022066,0x1e60044000b0e644,0xe64466153f1660df,0x60df1e6441e00b0,0xdf01b6e31df9b5f9,0xb4b770e1060df660,0xb1b91b33db91b991,0x1b5f06bb91199001,0xaadb11b111b4b181,0xbb11811001b1b11b,0x6060a0f606053f06,0x2f133f64b6e0f40f,0xdb772e15bf4f0784,0x1b1b11b11331e1,0x55365bb11811db11,0x10400469694d4f02,0x9f50df6652256601,0xb11338898db881e1,0x1191db91001b1b91,0x70067f0255a65bb9,0xe7f6c5f7d7f143f6,0x400460061c1ff7f,0x50df1e6522566011,0xfb1f105340109aff,0xf00e0f119410e21d,0x2f02200e1940044b,0x15b1e1ed5b963f15,0xb2217f17f4242433,0x34343a0f3a0fa0f0,0xc12c1e1443317f0b,0x300441e132c92c92,0x152f00100640e043,0x636655caf73f4461,0x1f173f863f181e0f,0x80e1484140e133f7,0xf5b971f05f73f311,0x8b33550e131144b0,0x1100b0b40045d00,0x48b8b0e0b8b5225,0xcf44611e0100640e,0x65d1e600f00f8cf8,0xe60066006575f3b5,0x3b00f65d60b07700,0x153b960df3e63b66,0xb100f45d5225585f,0x424243b00f65d0b0,0xfe4f00f53f11221,0xf00f10b1400f40b0,0xb51150044001117,0xb08f0b5d0b5d15d1,0xa4410b10b17af0b0,0xb2242424b1fb1f0b,0xf0b0b40fa40f40f0,0xc4491910e0b4a4b1,0x8144a1c91c11c11,0x152f977e0f0b1910,0x900640e04e5f983f,0xd5f83f4469963f00,0x141411942f6a6655,0xe5f02f83f3391e14,0x55191a1144c0f5b1,0x11040046d00aba1,0xab0e0bab52250b0b,0x691e0900640e04ab,0xe690f90f7cf7cf44,0x66006595fcb566d1,0xf66d60b660770600,0x360df3e6cb66cb90,0xf46d5225523f95cb,0x4cb90f66d0b0b990,0xf90fb5f992294242,0x90b9490f40b90f77,0x995441e099b1fb1f,0xf0b6d0b6d96d90b5,0x90b90b937f0b0b18,0xb9cf80f54fb8f044,0x53a8f80f54f03b6a,0x64f19ffd39f064ab,0x5a64f29ffd0cb68b,0xe63b2e66e060648b,0x2b3b2b7e063e0cb2,0xc61e3bcb2bcb2b3b,0xe63b63b0e63b661,0x654f3b050560bccf,0xbf5f1e603b3b6060,0xcb662c6cb3b3b8b3,0xb668b6ccf68b0e6,0xb6060664fcb05056,0x6cb3b3bf5f660cbc,0xaf6421df6733b3b6,0x6063b3b1b83b7db3,0xb3b1b1b0e3bdbdb0,0xb3bdbdbf5f6eaf63,0xdd2e5b55b5dd5b3,0xb0e3b8b8b1edd0dd,0xdd4e14143b8b8af8,0x19dd5b9dd1dd0dd0,0x5b1190e150b0b50e,0x11faf690e64645b9,0x96650b0b566d60df,0xe610e646490bf0e6,0xb0b5c60df991bf0,0x15f90128f0e61665,0x1f22f1081f81fa1f,0x1f60e1b40a1fa1f8,0x1b070df12f7d81fa,0x1fa1fa1f7d12f01b,0x7d38f0b0b48f81f8,0x997d0e610e64647d,0x16681f0b0b68f81f,0x7d690e646417d0e6,0x1f0b0b93f66a1f11,0x2e141497d0e6966a,0x7d7d97d17d67d67d,0xe113f0b0b78f0e19,0x1be6de4bb9bb1190,0x8abab8be8f81e95e,0xabacf75babab538b,0x55b8b8b5aab18b8b,0x5b72ffd5b72fab8b,0xbab8b8b6006ac002,0x2eac62f5b5bac5ba,0x2fd5ba3f7ab8b5,0x3f0abab8b8b40042,0x1ac5b1eac005b22a,0x400420023ac38b82,0xac2230ab005b38b,0x63b7760063ac3ac0,0x8862f2b2b600bc06,0xb72b3b8d7738d99f,0xab63bb3fbc0e3b72,0x798f3b5c8f06675f,0x8ab58585dbdbeba7,0xd8f55b5bdc5bab0e,0xf98f2edcb3f0e5b5,0x53004485fab47780,0xe8ab5858511a3c3f,0xdc5b1edc5b317ab0,0x355bd3f57780fc3f,0x712d5f848231df43,0x728e3fab82f726fa,0x5b40042002aacaab,0xc00ac22a0aab8b00,0x66cb886006aacaa,0xb2b89f7762f6009c,0x82b82bcb8d88a8d2,0x8b6cbf3fcbcb9ccb,0x804fcb52bf06695f,0x78b575753b3bfb38,0x49f55b5bcc5b8b0e,0xd04f2eccf3f0e5b5,0xf5a004423f8b488f,0xe18b51515113314,0xfcc5b1ecc5b3388b,0x4aa55b59f588fd14,0xf3772caf747431df,0xf76f224f8b66f116,0x186f700710a4f538,0x96f934f10077079f,0x41b34f86f58fc5f0,0x5304044034f80404,0x17701796f8005c40,0x5a04044086f70404,0x98101879f7007c40,0xb0e6a9f66ee061e0,0xb2e60e01ecb3b773,0x61e03b73b7cb3bc,0xcb1e3b0e6b9f66ee,0x3b3b0e03b2e6cb88,0xb06067731b3b3b88,0xb62f2ba6f2b3b2e1,0x6063b6f3fcbb3f3,0xb3b0e1bcb3b1b01b,0x3783b80e7881b1b3,0xb0b0b2b3bbb061b3,0xf1b03f20ebb3b3b2,0x9f48fd9f66f82f06,0xf1b5368f1c52355c,0x5d625f5d66f8dc1b,0xa93f2c527520f20f,0x7f6dcc82f7faf1b5,0x1b007430f30f6d68,0x11b187cf8cfc5f74,0x4db77811b17db887,0x873f7404e0f831df,0x3027578ff31df83f,0x2c9f0b041df03f75,0xf012b25b0b141df5,0xd2f6cfd2f1b20f30,0x20f5d30f41b58f1b,0xb76f3d041dfd9f6d,0x4b2b7371802371b1,0x1f41f370df21f55b,0x24f816f828f1b33e,0x8b40043388f320e7,0xa0f338b522557753,0x1c46161c661438b,0x556f88f0f664460,0x7f79643f71c0e650,0x911b2e1717112d0e,0x1be2f1b1b11b1aa8,0x11b01301070111b,0x852f0af9033f711b,0x73aa332f70ea7e5f,0x4040461c46110e3,0xf1c6006601602299,0xf2c3bf9797f0f1e6,0xf12bad6f7a7511e6,0x500531134004339b,0x8850e32b2b8b5225,0x755b8b60063008b5,0x4f89f1e8b84f8b57,0x38b8ba0ffd8b84f8,0x551155b8b4004300,0xffd84f8b8b84f522,0x67881006718b8ba0,0x70bf1ba31191b44b,0xa46fa20e8e3f726f,0x5225aab51154004a,0x2c6694aab40faaab,0x11f0f446002c4696,0xf72c0e650056609f,0x898999d0f7f716d7,0x91b9330e11b11989,0x80771b1bf2f1b1b,0x42f891b091b09a08,0xe3771f763fdbf10,0x1f0f87a11e3a35f7,0x3159844f1cf8f181,0x2af72b3c6f7]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_1:=[[w9,w0,w2,w1,w126,w4],[w402,w0,w2,w1,w3,w4],[w8,w0,w213,w2,w1,w3],[w8,w0,w214,w2,w1,w3],[w8,w0,w169,w2,w1,w3],[w8,w0,w54,w2,w6,w1,w3],[w8,w0,w17,w2,w6,w3],[w8,w0,w17,w2,w6,w3,w4],[w8,w0,w12,w2,w6,w1],[w8,w0,w12,w2,w6,w1,w4],[w8,w0,w2,w91,w1,w3],[w8,w0,w2,w81,w1,w3],[w8,w0,w2,w6,w1,w87,w3],[w8,w0,w2,w6,w1,w3,w57],[w8,w0,w2,w176,w1,w3],[w8,w0,w2,w120,w1,w3],[w8,w0,w2,w1,w87,w3],[w8,w0,w2,w1,w184,w3],[w8,w0,w2,w1,w126,w3],[w8,w0,w2,w1,w3,w308],[w8,w0,w2,w1,w3,w309],[w8,w0,w2,w1,w3,w57],[w8,w0,w174,w6,w1,w3],[w8,w171,w2,w1,w3],[w104,w0,w2,w6,w1,w4],[w105,w0,w2,w6,w3,w4],[w106,w0,w2,w6,w1,w3,w4],[w106,w0,w2,w1,w3,w4],[w211,w0,w2,w6,w1,w3,w4],[w408,w0,w2,w1,w3,w4],[w409,w0,w2,w1,w3,w4],[w84,w17,w1,w3,w4],[w84,w12,w1,w3,w4],[w84,w2,w6,w1,w3,w4],[w140,w0,w2,w6,w1,w3,w4],[w140,w0,w2,w1,w3,w4],[w0,w213,w2,w1,w3,w4],[w0,w54,w2,w52,w1,w3,w4],[w0,w54,w6,w1,w3,w4,w89],[w0,w54,w1,w78,w3,w4],[w0,w142,w6,w1,w3,w4],[w0,w428,w2,w6,w1,w3,w4],[w0,w17,w12,w6,w4],[w0,w17,w2,w52,w6,w3,w4],[w0,w17,w6,w78,w3,w4],[w0,w17,w6,w3,w4,w89],[w0,w17,w1,w186,w3,w4],[w0,w273,w2,w6,w3,w4],[w0,w12,w2,w52,w6,w1,w4],[w0,w12,w6,w1,w78,w4],[w0,w12,w6,w1,w4,w89],[w0,w12,w178,w1,w3,w4],[w0,w215,w2,w6,w1,w4],[w0,w2,w446,w6,w1,w3,w4],[w0,w2,w47,w6,w3,w4],[w0,w2,w47,w1,w7,w3,w4],[w0,w2,w30,w6,w1,w4],[w0,w2,w30,w48,w1,w3,w4],[w0,w2,w91,w1,w3,w4],[w0,w2,w81,w1,w3,w4],[w0,w2,w52,w1,w78,w3,w4],[w0,w2,w52,w1,w3,w57],[w0,w2,w148,w6,w1,w3,w4],[w0,w2,w148,w1,w3,w4],[w0,w2,w286,w6,w1,w3,w4],[w0,w2,w287,w6,w1,w3,w4],[w0,w2,w287,w1,w3,w4],[w0,w2,w6,w178,w3,w4],[w0,w2,w6,w1,w186,w4],[w0,w2,w175,w1,w3,w4],[w0,w2,w463,w3,w4],[w0,w2,w1,w87,w3,w4],[w0,w2,w1,w182,w3,w4],[w0,w2,w1,w494,w4],[w0,w445,w6,w1,w3,w4],[w0,w38,w6,w1,w3,w4],[w0,w174,w6,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6_1 : LevelN true s31_T 6 s31_d_6_1 := levelStep_fast (nl := 201) (nx := s31_x_5) (decHints s31_P 1857 [0x220404011462c469,0xa944f002c0e60960,0x225a11a50054004a,0x594fab0ea2b2bab5,0x94f99f0a02eab757,0xbab57756006ab94f,0x560babab40f80f5,0xb6060654f3b61c05,0x6003b51e63b66033,0xe63b63b883af6655,0x2c050560bcb3b1c0,0x60acb6060664fcb6,0xaf556008b51e6cb6,0xb668b62c0e6cb773,0x1b360df960df00e3,0xdb1bdbdcf1bbb3b6,0x71e1bcb1e1b04fcb,0x1b0db0e8db080807,0xf771b1bdbdb1b0db,0xbbbb14f911b1731d,0x1b0ebbdb1bdbaa80,0x1b98f3b3b1b3becf,0xb07070881e1b3b1e,0x3b1b03b1b03b0e73,0x111b12cf881b1bdb,0xb1bdb3370bb3bc3f,0xd2e60d660bbb3b3,0xe6a9f662bf0d01f,0xf66ab06600d06020,0x95f88f11df05505a,0xd2e61d660b01fdcf,0xe6b9f6657f1dc8f1,0x6af606601d060200,0x55075f77e11df68b,0xfd8f72f5b57fecf0,0x3f5b78c50df87549,0xb2273873559fd3fa,0x8b0b0b8b385358b8,0x77522a0f30606030,0x4f3050561c2238b5,0x505660336600e65,0xba33834af221c0e6,0x2f5bc50df0e5bad5,0x1eada6f670df5b7,0x5758580606adad02,0xbaba7575abab2275,0x40fa06060a0ab0b0,0x50562c1e2aab7575,0xe60aa6600e664fa0,0x37a74af6605052c0,0x26aa334460d41e23,0x503a0206a60200e6,0x334461d422822a50,0x206360200e626aa,0xb5b2250507220e3,0x20ad0b0b25baa33,0x1b5b525752530206,0xe1b2e5b55b51b5b,0x1e1b01b02e1b01b0,0xb8b01f8b0eab8b8b,0xbaa2b2b332b68e0a,0xe3a33b5e05e60202,0xe3fb11318b77110,0x83bb1e3fb3ccbbbb,0xa8ab88111e3a7f33,0xebadcbbbb173eb88,0x533b7fa77abba3a3,0xacb6f77ab18b5b70,0x422355f23bbff9f,0xe200aca00a300340,0x11e2acaa330b0b00,0x437db8db164b6f0f,0x460e05af4221190,0xe60424006a88a055,0x233a26a61e266a30,0x113460e06af40e2a,0x6366042400605503,0x2a20e326361e26a6,0x18f0b60b0b605fe0,0x2fe09e3ebf33636,0xb60e008f0b60b0b6,0xb5e0b1eafbfa0b60,0x31ba1b31b01b00e1,0x1b01b0600b521df6,0x1baafbfa1b33ebf3,0x1b2e3a1e3221e3a3,0x34b4b77881054b71,0x21df4223a32821df,0x75573553440b0e09,0xe2ad0b0b00e200ad,0xabab94f0a0a2a231,0x55bab5115400494f,0x434abab40f80f522,0x21df41b53b1f00f0,0xb0014b0b37f7af05,0xe1991daf1b0e11e1,0x18bf64b6e9f0b0b0,0x92e1414d0f5b91af,0xb1190e150b0b50e1,0xe1170dfab8b05b95,0xbdb1bdb1db2e1db1,0x1e11bdbdb1bdbdb1,0x1a1100e17b03e16b,0xb0e131100e16b02e,0x1b3bb11b0ea1a1eb,0xe1991b9001b1b90e,0x1bbb933116b6b1b1,0xe90033ebf31b31b9,0x331cf39334b31130,0x31cf93111e93e011,0x80113e1b3344003,0x3110031ab0e8ab08,0xb11b0e310e355113,0x1b0e1001e1b11bab,0xbaabb0e17b1b1e19,0x100aafbfa1ba1b11,0x1f6fa1a14ba19a0e,0x144881e01e11e01e,0x113e1b0b0e1f6fa,0x900338b0e18b0101,0xbafa5f0aa5599aa9,0xdb100113e1b9147f,0xb0e8db080801b1db,0x256a5f1f9af1133d,0xdbdb900113e1b115,0x3db0e1db010101b9,0x652563551f47f883,0x40b0e60202660b6,0xb65af66ab06400d,0x3f88631df05500e6,0x1f731df04640062,0x2660b660b0d0b0d,0x606401d040b0e602,0x31df0e60b668b6af,0x464006055085f115,0xb0b1d0b1d57f2cf0,0x1df45f5b3e50dfa0,0x194c7f35b0e3a382,0xf1e6f097f0f0f119,0x191e1040434af944,0x20e31190e150050e,0x1b01b33a032b373a,0x54450e3a040431b0,0xe10031ba1b31b1e3,0x221180e03a1f6fa0,0xba1b31b3313380e3,0x13911331cf390031,0xf11331a1312210e0,0x1abf04b06bf1870d,0x4b0404143fcf9cbf,0x4141e141481994e1,0xe40e31190e150051,0x21e19e41e2625e61,0x5b4bad02024bad5e,0x514b4b58580404ad,0xf4b4b024b2004b15,0x5b9dbf04b0bcf10a,0x14140e104041160f,0x2625e61e40220144,0x1b01b5e21e19e41e,0xe4b1e1b01b04e1b0,0x270df4b4b55b4b51,0x1b01b5b4b5b0e4b,0xd30f1e1b01b04e1b,0x141dff31df6d20f5,0xf6cf30f20f65f31f,0x470dfb4f6cf20f30,0x4e1b01b00e1bc4f,0x5abab8b8b3e1b01b,0xab8b01f8bab50b0b,0x1e5b]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6 : List (List Nat) := (s31_d_6_0 ++ s31_d_6_1)
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := (LevelN_append s31_l_6_0 s31_l_6_1)
def s31_x_6 := toC16 s31_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_n_6 : 333 = s31_d_6.length := by decide +kernel
def s31_d_7:=[[w153,w21,w0,w2,w1,w3],[w153,w0,w2,w1,w3,w4],[w128,w21,w0,w2,w1,w3],[w128,w10,w0,w2,w1,w3,w4],[w128,w0,w2,w1,w3,w4],[w129,w21,w0,w2,w1,w3],[w129,w9,w0,w2,w1,w3,w4],[w129,w0,w2,w1,w3,w4],[w21,w41,w0,w2,w1,w3],[w21,w33,w0,w2,w1,w3],[w21,w34,w0,w2,w1,w3],[w21,w8,w2,w1,w3],[w21,w0,w17,w2,w1,w3],[w21,w0,w12,w2,w1,w3],[w21,w0,w14,w2,w1,w3],[w21,w0,w171,w2,w1,w3],[w21,w0,w2,w6,w1,w3],[w21,w0,w2,w6,w1,w3,w4],[w21,w0,w2,w48,w1,w3],[w21,w0,w2,w288,w1,w3],[w21,w0,w2,w1,w7,w3],[w21,w0,w2,w1,w306,w3],[w310,w0,w2,w1,w3,w4],[w311,w0,w2,w1,w3,w4],[w41,w26,w0,w1,w3,w4],[w41,w28,w0,w1,w3,w4],[w41,w10,w0,w2,w1,w3,w4],[w41,w9,w0,w2,w1,w3,w4],[w41,w8,w0,w2,w1,w3],[w41,w0,w17,w1,w3,w4],[w41,w0,w12,w1,w3,w4],[w41,w0,w2,w6,w1,w3,w4],[w41,w0,w2,w1,w3,w4],[w58,w0,w2,w6,w1,w3,w4],[w58,w0,w2,w1,w3,w4],[w33,w16,w0,w2,w1,w3,w4],[w33,w28,w0,w2,w1,w3,w4],[w33,w9,w0,w2,w1,w3,w4],[w33,w8,w0,w2,w1,w3],[w33,w105,w0,w2,w1,w3,w4],[w33,w0,w2,w6,w3,w4],[w34,w16,w0,w2,w1,w3,w4],[w34,w26,w0,w2,w1,w3,w4],[w34,w10,w0,w2,w1,w3,w4],[w34,w8,w0,w2,w1,w3],[w34,w104,w0,w2,w1,w3,w4],[w34,w0,w2,w6,w1,w4],[w79,w0,w2,w1,w3,w4],[w189,w0,w2,w1,w3,w4],[w190,w0,w2,w1,w3,w4],[w131,w0,w2,w1,w3,w4],[w25,w0,w2,w6,w1,w3,w4],[w25,w0,w2,w1,w3,w4],[w236,w0,w2,w1,w3,w4],[w67,w0,w2,w6,w1,w3,w4],[w67,w0,w2,w1,w3,w4],[w194,w0,w2,w1,w3,w4],[w42,w0,w2,w6,w1,w3,w4],[w16,w0,w17,w1,w3,w4],[w16,w0,w12,w1,w3,w4],[w16,w0,w2,w6,w1,w3,w4],[w16,w0,w2,w48,w1,w3,w4],[w16,w0,w2,w1,w7,w3,w4],[w72,w0,w2,w1,w3,w4],[w59,w0,w2,w1,w3,w4],[w134,w0,w2,w1,w3,w4],[w73,w0,w2,w6,w1,w3,w4],[w26,w0,w12,w1,w3,w4],[w26,w0,w2,w1,w7,w3,w4],[w74,w0,w2,w1,w3,w4],[w46,w0,w2,w1,w3,w4],[w28,w0,w17,w1,w3,w4],[w28,w0,w2,w48,w1,w3,w4],[w49,w0,w2,w1,w3,w4],[w37,w0,w2,w6,w1,w3,w4],[w50,w0,w2,w1,w3,w4],[w43,w8,w0,w2,w1,w3],[w43,w8,w0,w1,w3],[w43,w0,w2,w1,w3,w4],[w43,w0,w1,w3,w4],[w102,w0,w2,w1,w3,w4],[w158,w0,w2,w1,w3,w4],[w35,w8,w0,w2,w1,w3],[w35,w0,w2,w1,w3,w4],[w63,w0,w2,w1,w3,w4],[w23,w8,w0,w2,w1,w3],[w23,w0,w2,w1,w3,w4],[w80,w0,w2,w1,w3,w4],[w113,w10,w0,w2,w1,w3,w4],[w113,w0,w2,w1,w3,w4],[w68,w9,w0,w2,w1,w3,w4],[w68,w0,w2,w1,w3,w4],[w15,w8,w2,w1,w3],[w15,w8,w2,w1,w3,w4],[w15,w0,w17,w1,w3,w4],[w15,w0,w12,w1,w3,w4],[w15,w0,w2,w6,w1,w3,w4],[w15,w0,w2,w48,w1,w3,w4],[w15,w0,w2,w1,w7,w3,w4],[w18,w10,w0,w2,w1,w3,w4],[w18,w9,w0,w2,w1,w3,w4],[w18,w0,w2,w6,w1,w3,w4],[w18,w0,w2,w1,w3,w4],[w139,w10,w0,w2,w1,w3,w4],[w10,w0,w12,w2,w1,w3,w4],[w10,w0,w14,w2,w1,w3,w4],[w10,w0,w2,w6,w3,w4],[w10,w0,w2,w1,w7,w3,w4],[w20,w9,w0,w2,w1,w3,w4],[w9,w0,w17,w2,w1,w3,w4],[w9,w0,w14,w2,w1,w3,w4],[w9,w0,w2,w6,w1,w4],[w9,w0,w2,w48,w1,w3,w4],[w8,w0,w17,w2,w1,w3],[w8,w0,w17,w2,w1,w3,w4],[w8,w0,w12,w2,w1,w3],[w8,w0,w12,w2,w1,w3,w4],[w8,w0,w2,w6,w1,w3],[w8,w0,w2,w6,w1,w3,w4],[w8,w0,w174,w1,w3],[w104,w0,w2,w1,w3,w4],[w105,w0,w2,w1,w3,w4],[w211,w0,w2,w1,w3,w4],[w84,w2,w1,w3,w4],[w0,w54,w2,w6,w1,w3,w4],[w0,w54,w2,w1,w3,w4],[w0,w17,w12,w1,w3,w4],[w0,w17,w2,w6,w3,w4],[w0,w17,w2,w1,w7,w3,w4],[w0,w17,w1,w3,w4,w89],[w0,w273,w2,w1,w3,w4],[w0,w144,w2,w1,w3,w4],[w0,w12,w2,w6,w1,w4],[w0,w12,w2,w48,w1,w3,w4],[w0,w12,w1,w3,w4,w89],[w0,w215,w2,w1,w3,w4],[w0,w14,w2,w6,w1,w3,w4],[w0,w434,w2,w1,w3,w4],[w0,w435,w2,w1,w3,w4],[w0,w171,w2,w1,w3,w4],[w0,w2,w217,w1,w3,w4],[w0,w2,w47,w1,w3,w4],[w0,w2,w30,w1,w3,w4],[w0,w2,w52,w6,w1,w3,w4],[w0,w2,w6,w1,w78,w3,w4],[w0,w2,w6,w1,w3,w4,w89],[w0,w2,w6,w1,w3,w4,w57],[w0,w2,w176,w1,w3,w4],[w0,w2,w120,w1,w3,w4],[w0,w2,w288,w1,w3,w4],[w0,w2,w178,w1,w3,w4],[w0,w2,w1,w184,w3,w4],[w0,w2,w1,w126,w3,w4],[w0,w2,w1,w306,w3,w4],[w0,w2,w1,w186,w3,w4],[w0,w2,w1,w3,w4,w501],[w0,w2,w1,w3,w4,w502],[w0,w2,w1,w3,w4,w503],[w0,w2,w1,w3,w4,w504],[w0,w2,w1,w3,w4,w505],[w0,w2,w1,w3,w4,w308],[w0,w2,w1,w3,w4,w309],[w0,w2,w1,w3,w4,w57],[w0,w174,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 333) (nx := s31_x_6) (decHints s31_P 8858 [0x270e202051f021e0,0x3d020a0e280e230e,0xe062e06ce06e23e0,0xe410e40400401e31,0x201fe090e480e410,0x1e17e042e043e03d,0x620200e241f4cae2,0x24c22a0e280e2322,0x7a2e70b70b5e273e,0x3737a31e0b37737a,0x32b736006eb73573,0x7bc70b1e7861df38,0xc7e722737a711f0e,0x20242eb220e7edb,0xe2a0e280e232242,0x24c27a7a2e70b70b,0x7a31e21e0b37731e,0x270f3c6e272e2373,0x230e270e2620200e,0x80b1e287e23c22a2,0x880b1e31e81e380b,0x6006fb8a58a3e30b,0xb1e82b8a871df77a,0x28a0e833a2f89c80,0xfb220e8b0f9c7e82,0x30e210e242020242,0x81e380b80b0e2a22,0xb880b1e31e23c21e,0x59e086e23e31e20,0x5051f025e06e25e,0xa0e280e230e270e2,0xe21e31e062e06ce0,0x214e20e501e20200,0xe241f4c220209e,0xba0e280e20e56202,0xb37737a7a2e70b70,0x20200e23737a31e0,0x205e288e20e501e,0x2620200e270f3c22,0x80b80b0e530e270e,0x30b880b1e31e81e3,0x91df0b003d20e03e,0x7e50505a2a232320,0xa310f00b00b0300b,0x6066260b62600b03,0xfe00b30b337731e0,0x31f0e680e61e0605,0x61f4d1e060e061e0,0x60b62600b04d74d7,0xb882e0b1e060662,0xf0e670e60605fe0,0xc2fbd0065e061e06,0x232327e050bdbd88,0x70e50503fe00b20b,0x21f0e580e5d0f0e5,0x1df00b03a3e1f5e0,0xb232322e021e009,0xe670e60205fe00b2,0xe0b2f0e680e6d1f0,0xb39b10f9b3a3f1f5,0x7f232b77f23f1f31,0xba3380e3a77a32b6,0x79b9b079b9b71b71,0x9b879b879b779b70,0xd01b650f01b6b4f7,0x8c2fbd1b4d7761f4,0x884d82e70e81bbd8,0x4b3232131b15b377,0xa332b9b1df32322b,0xb77a0e381e36b131,0xf39ba9b39b09b09,0x1fabb3bb06063771,0x2355c4f77381b33e,0x737833755c0f2232,0x320e583e3a7a33a3,0xb323231217257532,0x1e7053500e572b70,0x773056500e57a72b,0x530e52551c0ba0b3,0x732322b33737330e,0xb32324d72277220e,0x2b70733075372b70,0x36303637a72b7377,0x30e21c0ba0b37730,0x20e57370e380e32b,0x288258532320b20b,0xe58332b82b80ba8,0xe52c330b1e805a50,0x570e5a880b056500,0xb22baa255383a55a,0x288220e832320b20,0xa8332b82b80bbd82,0xb8a882b808aa085,0xb0a60b0a60b2c33,0x383a73aa732baa88,0x412e4640400e40e2,0x442c1df91e47b81e,0x96e41e2625e61e42,0x400e45e21e1911e4,0x1df11e46b14e4640,0x625e61e4244944fb,0x5e23e15e412e41e2,0x141141141144e010,0x52e012e048e086f,0x1944e0901e35e1de,0x9be0984894d9f14,0xb1a1919de052e040,0xf64647764641e910,0x66061e0061dff51d,0x1df686661df16671,0x2f004063e010076,0xe011e0522505f99,0x64112f0e06061e06,0x1df071df64648864,0x6771df676061e017,0xe0900971df966886,0x2500f4f1102f4063,0x61e06060e091e052,0xe03d021e0915f0e0,0x2881df6627662055,0x6e050b81df662866,0x62e066e0cd5e06e5,0x46400443a322f1e0,0x40e096e414e451e,0x6066060606060040,0xe19154e492e41e06,0xe451e46400441e35,0x40040e01e480e416,0x660660606060600,0xe97e154e40e012e4,0xb141411591df1711,0xf7b1df1414eb1df4,0x81e16b0e19118b1d,0xd4f002f1dd3190e1,0x414322f915f112f0,0xe193e19110e4f040,0x1190e152250e1930,0x10e410e4046e00e3,0xe0406fe090e480e4,0x35e51e12e042e042,0x55b3131b1391df77,0xfacf2f33eca3fc33,0x303fa97f387facd2,0xabb3bb25f0b35f0b,0xa0e3e2f34b222e3a,0x2491df20200e22e3,0xe2a223224202024,0xe232f21ea1e31e0b,0xe21e31e21e0b1e31,0xb000b262660b006,0x880b2b0b40044c00,0xbc5c115c771e119f,0xb4c17715225c7faa,0xb5c13fbc0b5c0b0,0xb292990b0020b11,0xb0940bbc000b00,0xa0b8980b0b1c0b40,0x2d0babc77bc11c9f,0xbcbc0b5225112d11,0xe0b1a12d0b0bbca,0x8288a2a20b110baa,0xc00af61dfe61dfa2,0xaa77a88a2ba60064,0x25776c116c1bcbc1,0xfa6cbcaa4c7aa752,0x74c2575a770ea55,0x60b0200b62ebab02,0x81dfa828a32f20e5,0x70b0b4e515e5255a,0x70b7a74c1e70b74c,0x765febbc0ba0beb7,0xb1e270e2072eb7a,0xb122722a2a2320b2,0x255ab1ea511510b0,0x3a1e2ab330b0b51e,0x93291dfa3aa32722,0xa35a8357b5a39a3a,0xcbb6b6b3aa837b8a,0xdc45fdcb7fbb13fd,0xbbaa3365f2ea55fa,0x332eabbaa7fbb75f,0x3a5aafa3a35a0e3a,0xb262660b002a1e,0xf110b40043c000b0,0x339c8899882b0bf3,0x88952257c887c42f,0x23f7c0b9c0b0b3c9,0x121130020b880b7c,0x301439c0030032,0x332c376f330e1334,0x9d889c39339c889c,0x3939c39c9c0b5225,0x73232393e39c0b0e,0x3e51dfd51df32727,0x32b3311360063c00,0x8c888c3899c9c91e,0xc39c333c80e35225,0x83c2585381e343f8,0xb0200b62fb8b020,0x5781df3727332f26,0xc80b0b0e589e522e,0xc330b2e8333c0b83,0xfb83a5ffbfb880b9,0xb20b1e280e20823,0xb0b922822a23232,0x51e2558b58851e39,0x822331e28baa0b0b,0x310e313191df2e32,0x36b10e3531356b53,0x33fbb23fccbb2e31,0x5f2e343f3cc85fcc,0xb3e0fbb53fbb1e3a,0x595f1e35337b6e3b,0xea4a0a0a4a0e53e3,0x5aa08082a2ba1a10,0x2b2b82b5500a501e,0xa0e8a882b82b8d7f,0xd50df2cc5f55a3e5,0x3e5a88a1e5a88a2c,0x13e4640400e40e58,0xe4940400e410e4,0x1e55e60e46445404,0xe152e492e412e456,0xa71dfa0a00ea5e51,0xa13230e54a0a0a4a,0x2be7f2bf7f5e5aa8,0xec5a1e51ea2b33ec,0xa3a3aa1e51eaec33,0x7072343030343ce5,0x3501e52b0e382e30,0x7752f2b2b72b5500,0x533e572b72b30e73,0xc770df1c63f37735,0x4b4e575573731e51,0xb10e807711b1b19b,0xb7b84b71177b6b14,0x7771f4b9b5b334b6,0xb4b4b08f4b9b9b4b,0x3f9b9b4b4bd5f4b9,0xb18f4be5f1b4b1b8,0x74bd2f4beaf77884,0x85f4b45f4b7874f8,0x1b01b44b9b71f9b,0x177b4b0707884daf,0xb20bf54b6b4b0807,0x74f771b71b5faf24,0xe9b78727f89b0e7,0x27f1b7774f79b9b7,0x4b1bd4f1bf5f1b88,0xf827f774f774f787,0x403e4640400e4827,0x400e490e480e4140,0x61e55e60e4644540,0x1e152e492e412e45,0x1b0e1c61df1715e5,0xe181e16b0e18110,0x4b638f17d5b1316b,0x450f68f958f148f6,0x93e191128f4b1141,0xe14b0b0b93f0e19,0x640400e4bb9bb119,0xb40400e4140403e4,0x60e464450e420e46,0x5e11e492e412e4be,0x3961df30300e31e9,0x5331313234303034,0xc1e32b78f2b06f8e,0xafc1e3531e52baaf,0x774b9e53e31e5fca,0xb3c1df1b4b1b51df,0xb1a82331a1df14b1,0xb4b80e317b7b4b16,0x2b4b2b16f5b4b6b6,0xfc0f5b4b72f4b26f,0x3f4b88f62f4b4ba3,0xf34b3554b33aa4bb,0x4ba4b3ab60dfa3e2,0x2e095f34b34baafa,0x8fe060065e06006,0x6f5c6464f8f64664,0x982f10b15c5c1913,0xe060062e062e090b,0xe8f6466405fe062,0x17c81e3f7c64640e,0x71180b87c10b146f,0xdf601b064b601b07,0x5c1b16b11b1b6ea1,0xc1b87b81b1bfa1df,0x17715b331b1b1df7,0x609f43e1b01b01b,0xc11b936f5c901b04,0xb0b2b11881b1e3f7,0x7c13f5c185c812b0,0x30636050771123f,0x1dfaa1c5c115c556,0x2b02b177152252b,0x4042b2b052f2b2b,0x82b0b0b1c46f5c5c,0x889910b0b0e178f8,0x6a60500b1df332c,0x952257c887c5560a,0xd7f2b2b02b02b988,0x7c04042c82f2b2b0,0xe80b0b1e7f12b7c,0xe6a8f66e04080b0b,0xe06680e6d3f0e610,0xfe0550e092e0103f,0x6e0405e519104f01,0x6565e06610e6b8f6,0xb7e07c8e056262,0xf17c8129f7cbe060,0xe04080b87c10b114,0x62650e680e639f6e,0x5e00bbe05c4e0562,0x5c5c19149f5c5e06,0xb771b90b959f10b1,0x331b0e10e94110e1,0x13e1b01b00e1b5b,0xf1b119928f4b101b,0xf25f69f56f1199e4,0xf9da7f2d192d9162,0x3e010e040015e0e0,0x40e011411407fe01,0x882c90b99d9e1431,0x10a01a105099332c,0x2e2c52259d882c55,0x2c0439392c2c02c0,0x1ec332c9d0154f40,0x6a8f19330e9331ec,0xf12e401014411060,0x6402e5051180e124,0x69634f611679f146,0x4141441445d0f1e5,0xe51e196f15545541,0x10144110606b8f17,0x21510180e1012e40,0x99f14e8f66145121,0x6a6fa9f6969d6116,0x1414144144660f0b,0x9f2e19d0e144bf14,0xe095e090b99d1e1b,0x940afe030043e010,0xd91911e94a949848,0xaa1c771c1e910b12,0x111c559030339050,0x1c00e1c5225112d,0xd0964f401c041e1c,0x8fc0b0b0ea1a11c2,0x6d3f910b0b0e1fc8,0x4f94409094499060,0x402e5050e4991e12,0x996b6f9616f0f466,0x49441414521f1e56,0x1991e9f955455494,0xb01b0331b771b7e5,0x2a1df0b01b00b4b0,0xf92f1b16b11b1b0b,0x7f1b87b81b1b8a1d,0x1b01b01b11da1df0,0x993130e19904043e,0x3aa1992f91522511,0x9094499060639f93,0x9590e4091e109440,0x62d4f8f669459292,0xd6f6bf6996c6f961,0x449441414631f0b6,0x19912d0e94f9f949,0x1e01e97bf910b12d,0xe670e6056e03d06,0x71df0e680e6c71df,0xf0e05e54e050050d,0x60e066e0cd4e00a,0xcb3b1af0060e060e,0xf66cd00a4f60e03b,0xbbf6560df6bcf68a,0xcd0cd0cd5e5cd55,0xaf560df8af44f0cd,0xe410e410e4046e08,0x40e0410fe090e480,0x42e040e040e040e0,0x41460045e51e10e0,0x10cd5540e094941,0x12af0cd5055090cd,0xe410e4046e05e519,0xfe050e420e48e010,0xe87e1047e0400406,0x90e480e49e046e01,0xe0403fe050e420e4,0x51e95e191042e047,0xbfebab07074c4c57,0xdf0e56ab0bc0ab68,0xfab880f8ab0cf521,0xc4e576e54c55b71d,0x74c74c74c7f21df4,0xeb77eb74c74c7eb7,0xdfebbc80fbc031df,0xb070723eb7eb7131,0x4ab0bc0ab4e6feba,0x880f8abf6febf0e5,0x2e57505d91dfab,0x4c7eb774c774c74c,0xeb77eb54c1e574c7,0xb1e5bc80fbc231df,0x70e5eb7eb7331dfe,0x80840e80707885e5,0x800e817079b88480,0x8778778785828285,0xc776c78878878787,0x5df4f5d431df1e86,0x51e876c76c878788,0xbffb8b08083c3c58,0xcffbf68b09c08b69,0xe5a61df8b7fd78b0,0x31df3c0e58ae53c2,0x3c883c83c3c83c88,0xfb9cfd9c2cf8fb88,0xbfb88a31dffbfb88,0xb4abffb8b08082af,0xf6f821df48b09c08,0x1e5b61df8b1fd18b,0x3c83c83c002e5850,0xc1e58fb883c883c8,0x8fb9cfd9cb31df53,0xb88c31dffb1e5fb8,0x707171e584e5fbf,0x17170747070740e7,0xe7572727579b7707,0x5f6d3cf8c888c06f,0x60e088c88c7e76d0,0x6141df6861e065c0,0x1df004062e012b63,0x70b7441df79734,0x401541df062e01,0x20e490e480e41e04,0x1915e0407fe050e4,0x76067c060e01e95e,0x82b6a60e0041df6,0xf00811641df4062e,0x60e080080b8741d,0xe40400408841df0e,0xe420e40e010e410,0x9897e1be0401fe05,0x3b8d0afee03d1e08,0x1dfcbcb8df21df3b,0xa41df2e0941df083,0xe03bcb3bb41df1e0,0xb0b7e03d202fe023,0x8d2bcb2b8d2b3b2,0x41df9e00b2e00b1e,0xb2e0b8d0b3bcb3bc,0x46e0cb2e0b8d0b3,0x43e045e040e044e,0x92e45e0941df0b9e,0x46e01e95e1911e4,0x43e043e046e040e,0x12e42e0a41df0b9e,0x1b189897e11e40e0,0x1b041401b041411,0x90e181e16b0e1911,0xb01b01b0e171b131,0x41dfc41df1b91b11,0x1101b0404141b1bb,0xb0b0b2b0e1893e19,0x12b1bb9bb1180e12,0x2e10504140304541,0xb02b0e1752251c1a,0x4040b0b8d0b2b02,0x106f882b10b1c0e1,0x42c339882b910b1e,0x598890504940a045,0xb2b02b02b8998522,0x9904042c90b0b8d0,0xb90e890b1f7f12b,0x41df674f7caf8788,0x77878ecf63af0e0f,0x1b7341df772b332b,0x11f7e41df0e783e7,0xf873f10e79b1b5e7,0xf6ccf0e0151df627,0xf882baa2b0e7884a,0x70e8787881b8641d,0x878878a2f8051df7,0x51df14b4b89b1b0e,0x1f11df1b4c1df1b9,0x335b0e70e8077fcf,0xb771f4b9b9b4b75b,0xf1b38f1b251df3e9,0x7888c451df6c351d,0x6ff2f851df651df7,0x3f8cb7f6c786c871,0x1b4241df9b71f9b3,0xfe11df01b00a51df,0xdf0e70e8421df4dc,0xdf2c1f2751df5d41,0x78782e71b71b5f31,0x1b776c79b9b79b9b,0x1b02f1b4cf1b888c,0x8c88c76c76c7879b,0x62b0e02b63732738,0x31df882b4c72bdbf,0xf0e71c7441df1e7e,0xe755731e78b7e41d,0x446010e7c51df1c4,0x406446b8f6c3f767,0xd0b0b1d8c888c4e0,0x667166060e015e01,0x63e062b6360099f1,0x600e1261df8c1600,0x446a8f698f76744,0xe052253cf994cf3e,0x9f1667166060e013,0x61df063e0f0f6867,0x1b79541df6b6b713,0x79b078807b079b97,0xda7c51df77887b87,0xb9b079b71b71b7ae,0x9b79b879b80708f9,0x1b161df79b9b79b,0xc88261df8c01b48f,0x71b12f1b361df1b8,0xf87f561df461df0e,0x933843f8c8c88c26,0x5f7a7552b8892c2c,0x52258c888c557aab,0x2c2b2b02b02b8338,0x8c8c1ec12b06062c,0xb6a8a28a8330e833,0xdf772bcbf62b0e02,0x741df1e83c82b531,0xa3e8ab8051df82c8,0xe8d61df2c4e8558,0x639f62bf86844609,0x6c116c2e040644,0xe060e095e00d330d,0x2b6a6c6f96688660,0x71df96c62e060600,0xf6d8f86844600e93,0x1df114cf1e0446d3,0x60e093e052250043,0x6f966886634f6760,0xb7b89471df063e0b,0x89b181b81841df7,0x176b1879b071706b,0x1b83b0f38d61df88,0x7d5f9b9b079b71b7,0x9b79b9b79b779b70,0x1b58f01b271df79b,0xdf1b6c77371df6c0,0x1df0e81b15f1b471,0x76c72f97f671df57,0x11c1c1aa755f6c6c,0xc55833baf338552b,0x2b02b5225776c116,0xc1c06062b2b7aa70,0x76c6c77fc882baa1,0x6381df65600b07aa,0xb0deb77eb62e0665,0xe0941df8e02cfcbc,0xd6f0e680e61e06b,0x71dfeb1e060e061e,0xf60d44503eb7cb7f,0x4062e04465653b1d,0xb31df990deb11eb,0x60e0600b32e00b5e,0x6c81df265566bf68,0x663e06060055662,0xb0d70b7ebeb081df,0x81df65600b0cb0b0,0xf3b3b1d62e066564,0x1df8e0fb88fb031d,0x6f0e670e606be0a4,0x1dffb0065e061e0a,0x1d44500b3bfb8818,0x62e04465654b1df6,0xb88fb231df111d40,0x600b0b2e00b5e0f,0x1df2655600a9f676,0x3e060e06556626d8,0xb0b1dfb281df066,0xb9b10f9b80b8fb3b,0x44f1af1bf81df1b5,0x55b981df581df55b,0xeb7eb75b0cf921df,0x1dffb8fb85b131df,0xe9b71b7b41df1ba3,0x9b779b7079b9b070,0xb6e71df79b879b87,0xf71dfeb01b668f01,0xb88181dffb1beb77,0x7788eb82e70e81bf,0x5b1b5c1df1b5b133,0xc1df4b5b55b52af1,0xb5bf6f1cf5b54b50,0x5b331dfeb5b16b15,0x7c31dffb5b87b85b,0x9b09b09b9bc41df7,0xf0606710f39b371e,0xb5bfb281dfeb081d,0xdf555b77881b22f1,0x32f203fe81df2681,0xeba75b78eb87555b,0x3fbfb385b765faeb,0xfe05e50500508a5f,0x1f57f01ff81df04,0xb40b08b09c40b0e2,0xfd21df1313e51df8,0x2b58b080852be21d,0x80b0b08280e200fb,0xe8fb88333c0b83c,0x870f23c0e2fb2bfb,0x220bfb880b9c330b,0x233fb83191dffb0b,0xbc40b0e288282a32,0xab070752b40b0ab0,0x31df8a8af61dfab5,0x70e200eb2b731df6,0xeb70b74c70b0b072,0xe2eb2b7a74ceb0e7,0xbeb770b741f24c0,0x1dfeb0b220bbc0ba,0x22a772723eb7a729,0x6061df65066e040a,0x680e6171df0e610e,0x2e060051f20ffe06,0x1223191591df7e06,0xe0891df03fe0922a,0xa3a91df7e0991df2,0x11acf71a22a32233,0x1df683f6251df09f,0x4fe71df9271df116,0x12d919d1101b0e1b,0x14140a1df4b15b13,0x91df0e191f91df2e,0xbb1190e1a3f0b0be,0x461e4046400e4bb9,0xe420e494412e4be6,0x1e95e10e40b7e450,0x606064044064044,0x46b1e40660660606,0xe40b3e480e40e01e,0x110e43440e01e413,0xe911e96e13a1df9,0x51df136f0e91149f,0xe9371df91be5f1b3,0xfbb1bf71df081df1,0x107b0916b6b11b61,0xa9199817b8991098,0x109915a1df091991,0xdf91991193a1df91,0xbb4a1df0e19916a1,0x59f899bb1e988fbb,0xb0d0c5f00d82f98,0x59494aa94542c933,0xa2957bf9987b8995,0x49400d0493395592,0x933991ec1ec33990,0x891df05fe09330e,0x34354f9f9490b45e,0x331316a1df300b05,0x7a1df01e312e0131,0xb80e0b14fe042e0,0x5be03e5455bf0b8,0x92f192f18a1df92f,0xe989114117fe07e5,0x19909de059292950,0xf1e11e912d12d919,0x1b451df1e3f2e129,0xdf1e1261df11b18f,0xbc2fbb1b181df281,0xb1e100e106b02e11,0xe1aa1df02e133e16,0x1df4e13a1df0e100,0xbbbb9a1df191e1ba,0x1114f711bb1e1b3f,0x110b1d063f01d46f,0x30e1551414331454,0x51232151c1b9f0e1,0x11a0e1041401d045,0xb3e1fc88fc10b10b,0x42e0991df05fe010,0x40b540e04bf1410b,0xa91ba1dfa00b050b,0x1e0ca1df010b10b1,0x1fe04082e090b90b,0xe089f0b10b10e0b1,0xdf07f05be03e5450,0x717e507f07f99da1,0x61df0f5f04cf104f,0x411e1f5b9471df13,0x6f14141c1df4b141,0x196f0e16b0e124f6,0x4041b1e9f9117b81,0x152250e191132e10,0x46400e433a1190e,0xe413e466227e61e4,0xe42404540400e410,0x24e10e424496e400,0xe4046400e4922912,0x540403e466227e61,0xe4240490e480e4,0x2e1910e423e412e4,0xdf0b06fe09229122,0x10e410e4043e0091,0x406fe090e480e4,0x124fe092291222e1,0x12121510e03e1410,0x619fe099d99d7e15,0x6563bf0e680e68e0,0x15c1fa1df5c56262,0x9af0b1df15c15c5c,0x6be0613fe09af42f,0x26560e0c8f0e610e,0xc7c881b1df7c5626,0xc47fc7f47f2b1df7,0x51df71bf75b87c87,0xfec461df2beaf2b6,0xb11b1c4f5bfc571d,0x6f93f5b1dfe91df1,0x3fc9a1dfec4a1df5,0x33aa4b4b0e30ea23,0xca3554b36b1df34b,0xb01b00e1b33aa3ae,0xdf4b11e1b71b70e1,0x5a1df4b901b010a1,0x1b1aa1df4b10e1b9,0x5f4b5b1df1141199,0x16b91817b1b7b4b3,0xb1b75f4b19a60df9,0xf4b1b335b1e186b6,0xa1b31b01b00e1b53,0xb3737a91df31b31b,0x901b0400bf91df49,0x1ba1dfa1336a1df3,0x5225113931b3131a,0x3003bb1df3ab1df,0xf1e3193319cf34b0,0xdf3a336b3131cb1d,0x851df117b3833db1,0x71df3561dfad4b4b,0x737b91df3681dfa6,0x1abb3bb69f0b4b0b,0x6b1df34b0e3a1b13,0xa2e3a0e3534b3223,0x36b1e3a18336b313,0xf3f84f0b3381310e,0xe300e303e51df30b,0x322781df3fcaafc1,0xb76f2e303430340e,0x3530e23223fc0ba0,0x3fc3531e25353831,0xf14664322331e22e,0x661df1061106061d,0x1df3696771df6116,0x4401440144632288,0x1424d9f141141441,0xe180e18b1df10e4,0x1e21191e15102025,0x3075372b70b32231,0x37a72b73772b7075,0x730343034373222b,0xe232231c0ba0b37,0x2003250e380e32b3,0x224d272373735770,0xca1df17fe0322377,0xe380e3bb1df38e0,0x131cb1df35140e25,0xf94f0b322311e233,0xf61dfaec33ec0b19,0x22a81df2ea00ea0a,0x40b0a40bec330baa,0x220bc9fa0baa0b0a,0xaa3eca135a135a0b,0xa5a1e25a0e232233,0x616761df4664a1e2,0x1df9069906171df9,0x6a22b81dfa699697,0x944094486f14194,0x8b1df99424944944,0x1223119119119911,0x91e29590202590e4,0xa085a8332b82b80b,0xa222ba8a882b8085,0xa40b0a40b2c330b8,0x32ba0b220ba880b0,0xe23223383a13aa1,0xd282a5880200a25a,0x7a1df09fe08822b,0x13aa13bb1dfa04fe,0xe032233a93db1dfa,0xe091e2a5940e25a0,0x1e300fe062e060bf,0x82e2a2e212e232e2,0x121e100fe0110fe0,0xe2a2e252425212e2,0x1e304fe030cfe082,0x5292e29212e232e2,0x72e2729e70e05242,0x2e21e0b1e700e202,0xe2721e7a70242024,0x82e2a2e252025202,0xe2821e81e31e80e2,0xe21e81e300e20282,0x232e23e302420242,0x252025202e28212e,0xf2696a616346640e,0xe202691df2e2c81d,0x244a9490b4141400,0x131a302440244244,0x2a252025202e2323,0x1634661e482e2a2e,0xdf2e2d81df2696a6,0x431413400e202791,0x2440244244244949,0x2e232e2321331330,0xe452025202e2a21,0xe81df21ea1e31e0b,0xe300e202c91df2e2,0x302420242e21e0b1,0xa250e25232e2321e,0xe00e250e2526b2e2,0x1f57f01f5c1df10f,0x5e50]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_x_7 := toC16 s31_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_n_7 : 164 = s31_d_7.length := by decide +kernel
def s31_d_8:=[[w21,w0,w2,w1,w3],[w21,w0,w2,w1,w3,w4],[w41,w0,w2,w1,w3,w4],[w33,w0,w2,w1,w3,w4],[w34,w0,w2,w1,w3,w4],[w16,w0,w2,w1,w3,w4],[w26,w0,w2,w1,w3,w4],[w28,w0,w2,w1,w3,w4],[w37,w0,w2,w1,w3,w4],[w15,w0,w2,w1,w3,w4],[w10,w0,w2,w1,w3,w4],[w9,w0,w2,w1,w3,w4],[w8,w0,w2,w1,w3],[w8,w0,w2,w1,w3,w4],[w0,w17,w2,w1,w3,w4],[w0,w12,w2,w1,w3,w4],[w0,w14,w2,w1,w3,w4],[w0,w2,w6,w1,w3,w4],[w0,w2,w48,w1,w3,w4],[w0,w2,w1,w7,w3,w4],[w0,w2,w1,w3,w4,w89]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_8 : LevelN true s31_T 8 s31_d_8 := levelStep_fast (nl := 164) (nx := s31_x_7) (decHints s31_P 1222 [0xf10f00a4f0c60f0c,0xbdbda2fb4f4d4dc1,0xc00c00c00c1e0c2f,0xbd021f04d0b2f00,0x3d20e54dbd4d70f,0x6b26b3ed24bf0b1e,0xfa7b27ba50f27bf3,0xc00c0300c4e09b,0x300b51e060f50c5,0xc0f20031f500b00b,0x24d251f53a341f00,0xf2bd261f54d5d1f,0x5459f61e03d4bd5d,0x46bf16b46b1e1f45,0x2e0e6f97b47b9f1f,0xd4f01077fcd00cd,0xf4f40c0f20e4f509,0x67f04005f4c4f040,0x522519102f51e054,0xf87f0204ced25225,0xb9f0b0200be1f249,0xbfa7b27ba22f20e5,0xb0bd2f4c0b6b6b28,0xf2f54caa25f6b336,0xba0b6b336b5d1f22,0x6b397f6b5225e2f0,0x522556b56b2556b3,0x239faaf0203c50f2,0x2f2a9f0b0200bf1f,0xb20e5d6f36b26b32,0x335f0b03f3c0b7b7,0xd0f2245f51e7b3c3,0x52251e7b32f330b5,0xe522537b7b313f7b,0xe06b6e057b57b20,0xe0f0f0e07b0e0d9f,0x43f04fe050e00af0,0x7c5c42f5e0a5f2e0,0xcb5f5cd2f5c53f5c,0x7b0e06bae07c03f7,0x50e0bcf0e0c9f0e0,0x4f5e0baf06b0afe0,0x2f16b16b16b16b0c,0xe06bbe09d32f9d5,0xe0bbf0e07b0079f,0xe07b7e073f05fe05,0x2d71f7b997b067f1,0x6bbe097b97b2de2f,0x9f0e07b0e086f0e0,0x92fd5f50efe05009,0x93f4e05e592f07f,0x7b0e006f0e06b0e,0x16f01fe03d0e050e,0x72f2e026f3e062f,0xf10b188f191a3f5e,0x3f68f0c6b790b9b3,0x3f9cf0e0faf71e09,0x5b8f58f77b8c7b7c,0xc3e057ed11f1af7,0xc0c00c00c006b7,0xc8f007006b00c0c,0xd3f6b077f0d8f08c,0xce8f76b76b6b76b7,0xf78f0c7b0c8c35f8,0x8c3f98feaf81e006,0xf8f0e028f86b6c6b,0x1e05850fb0f44f85,0x7b0c0c0e00c00c,0x6c009f00c0c00c0c,0xd4f036f008007b0,0x6ce3f7b7b8882f7b,0x60f0c87b87b6c25f,0xb5dafe5f02bf050c,0x62f038f5fb50bf5e,0xc00c00c00c0c0e0,0xf0fb019f0eb046f0,0x50550c55ebfbeb29,0xe5f5f18f55003af0,0xe57b0e51bf0e56b0,0xc0c0e016f1e048f0,0xc550e00c00c00c00,0x4f0eb0f3f0060f50,0xf00e4f500550fb00,0x2f5eb0e5ebfbeb14,0x93f45545f5fb2e5f,0x3f0026f0e0e7f600,0xf3f09009f0106b04,0x6b6b40b2f0b046f,0x83f97b47b956f40e,0x50be1f42af0b54,0x3f04069f4006b46b,0x66f6b0f4f476f047,0x924f16b16b6b16b1,0xe0c5f60006f490b,0xb010c8f0a5f0072f,0x21f0b019f04f0907,0x6b46b156f47b7b40,0xf4cbf0b540e0caf1,0xbaf04069f450bf1,0x5f489f04007b47b0,0x196f17b9134f7b00,0x7f5005497b97b10b,0x9036f010d8f3e0d,0x55412f54031f5055,0x5547b55463f5546b,0xe040404040e008f,0x3f5e5191a6f00545,0x9bc3fa8f9b42f9ba,0xbd3f6b09b75fc7f0,0xf14f1e7b82f7b1e6,0xf3bf9b70f41f9b29,0xf7f23f95f0e9f56,0x7b34f7b1e6b66f6b,0x6bd5f02f5bfa6f1e,0xdbfc6f5b6f1e6b7b,0x7b2e6b533f22f15f,0x13f1e7b6b97f3e6b,0xe52b53f2b88f7b,0xbe3f6b336b0565f5,0x501e551f1e52bfc2,0xfc96f6b336b0585f,0x57b0e56b3e571ffc,0xb536b36b0e5e0f0e,0x8f2bb5f2bb3f6e56,0x5a7f500e52bec2be,0xc24f561f1e51e7b0,0x5b7f500e552fece,0xb5555f56b4e51e7b,0x2e57b1e57b3e51e7,0x6f00c4e0acf05fe0,0xbf4e053e089f2e07,0xb2e0f9f052253a35,0xf07b2e0abf052256,18]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
def s31_x_8 := toC16 s31_d_8
theorem s31_n_8 : 21 = s31_d_8.length := rfl
def s31_d_9:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_9 : LevelN true s31_T 9 s31_d_9 := levelStep_fast (nl := 21) (nx := s31_x_8) (decHints s31_P 42 [0xb0cd0f0ca2f0cd1f,0xf21f0c7b0c60f0c6,0x6b31f0ca4f3d0cb2,0xf50f7b7b10fb0f6b,0x6b41fc0fc1f61f70,0x4f6b11f6b51f6b7b,0x7bed7bb]) s31_cfg s31_l_8 s31_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 10 := lowSearch s31_B s31_l_9 (by decide +kernel)

def s32_T : Nat := 1076060007078751968
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s32_B s25_B s25_L (by decide +kernel)
def s32_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,25,26,27],[0,1,2,3,4,8,12,16,20,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [32,64,128,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728]
def s32_QM : List Nat := [1,2,4,8,16,256,4096,65536,1048576,16777216,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_6:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0x1bfe0]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 863278187494963952
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,24,26),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s33_B s16_B s16_L (by decide +kernel)
def s33_Z : List SliceD := [(3689348814741910323,7,[0,2,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[4,5,6,7,9,11,12,13,14,15,17,19,20,21,22,23,24,25,27],[0,1,2,3,8,10,16,18,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [16,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,16777216,33554432,134217728]
def s33_QM : List Nat := [1,2,4,8,256,1024,65536,262144,67108864,268435456,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_7:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x20fe0]) s33_cfg (LevelN_nil true s33_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 12153218958864476224
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (71777214294589695,7,[0,4,2,1],false) := mkSlice (w := 0) s34_B s24_B s24_L (by decide +kernel)
def s34_Z : List SliceD := [(71777214294589695,7,[0,4,2,1],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[6,11,13,14,15,19,21,23,27,29,31],[0,1,2,3,4,5,7,8,9,10,12,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [64,2048,8192,16384,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def s34_QM : List Nat := [1,2,4,8,16,32,128,256,512,1024,4096,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_7:=[[w0,w2,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0x1afe0]) s34_cfg (LevelN_nil true s34_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def stop_T : Nat := 872568755549958304
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,1,5),(3,4,12),(4,3,19),(5,3,35)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,10,[3,1,2,4,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214294589695,10,[0,1,4,5,2],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446462603027742720,9,[1,0,3,2,5],false) := mkSlice (w := 16) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,9,[1,0,3,2,4],false) := mkSlice (w := 32) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (12297829382473034410,8,[1,3,2,4,5],false) := mkSlice (w := 1) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1085102592571150095,8,[1,4,5,0,3],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (14757395258967641292,7,[0,3,2,4,5],false) := mkSlice (w := 2) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (47851476196393130,7,[1,2,4,5],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (6148820867675914240,7,[3,1,2,5],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (6148914689804861440,7,[3,1,2,4],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (71776119077928960,7,[0,1,5,2],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (71777214277877760,7,[0,1,4,2],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (361700864190383365,7,[1,3,4,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (17361641481138401520,6,[0,3,1,4,5],false) := mkSlice (w := 4) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (6124988953138320640,6,[1,2,4,5],false) := mkSlice (w := 8) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4919131752989213764,6,[3,2,4,5],false) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (57421771435671756,6,[0,2,4,5],false) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3689292520605548544,6,[2,0,3,5],false) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (3689348813882916864,6,[2,0,3,4],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (18446462598732840960,6,[2,3,0,1],true) := mkSlice (w := 48) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4222189076152335,6,[0,4,5,1],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1229782938247303441,5,[2,4,5,3],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (2459565876494606882,5,[2,3,4,5],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (723401728380766730,5,[1,4,5,3],false) := mkSlice (w := 1) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (5787213827046133840,5,[3,1,4,5],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (3472328296227680304,5,[0,3,4,5],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (67555025218437360,5,[0,1,4,5],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1085086035472220160,5,[1,0,5,3],false) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (17361376567555522560,5,[0,3,1,5],false) := mkSlice (w := 20) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (17361641477096079360,5,[0,3,1,4],false) := mkSlice (w := 36) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (38281180957114504,5,[2,4,5],false) := mkSlice (w := 3) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (4899991162510656512,5,[2,4,5],false) := mkSlice (w := 10) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (1157442765409226768,4,[3,4,5],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (13511005043687472,4,[0,4,5],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (1229764173535182848,4,[2,5,3],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (2459528347070365696,4,[2,3,5],false) := mkSlice (w := 17) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (361695345157406720,4,[1,3,5],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (5787125522518507520,4,[3,1,5],false) := mkSlice (w := 20) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (3472275313511104512,4,[0,3,5],false) := mkSlice (w := 20) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (14355223815585792,4,[5,2,0],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (67553994426286080,4,[0,1,5],false) := mkSlice (w := 20) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (1229782937960972288,4,[2,4,3],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (2459565875921944576,4,[2,3,4],false) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (361700864106168320,4,[1,3,4],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (5787213825698693120,4,[3,1,4],false) := mkSlice (w := 36) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (3472328295419215872,4,[0,3,4],false) := mkSlice (w := 36) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (14355442855575552,4,[4,2,0],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (67555025202708480,4,[0,1,4],false) := mkSlice (w := 36) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (6148820866244280320,4,[2,1,3],true) := mkSlice (w := 48) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (1085086035219578880,4,[3,0,1],true) := mkSlice (w := 48) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,10,[3,1,2,4,5],false),(71777214294589695,10,[0,1,4,5,2],false),(18446462603027742720,9,[1,0,3,2,5],false),(18446744069414584320,9,[1,0,3,2,4],false),(12297829382473034410,8,[1,3,2,4,5],false),(1085102592571150095,8,[1,4,5,0,3],false),(14757395258967641292,7,[0,3,2,4,5],false),(47851476196393130,7,[1,2,4,5],false),(6148820867675914240,7,[3,1,2,5],false),(6148914689804861440,7,[3,1,2,4],false),(71776119077928960,7,[0,1,5,2],false),(71777214277877760,7,[0,1,4,2],false),(361700864190383365,7,[1,3,4,5],false),(17361641481138401520,6,[0,3,1,4,5],false),(6124988953138320640,6,[1,2,4,5],false),(4919131752989213764,6,[3,2,4,5],false),(57421771435671756,6,[0,2,4,5],false),(3689292520605548544,6,[2,0,3,5],false),(3689348813882916864,6,[2,0,3,4],false),(18446462598732840960,6,[2,3,0,1],true),(4222189076152335,6,[0,4,5,1],false),(1229782938247303441,5,[2,4,5,3],false),(2459565876494606882,5,[2,3,4,5],false),(723401728380766730,5,[1,4,5,3],false),(5787213827046133840,5,[3,1,4,5],false),(3472328296227680304,5,[0,3,4,5],false),(67555025218437360,5,[0,1,4,5],false),(1085086035472220160,5,[1,0,5,3],false),(17361376567555522560,5,[0,3,1,5],false),(17361641477096079360,5,[0,3,1,4],false),(38281180957114504,5,[2,4,5],false),(4899991162510656512,5,[2,4,5],false),(1157442765409226768,4,[3,4,5],false),(13511005043687472,4,[0,4,5],false),(1229764173535182848,4,[2,5,3],false),(2459528347070365696,4,[2,3,5],false),(361695345157406720,4,[1,3,5],false),(5787125522518507520,4,[3,1,5],false),(3472275313511104512,4,[0,3,5],false),(14355223815585792,4,[5,2,0],false),(67553994426286080,4,[0,1,5],false),(1229782937960972288,4,[2,4,3],false),(2459565875921944576,4,[2,3,4],false),(361700864106168320,4,[1,3,4],false),(5787213825698693120,4,[3,1,4],false),(3472328295419215872,4,[0,3,4],false),(14355442855575552,4,[4,2,0],false),(67555025202708480,4,[0,1,4],false),(6148820866244280320,4,[2,1,3],true),(1085086035219578880,4,[3,0,1],true)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(17,[]),(13,[]),(18,[]),(6,[]),(15,[]),(28,[]),(16,[]),(5,[]),(19,[]),(25,[]),(12,[]),(24,[]),(29,[]),(2,[]),(38,[]),(3,[]),(27,[]),(26,[]),(49,[]),(22,[]),(8,[]),(37,[]),(14,[]),(31,[]),(21,[]),(40,[]),(32,[]),(45,[]),(4,[]),(0,[]),(9,[]),(34,[]),(10,[]),(1,[]),(36,[]),(33,[]),(35,[]),(30,[]),(11,[]),(39,[]),(47,[]),(6,[(0,3,4)]),(23,[]),(44,[]),(42,[]),(20,[]),(7,[]),(41,[]),(43,[]),(2,[(1,0,3)]),(48,[]),(3,[(1,0,3)]),(31,[(0,1,2)]),(2,[(3,0,4)]),(2,[(3,3,4)]),(2,[(1,0,3),(0,5,4)]),(3,[(3,0,4)]),(2,[(0,3,4)]),(12,[(0,2,3)]),(3,[(1,0,3),(0,5,4)]),(46,[]),(16,[(0,2,3)]),(1,[(2,1,4)]),(3,[(0,3,4)]),(3,[(3,3,4)]),(4,[(0,3,4)]),(0,[(2,1,2)]),(30,[(0,1,2)]),(33,[(0,1,2)]),(1,[(0,1,2)]),(1,[(0,1,3)]),(8,[(3,1,3)]),(1,[(2,2,4)]),(1,[(2,3,4)]),(5,[(3,0,1)]),(5,[(3,0,2)]),(10,[(3,1,2)]),(0,[(0,1,3)]),(0,[(0,1,4)]),(0,[(3,2,3)]),(0,[(3,2,4)]),(1,[(0,2,3)]),(2,[(3,0,3)]),(32,[(0,1,2)]),(2,[(0,3,4),(3,0,4)]),(0,[(0,3,4)]),(8,[(0,1,3)]),(2,[(1,0,3),(3,1,5)]),(3,[(0,3,4),(3,0,4)]),(0,[(1,1,2)]),(1,[(0,1,4)]),(1,[(0,2,4)]),(1,[(0,3,4)]),(3,[(3,0,3)]),(6,[(0,2,3)]),(6,[(0,2,4)]),(8,[(1,1,2)]),(8,[(3,2,3)]),(10,[(0,2,3)]),(1,[(0,2,3),(2,1,4)]),(1,[(2,1,4),(0,1,2)]),(1,[(2,1,4),(0,1,3)]),(1,[(1,1,4)]),(1,[(3,1,2)]),(1,[(3,1,3)]),(9,[(3,1,3)]),(11,[(3,1,2)]),(1,[(0,1,3),(0,1,2)]),(1,[(0,2,3),(0,4,5)]),(1,[(0,2,3),(1,1,4)]),(1,[(0,2,3),(3,1,5)]),(1,[(0,2,4),(3,1,3)]),(1,[(0,3,4),(3,1,2)]),(2,[(1,0,3),(3,0,4)]),(3,[(1,0,3),(3,1,5)]),(1,[(0,2,3),(3,1,5),(0,4,5)]),(4,[(2,0,2)]),(9,[(1,1,2)]),(10,[(1,1,3)]),(0,[(0,3,4),(1,1,2)]),(0,[(0,3,4),(3,2,3)]),(0,[(0,3,4),(3,2,4)]),(0,[(0,3,4),(3,2,5)]),(1,[(0,2,3),(0,1,2)]),(1,[(0,2,3),(0,1,3)]),(1,[(0,2,3),(0,1,5)]),(1,[(0,2,3),(3,4,5)]),(1,[(0,2,4),(0,1,3)]),(1,[(0,3,4),(0,1,2)]),(1,[(2,1,4),(3,5,2)]),(1,[(2,1,4),(3,5,3)]),(1,[(0,2,3),(3,1,5),(3,4,5)]),(1,[(2,1,4),(3,5,2),(0,6,3)]),(1,[(3,4,2),(0,2,3),(3,1,6)]),(1,[(3,4,3),(0,2,3),(3,1,6)]),(5,[(0,0,1)]),(5,[(0,0,2)]),(7,[(0,2,3)]),(8,[(0,2,3)]),(12,[(3,0,2)]),(12,[(3,0,3)]),(38,[(1,1,2)]),(0,[(0,1,3),(1,5,2)]),(0,[(0,1,4),(1,5,2)]),(0,[(3,2,3),(3,5,4)]),(0,[(3,2,4),(3,5,3)]),(1,[(0,1,2),(1,5,4)]),(1,[(0,1,2),(3,5,3)]),(1,[(0,1,3),(1,5,4)]),(1,[(0,1,3),(3,5,2)]),(1,[(0,2,3),(0,1,4)]),(1,[(0,2,3),(2,2,4)]),(1,[(0,2,3),(2,3,4)]),(1,[(1,1,4),(0,1,2)]),(1,[(1,1,4),(0,1,3)]),(1,[(1,1,4),(0,5,2)]),(1,[(1,1,4),(0,5,3)]),(1,[(2,2,4),(3,1,3)]),(1,[(2,3,4),(3,1,2)]),(1,[(3,4,2),(3,5,3)]),(1,[(3,4,3),(3,5,2)]),(3,[(1,0,3),(3,0,4)]),(1,[(0,1,2),(0,2,3),(0,4,6)]),(1,[(0,1,3),(0,2,3),(0,4,6)]),(1,[(0,2,3),(0,1,5),(0,4,5)]),(1,[(1,1,4),(0,2,3),(0,5,6)]),(1,[(1,1,4),(0,5,2),(0,2,3)]),(1,[(1,1,4),(0,5,3),(0,2,3)]),(1,[(2,1,4),(0,2,3),(3,1,6)]),(1,[(2,1,4),(0,2,3),(3,5,6)]),(1,[(3,1,2),(3,4,3),(3,6,2)]),(1,[(3,1,3),(3,4,2),(3,6,3)]),(1,[(3,1,4)]),(36,[(3,0,2)]),(43,[(3,0,2)]),(0,[(0,3,4),(1,2,5)]),(0,[(0,3,4),(2,1,2)]),(0,[(1,1,2),(0,1,3)]),(0,[(1,1,2),(0,1,4)]),(0,[(1,1,2),(0,5,3)]),(0,[(1,1,2),(0,5,4)]),(1,[(0,1,4),(3,5,2)]),(1,[(0,1,4),(3,5,3)]),(1,[(0,2,3),(3,1,4)]),(1,[(0,4,2),(2,1,5)]),(1,[(0,4,2),(3,5,3)]),(1,[(0,4,3),(2,1,5)]),(1,[(0,4,3),(3,5,2)]),(1,[(2,1,4),(0,5,2)]),(1,[(2,1,4),(0,5,3)]),(1,[(2,1,4),(3,1,2)]),(1,[(2,1,4),(3,1,3)]),(1,[(3,1,2),(0,1,3)]),(1,[(3,1,2),(1,5,4)]),(1,[(3,1,2),(3,5,3)]),(1,[(3,1,3),(0,1,2)]),(1,[(3,1,3),(1,5,4)]),(1,[(3,1,3),(3,5,2)]),(2,[(0,3,4),(1,0,5)]),(4,[(0,3,4),(3,2,3)]),(4,[(0,3,4),(3,2,4)]),(4,[(0,3,4),(3,2,5)]),(0,[(1,1,2),(0,3,4),(0,5,6)]),(0,[(1,1,2),(0,5,3),(0,3,4)]),(0,[(1,1,2),(0,5,4),(0,3,4)]),(1,[(0,1,2),(3,5,3),(0,4,3)]),(1,[(0,1,3),(3,5,2),(0,4,2)]),(1,[(0,2,3),(0,1,3),(0,1,2)]),(1,[(0,2,3),(1,1,4),(0,1,2)]),(1,[(0,2,3),(1,1,4),(0,1,3)]),(1,[(1,1,4),(0,1,2),(3,6,3)]),(1,[(1,1,4),(0,1,3),(3,6,2)]),(1,[(1,1,4),(0,2,3),(0,1,6)]),(1,[(2,1,4),(0,5,2),(3,6,3)]),(1,[(2,1,4),(0,5,3),(3,6,2)]),(1,[(2,1,4),(3,5,2),(3,1,3)]),(1,[(2,1,4),(3,5,3),(3,1,2)]),(4,[(3,2,3)]),(4,[(3,2,4)]),(9,[(3,2,3)]),(45,[(1,1,2)]),(49,[(3,1,2)]),(0,[(0,3,4),(2,1,5)]),(0,[(3,2,3),(3,5,1)]),(0,[(3,2,4),(3,5,1)]),(1,[(0,2,3),(1,4,5)]),(1,[(0,2,3),(2,1,5)]),(1,[(3,1,4),(3,5,2)]),(1,[(3,1,4),(3,5,3)]),(1,[(3,4,2),(3,5,1)]),(1,[(3,4,3),(3,5,1)]),(2,[(0,3,4),(1,5,2)]),(0,[(1,1,2),(0,1,3),(0,5,4)]),(0,[(1,1,2),(0,1,4),(0,5,3)]),(1,[(0,1,4),(3,5,2),(0,2,3)]),(1,[(0,1,4),(3,5,2),(0,6,3)]),(1,[(0,1,4),(3,5,3),(0,2,3)]),(1,[(1,1,4),(0,1,2),(0,5,3)]),(1,[(1,1,4),(0,1,3),(0,5,2)]),(1,[(3,1,4),(3,5,2),(0,2,3)]),(1,[(3,1,4),(3,5,2),(3,6,3)]),(1,[(3,1,4),(3,5,3),(0,2,3)]),(1,[(3,1,4),(3,5,3),(3,6,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[15,19,21,23,27,30,31,35,37,39,43,46,47,49,51,52,58,59],[11,17,22,33,38,50,53,54,57,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32768,524288,2097152,8388608,134217728,1073741824,2147483648,34359738368,137438953472,549755813888,8796093022208,70368744177664,140737488355328,562949953421312,2251799813685248,4503599627370496,288230376151711744,576460752303423488]
def stop_QM : List Nat := [2048,131072,4194304,8589934592,274877906944,1125899906842624,9007199254740992,18014398509481984,144115188075855872,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 243 243 1023 18 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,2,1,5,3,4,9,14,6,18,8,12,11,7,10,21],[25,16,23,17,27,26,13,20,15,52,19,35,40,36,32,31],[34,24,28,22,41,30,43,37,49,51,48,55,38,54,53,56],[44,39,50,29,47,57,62,68,59,63,64,58,33,42,69,70],[248,249,65,71,72,73,245,45,60,61,81,247,250,251,261,66],[74,84,254,255,259,267,67,75,82,88,108,115,125,165,246,260],[270,83,86,87,99,100,101,111,112,244,253,258,266,268,271,272],[274,77,78,89,90,93,95,97,103,104,107,109,110,122,243,252],[257,263,269,299,312,76,79,80,85,91,92,102,113,114,123,124],[126,127,128,129,130,131,132,133,134,148,157,158,170,171,256,262],[264,265,282,286,287,293,331,94,98,116,120,121,147,149,153,154],[155,156,161,162,163,164,166,167,168,169,273,275,276,277,283,284],[291,294,296,298,300,301,307,308,313,314,320,322,323,324,332,337],[343,344,105,119,141,142,143,144,145,146,150,151,152,159,160,188],[189,190,191,192,193,194,195,196,197,205,206,207,208,209,210,211],[212,213,214,215,216,279,280,281,285,288,292,295,297,302,303,304],[305,306,309,310,311,316,317,318,319,321,325]]
def stop_d_6:=[[w130,w14,w1,w55,w3,w11],[w130,w27,w1,w45,w3,w11],[w0,w14,w27,w1,w152,w11],[w0,w14,w65,w71,w3,w11],[w0,w14,w1,w226,w3,w11],[w0,w27,w65,w66,w3,w11],[w0,w27,w1,w225,w3,w11],[w14,w1,w55,w3,w127,w11],[w27,w1,w45,w3,w127,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 168 [0xcb4b4b555c5c5b4b,0x554c4c2c4c7b7bcb,0xfcfc7b7bacac4c4c,0x96b96b96b97b5c5c,0x4b97b6b6b0e97b2e,0x730094b4b5b0e34b,0xb93a1e35b0e9390e,0x44774b5bcbcb395,0x1c0e0bbc4c97b91e,0x90b90e70b009bc1c,0x91c90baa0e0b6d0e,0xe044771c1cacac0b,0x4b555b5d5c5d7b91,0xcb5d5d5beb5b5d1e,0x7beb7b7b5b4b4bcb,0x2c6d1c4c2c551e2c,0x4cacac2c2c6deb2c,0x7beb7b7b6d4c]) stop_cfg (LevelN_nil true stop_T 5) rfl rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 9 = stop_d_6.length := rfl
def stop_d_7:=[[w232,w40,w2,w1,w3,w4,w5],[w24,w0,w2,w71,w3,w11],[w31,w0,w2,w66,w3,w11],[w75,w0,w2,w65,w151,w3,w4,w5],[w40,w2,w1,w88,w3,w11,w4,w5],[w40,w2,w1,w88,w3,w4,w5],[w40,w2,w1,w45,w3,w11,w5],[w40,w2,w1,w55,w3,w11,w4],[w0,w430,w1,w3,w4,w5],[w0,w431,w1,w3,w4,w5],[w0,w107,w2,w1,w152,w4,w5],[w0,w107,w1,w183,w3,w4,w5],[w0,w14,w27,w65,w1,w3,w11],[w0,w14,w2,w1,w152,w11,w5],[w0,w14,w1,w183,w3,w11,w5],[w0,w14,w1,w55,w3,w11],[w0,w14,w1,w71,w3,w11],[w0,w27,w2,w1,w152,w11,w4],[w0,w27,w1,w45,w3,w11],[w0,w27,w1,w183,w3,w11,w4],[w0,w27,w1,w66,w3,w11],[w0,w2,w278,w1,w3,w11],[w0,w2,w279,w1,w3,w11],[w0,w2,w65,w151,w3,w4,w5],[w0,w2,w65,w227,w3,w4,w5],[w0,w2,w65,w66,w3,w11,w5],[w0,w2,w65,w71,w3,w11,w4],[w0,w2,w1,w88,w3,w4,w5],[w0,w2,w1,w225,w3,w11,w5],[w0,w2,w1,w45,w55,w3,w11],[w0,w2,w1,w302,w3,w11,w5],[w0,w2,w1,w226,w3,w11,w4],[w0,w2,w1,w305,w3,w11,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := levelStep_fast (nl := 9) (nx := stop_x_6) (decHints stop_P 1241 [0x23670e49c6fb55fb,0x3223322387b7b832,0x334b0b4b35b4b4b3,0xb2e39e04b6e30b0b,0xb4b3e3cb31e01e35,0x4b1b991b1e4b5b4,0x995b3a5e34e05b3e,0x3e100e1014b2e35b,0xe34b31e11e35b2e3,0xb991b1e4b5b4b4b3,0x3a5e34e15b3e14b1,0x7b479b2b245b995b,0xb5fb5fb4b0e30b27,0x5b46464b0b4b35b4,0xb87b7b81e323237,0xb555b4b4b34b1e3,0xb0b70b74475b374b,0x20b23235b3322330,0xe30b5b7b7b30b0e3,0x4b3555b4b4b0b4b0,0x21e39b374475b0b7,0xb1e3232320b5b332,0xe21e630b35b7b7b0,0xe31b30e1b8b1b1b1,0x1e31e61e21e11b11,0x1e132e11e39e21e1,0xe1b8b1b1b1e21e6,0x1e61e03e1b1e01b0,0x1e21e01e21e61e0,0xf3b1e00b01e0b1e,0xe9eb90eeb20f3b2,0xc0f8c8cc0f2b992b,0xe9ebeb0e999f999f,0xeb9c6c9c6c797cc1,0x91e77b972b2beb,0x94c2c94b7bc7eb9c,0x97032ea62fcdcd79,0xb50f0b7700b060f,0x7703001f97070ea7,0xeb99aa73aa7332f3,0xda71ea76d6d99b0f,0x96b6b95c97b1e5cc,0xdf1e97b1e9ebeb9,0x9eb7b0e9ebeb99cd,0x96b6b9eb7b4e9b0f,0x5cebeb9ccb9ccb9b,0x9c77009b9446b6b9,0xb7b93701f99c00eb,0xb99b339d91e1779e,0xf5d4b9bcb4b9bcb4,0x15d994b5b34f4b11,0x39393939011004fe,0xb303099b5b9b9b5b,0x34b31e07beb97b95,0x5b4b4b2e3cb3cb2e,0x5b305fe04b991e4b,0xb995b3a9e332f2e3,0xe9fc97bfcfc5c5c5,0xe6b97b0e6b9ebeb2,0xb7b0e9ebeb9999f0,0xe9eb7b4e9b0f9e,0xe7ac0e70b0b4c71e,0xc2ce2f4c21f2c4c1,0xb70b708fe02c994,0xd0b10b13e70b70b7,0xc9cac797beb97b96,0x7744977fcebeb9ca,0x60f79c00eb9c7700,0xb1e0797eb7b90b7,0x2e0bac0bac2e0b4c,0x994c2c1c4c1c2c4c,0xf2e0b6d0b05fe02c,0x996d0ba0ba7e0b50,0x397791e714b1e11c,0x95bfc4bcd5d4b773,0x113101101011e94b,0x3770707792e7ee13,0x705c1e01e9373737,0x4c770b0b6b776b1e,0x1e9ab95c5c4ccd5c,0xb2e7ee00b000b5e0,0xb70b70b77171776,0xb4b5b33b551e90b7,0xb73775b440b4b34,0x5b4e30b997b7b939,0xb1b1b30b0e30b5b3,0xb4b34b4b5b0e33,0xe30b8b998b3975b0,0x4b1c1c0e0b5c4b94,0xb79b99b1c000b4b9,0x5b0e90b90b0b50f0,0xb5b1c90e30ea3e3,0x4b4b5b0e34b4b933,0x332f31e75b0034b9,0x30b30b335b0e9393,0x930b35b5b90e3a0e,0x4b34b4b5bfb5fb53,0x1e3030375b40400b,0xcb0b90e30b88c8c8,0x1c000b5c551c1ccb,0xb0b60f0b7449b,0xb40e045b5b1e0b,0x74b0b70b1c7b970e,0x554b5b0b4b34b34b,0xb000b0311310e37,0x35b001149c44775b,0xb2121235b0101022,0xcb397b7b20e020b5,0x75b000b4b554b5b3,0x235b3322110b744,0x30b5b7b930e0320e,0x34b554b5bcbcb393,0x3301f374475b00,0xe0340e045b5b1e3,0xbcb393935b7b99b,0x4475b0034b554b5b,0xe020b5b33220037,0x30b35b7b90b0e032]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 33 = stop_d_7.length := rfl
def stop_d_8:=[[w232,w0,w2,w1,w19,w3,w4,w5],[w314,w0,w2,w1,w4,w5],[w315,w0,w2,w1,w4,w5],[w317,w0,w2,w1,w4,w5],[w318,w0,w2,w1,w4,w5],[w319,w0,w2,w1,w3,w11,w4,w5],[w154,w0,w143,w1,w3,w4,w5],[w154,w0,w27,w1,w3,w4,w5],[w320,w0,w2,w1,w3,w4,w5],[w321,w0,w2,w1,w3,w4,w5],[w155,w0,w170,w1,w3,w4,w5],[w155,w0,w14,w1,w3,w4,w5],[w322,w0,w2,w1,w3,w4,w5],[w323,w0,w2,w1,w3,w4,w5],[w156,w0,w172,w1,w3,w4,w5],[w192,w0,w173,w1,w3,w4,w5],[w22,w75,w0,w1,w3,w11,w4,w5],[w22,w75,w0,w1,w3,w4,w5],[w22,w40,w2,w1,w3,w4,w5],[w22,w0,w2,w229,w4,w5],[w22,w0,w172,w1,w3,w4,w5],[w22,w0,w173,w1,w3,w4,w5],[w101,w75,w0,w2,w1,w3,w4,w5],[w101,w0,w2,w119,w1,w3,w5],[w101,w0,w2,w1,w121,w3,w4],[w24,w31,w0,w2,w1,w3,w11],[w24,w75,w0,w2,w1,w3,w11,w5],[w24,w40,w2,w1,w3,w4,w5],[w24,w0,w27,w2,w1,w3,w11],[w24,w0,w2,w119,w1,w3,w5],[w24,w0,w2,w1,w121,w3,w11],[w24,w0,w2,w1,w92,w3,w5],[w24,w0,w2,w1,w293,w3,w4],[w24,w0,w2,w1,w45,w3,w5],[w24,w0,w2,w71,w3,w4,w5],[w24,w410,w2,w1,w3,w4,w5],[w339,w0,w2,w1,w3,w4,w5],[w31,w75,w0,w2,w1,w3,w11,w4],[w31,w40,w2,w1,w3,w4,w5],[w31,w0,w14,w2,w1,w3,w11],[w31,w0,w2,w119,w1,w3,w11],[w31,w0,w2,w1,w121,w3,w4],[w31,w0,w2,w1,w291,w3,w5],[w31,w0,w2,w1,w224,w3,w4],[w31,w0,w2,w1,w55,w3,w4],[w31,w0,w2,w66,w3,w4,w5],[w31,w411,w2,w1,w3,w4,w5],[w347,w0,w2,w1,w3,w4,w5],[w349,w0,w1,w19,w3,w4,w5],[w350,w0,w1,w19,w3,w4,w5],[w351,w0,w2,w1,w3,w4,w5],[w75,w0,w2,w65,w1,w3,w4,w5],[w75,w0,w2,w1,w151,w3,w11,w4,w5],[w75,w0,w1,w19,w3,w11,w4,w5],[w37,w0,w2,w119,w1,w3,w5],[w37,w0,w1,w224,w3,w4,w5],[w37,w0,w1,w292,w3,w4,w5],[w37,w0,w1,w55,w3,w4,w5],[w37,w0,w1,w71,w3,w4,w5],[w198,w0,w2,w48,w1,w3,w5],[w198,w0,w1,w19,w3,w4,w5],[w60,w0,w2,w1,w121,w3,w4],[w60,w0,w1,w92,w3,w4,w5],[w60,w0,w1,w223,w3,w4,w5],[w60,w0,w1,w45,w3,w4,w5],[w60,w0,w1,w66,w3,w4,w5],[w199,w0,w2,w149,w1,w3,w4],[w199,w0,w1,w19,w3,w4,w5],[w358,w0,w2,w3,w4,w5],[w361,w0,w2,w1,w3,w4,w5],[w253,w0,w2,w1,w3,w11,w5],[w254,w0,w2,w1,w3,w11,w4],[w257,w14,w2,w1,w3,w4,w5],[w257,w2,w1,w66,w3,w4,w5],[w258,w27,w2,w1,w3,w4,w5],[w258,w2,w1,w71,w3,w4,w5],[w40,w14,w2,w1,w3,w4,w5],[w40,w14,w1,w19,w3,w4,w5],[w40,w27,w2,w1,w3,w4,w5],[w40,w27,w1,w19,w3,w4,w5],[w40,w2,w1,w45,w3,w4,w5],[w40,w2,w1,w55,w3,w4,w5],[w40,w2,w1,w19,w3,w11,w4,w5],[w40,w2,w1,w3,w11,w4,w5],[w0,w170,w1,w19,w3,w4,w5],[w0,w143,w1,w19,w3,w4,w5],[w0,w107,w2,w65,w1,w3,w4,w5],[w0,w107,w1,w19,w3,w11,w4,w5],[w0,w107,w1,w19,w3,w4,w5],[w0,w14,w27,w1,w3,w11],[w0,w14,w2,w65,w1,w3,w11,w5],[w0,w14,w1,w55,w3,w4,w5],[w0,w14,w1,w304,w3,w4,w5],[w0,w14,w1,w71,w3,w4,w5],[w0,w14,w1,w19,w3,w11,w5],[w0,w274,w1,w19,w3,w4,w5],[w0,w27,w2,w65,w1,w3,w11,w4],[w0,w27,w1,w45,w3,w4,w5],[w0,w27,w1,w303,w3,w4,w5],[w0,w27,w1,w66,w3,w4,w5],[w0,w27,w1,w19,w3,w11,w4],[w0,w2,w439,w1,w3,w4,w5],[w0,w2,w440,w1,w3,w4,w5],[w0,w2,w277,w1,w3,w11,w5],[w0,w2,w278,w1,w3,w4,w5],[w0,w2,w441,w1,w3,w4,w5],[w0,w2,w279,w1,w3,w4,w5],[w0,w2,w280,w1,w3,w11,w4],[w0,w2,w48,w71,w3,w4,w5],[w0,w2,w149,w66,w3,w4,w5],[w0,w2,w1,w464,w3,w4,w5],[w0,w2,w1,w290,w3,w11,w4,w5],[w0,w2,w1,w290,w3,w4,w5],[w0,w2,w1,w470,w3,w4,w5],[w0,w2,w1,w291,w3,w5],[w0,w2,w1,w471,w3,w4,w5],[w0,w2,w1,w151,w3,w11,w4,w5],[w0,w2,w1,w151,w3,w4,w5],[w0,w2,w1,w293,w3,w4],[w0,w2,w1,w88,w45,w3,w4,w5],[w0,w2,w1,w88,w55,w3,w4,w5],[w0,w2,w1,w88,w19,w3,w11,w4,w5],[w0,w2,w1,w88,w19,w3,w4,w5],[w0,w2,w1,w88,w3,w11,w4,w5],[w0,w2,w1,w88,w3,w4,w5],[w0,w2,w1,w225,w3,w4,w5],[w0,w2,w1,w486,w3,w4,w5],[w0,w2,w1,w45,w55,w3,w4,w5],[w0,w2,w1,w45,w19,w3,w11,w5],[w0,w2,w1,w45,w3,w11,w5],[w0,w2,w1,w302,w3,w4,w5],[w0,w2,w1,w226,w3,w4,w5],[w0,w2,w1,w183,w3,w11,w4,w5],[w0,w2,w1,w487,w3,w4,w5],[w0,w2,w1,w488,w3,w4,w5],[w0,w2,w1,w489,w3,w4,w5],[w0,w2,w1,w227,w3,w11,w4,w5],[w0,w2,w1,w227,w3,w4,w5],[w0,w2,w1,w66,w3,w11,w5],[w0,w2,w1,w490,w3,w4,w5],[w0,w2,w1,w55,w19,w3,w11,w4],[w0,w2,w1,w55,w3,w11,w4],[w0,w2,w1,w71,w3,w11,w4],[w0,w2,w1,w305,w3,w4,w5],[w0,w2,w1,w491,w3,w4,w5],[w0,w2,w1,w229,w11,w4,w5],[w0,w2,w1,w152,w11,w4,w5],[w0,w275,w1,w19,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 33) (nx := stop_x_7) (decHints stop_P 10265 [0x30070e49059fb5,0x1001897b852f393,0xb337d34b3974b022,0xb4b34b4b5b34f34,0x30b0b3375b370e37,0x30b2e35b35b2e393,0x1e454de81e41e53a,0x75e66e461e400fe5,0x1e454de81e41e51e,0x75e66e461e400fe5,0x1e4de81e4581e51e,0xb8c1b9eade400fe5,0x28b68c8b61b8c8c8,0xb61b8c62ea33a8b2,0xea331ba1b8c228c1,0x2ea33a62261ea1b0,0x4b0e3a3a2a2a2323,0x5b0e373cbcb3370f,0xb3f7f3352f935b3,0x4b4b5954b5b3908f,0xb737464675b0b4b3,0x35b7b8981e323230,0xb4e230b3e30b0b5b,0x201e20e044f0201,0xb8b1b1b1e21e01e2,0x3e03e1b1e01b00e1,0x1e21e01e20b9e08b,0x4e41e00b01e0b1e0,0x400e48441e040ac5,0xe585e51e04141440,0x6e083e01e51e0500,0x3e81e01e61e01e84,0x551e27c1b1e23e0,0xe202080e28b0e28e,0xb1e21b21e040e210,0xb1e01b00e1b8b1b1,0x201e28e08b3e03e1,0xb01e0b1e01e21e0,0xb50e0bfb0b50b1e0,0x310b00b40b40b00,0xe0b8c0b80b10b03,0xb00b03230d0b0b8,0xb0b33bc0b74b9b74,0xc4b5b1c4b1c1c4b0,0x32e0b4b0b4bbc33b,0x3375b9b71c9b70b3,0xb330b330b32e0b7,0xb5b335b330b330b3,0x221b4e20b30b33e0,0xb1b1e22e1ae221f1,0x1b11e31b30e1b8b1,0xe135e18b111e21e1,0xe41e132e11e39e21,0x2e48441e141cb54,0x14e585e52e141404,0x15e31e142e187e15,0x7c1b1e27e182e31e,0x3e200e21202551e2,0x22420200e280e28b,0xb8b1b1b1e21b22e1,0x21e11b11e31b30e1,0x11e3be28e18b111e,0x350e3fb3531e132e,0x3032323030343430,0x4303032380e38c0e,0xb4b1e34b31e70d33,0xb4b1e34b30e4b5b4,0x5b771e34b4b0b0b4,0x2fe370b0b71e30e7,0x52e03e35b0b0b5b0,0x21e6ae020044f600,0xe1b8b1b1b1e21b,0xb0e61e03e1b1e01b,0x1e20b2e61e01e66,0xb01e0b1e01e21e,0x1ce221f62252e21e,0xb8b1b1b1e21b21e6,0x21e11b11e31b30e1,0x1e13e31e68b0e61e,0x901e132e11e39e2,0x2c5e0aa0e0eb907d,0x10e0d7fd7f6b6b2c,0x95d7fd7f4c90e010,0x79799eb14c09d2c5,0x16d0d0f7b8987190,0x40052e040e013e01,0x442b5e45448e0800,0xe585e51e0100e48,0x1e03e81e1511e050,0x1e01e1811e0801e1,0x283e242250e250e2,0xb0e230e230e280e,0x2e52e21e4540b0e2,0x34481e4242e2ae58,0xe36e281e21e462e4,0xe842b43e51e31e81,0x81e4de51e4545e63,0x40052e01e75e86e4,0x51e25252e4be0200,0x3e03e51e0500e585,0xe21e4643e04683e4,0x1e81e01e21e0281,0x2e41de242252e21e,0xe1516e58551e2525,0x4344683e400e2021,0x11e36e281e23e11e,0x954470020072425e,0x8798aa0070e47057,0xc0df1b61fa7e1fa7,0x90e277aa1b9c0df9,0x7a9b8ba5fa5f8b97,0xa62fa5fa5f797d7a,0xcda7a77a5f77a62f,0x32e26221b2e2acda,0xe60b2e28b22a0e20,0xb1b1e21b21e31b31,0x1e31b1baa2e1b8b1,0x25e31e26aa2e61e2,0x6221b2e20baa0b5e,0x32e28b220a22a3e2,0xb8b5e1b1e21b21e6,0x35e61e21e31b30e1,0x13bb9e31e0b9e21e,0x95e310e31392e303,0xe30394e3132ba0e3,0x33032ba0e395e300,0x4b5b4b4b1e3931e7,0x71e37393baa3b90e,0xa932ba7e3937aa2e,0x99b6b113116b39a,0xb90e1a90e1a99b1e,0xbaacb7c0df7c0dfc,0xc5f5b96b930b39b6,0xf9b97d9b2e05bc5f,0xf99a80fa80fc5fc5,0x71ea900aa0a09bc5,0xb0e250e200acdacd,0xe28b3e260e240e21,0x60b0e20b0e232280,0x31b8b1e1b3b2e21e,0x61e31e61e24e1b2e,0x1e0b1e31e237e21e,0xac70b770b1e30b3,0xb2e00b7e066f070,0xe071a1a0b1d70b77,0xb0b4c70bc2e0cb1,0x4c2ccd4ccd2c4c77,0xe2f33e02cabaaab,0xd2e00b2e0a005b6e,0xa70b70b70e0a2e0c,0x21b2e2cdaa6d0b1e,0x7e28b6e20302e262,0xe21b21e33b31e60b,0xb1baa2e1b8b1b1b1,0x3e26aa2e61e21e31,0xa0b5e21e32b2e303,0xb36b0b30b0b30ba,0xb0b312ea36b0b30b,0x9b70ba3aa36b0b30,0xb6b0e0b336b0b74b,0x95b5c4b1c5c4b1e0,0xb0b330b91baa1b,0xaa75b79b70b00b0b,0xb30b30b03a330b9,0x3aa2e0b6b0b30ea3,0x20e01b2e29aa930,0x1e00e21228b3e2ce,0x1b1b1e03b01e21b2,0xb5e08b7e06e1b8b,0x1e00b2e05e23e020,0xe01b0e21b0e21e0b,0x28b0e20b0e210e28,0xb1e21b22e0208b0e,0xb8b0e1b3b1b1b3b1,0xe24e08bbe01b00e1,0x5e00b01e0b2e0205,0x25e02022422052e2,0x1b206600b5e28b3e,0xb8b1b1b1e33b31e2,0x8b60303020206e1,0x21e01e20b6066066,0xe21e0b1e30b2e35e,0xe20208b2e2ce01b2,0xb2e23b23b21e00b2,0xb1e01b00e1b8b1b1,0x201e2ae08b3e03e1,0xb001e0b1e01e23e0,0x50e21b0e22e0e2f0,0xe28b3e260e240e2,0xe60b0e20b0e23228,0xe1b8b1b1b1e21b21,0xe61e23e1b1e31b30,0xe31e237e21e61e31,0x250e21e30b31e0b1,0x283e200e2420250e,0x200e2320200e280e,0xe58551e2521e4a20,0x21e4a2e433e42e2c,0x72e31e81e36e281e,0xa97110097700300,0xf8c0df4b70e0a70e,0x9790e377aa4b8c0d,0x7d72e15bd5fd5f5b,0xa62fa62fd5fd5f79,0xea711aa1a17d5f77,0xe250e211acdacd71,0x8b3e260e240e21b0,0x3b2230e230e280e2,0x1b8b1e1b3b2e21e6,0x1e31e61e24e1b2e3,0x31e0b1e33bbe21e6,0x156f1711cb73774e,0x37730e101311003e,0xe14b1e17030a33c7,0xd5d4b77339d714b2,0xd4baa4b4b5bcd4bc,0xa115b6e1b0f33e15,0xe1a2e1cd2e132e1,0xcdaa5b30ea373737,0x95e300e372e392e3,0x392e3931e70e3a33,0xa1b90e4b5b4b4b1e,0xa2e72e31331391ba,0x6e315e393311e37a,0xe26221b2e29aa93a,0x21e637e28b3e20a6,0xb3b1b1b3b1b1e21b,0x21e31b30e1b8b0e1,0xb6e2a3e21e35e61e,0x1b0e21b0e27e31e0,0x320203e200e21202,0x22e1228b0e28b0e2,0xb1b1b1e33b31e21b,0xe11e21e11b10e1b8,0x1311e31be24e18b3,0x3e202e2021b2e25e,0x12020228b4e20200,0x1b1e13b11e21b21e,0xe21e31b30e1b8b1b,0xe213e235e18b3e11,0x252e21e31e132e16,0x5e28b3e2017e240e,0xb3b1b1e21b216613,0x30e1b8b0e1b3b1b1,0x8b6161611e21e31b,0x6e213e2331331661,0xe2021b2e27e31e0b,0xe28b2e2002e20200,0x2e23b23b22e12232,0x1e31b30e1b8b1b1b,0xae18b111e21e11b1,0xb0f132e11e321be2,0x40e250e21b0e22e1,0xe280e28b3e260e2,0x21b21e60b2230e23,0x31b30e1b8b1b1b1e,0x61e31e61e23e1b1e,0xe31e0b1e30bbe21e,0x64747065790e7573,0x790e787072626070,0xe76470707470e68,0xdffcab77669765c,0xb91e7ab70cfcab2f,0x7676766767661e9a,0x6767676767767676,0x3e51e7971e91e767,0x6600763e83e062b6,0x553e4543e5441144,0x80e05110e5002e58,0x4002e4611660063e,0x81818800844110b4,0xe33e500b1070b8,0x116b64400443e83e,0x1e58553e4543e566,0xe3830e055110e500,0xe40032e431133002,0x9381188303034110,0x50e6bfb6b56b3010,0x60616b0646b46b06,0x80e6b8c6b86b16b0,0xb9b1e646b070746b,0x6b9b666b6b65caba,0xb5c5cab0f0df5cab,0x61e9ab96b6b77ab6,0x6769b69b666b66b6,0xb676766b66b96967,0x6b1e96b776b66b66,0x20f20f3b76b6b76b,0xb023409042b4aa3b,0xb2b9313f332f2b02,0xa7a9b5b02f02f5b2,0xf02f7d9952c57d7d,0x40ada0dfaea0df02,0x9b02f02f99409049,0x988997b7b980ea7a,0xea02fa02f7a9aa7a,0x9c79b66b39aa61f0,0xaa079b732f740a,0xb6b99c6b9ceb7011,0xe10e09ceba9aa6,0xb9c9c7d9c7deb90e,0x9eb9ebcc595ebe,0xceb9c77997979eb9,0x9899c99c4aa94a49,0xf10e0119eb9eb7b8,0x70e31b0e71b70115,0x2e72323706230303,0xe7677aae1f7716f,0x733c3f775335764b,0x5b16f4b16f16f4b7,0xe306e1f4baa4b4b,0x7616f7661e367030,0x73871e3e1f7aa767,0x5b3a3737373a3783,0x7e09bf00fe0e1faa,0xc4b1e15194c334c9,0xe09d05b9bf4b9bf2,0x11e0393946e14b11,0xd0f7e017b1e132e,0x115e43e01e15b11e,0x3e54e10e48440110,0x2e1516e58551e151,0xe187e12e381e314,0x11e38300e1011010,0x10e484404407e45e,0x18e58be54411440e,0x92e3838011039551,0x9b03030d3e833131,0x9881810e833880e4,0xe05b02fe030d110d,0xb335335352e34b35,0xb1e04b00e4b5b4b4,0x35b30e04b4b114b4,0x7b3e31177f33e01e,0x1e05b04311433e03,0x2be03b4e05b115b,0x2e76c7072fbe025e,0xfabfaf2cab77664c,0xe02cabaaabab0cfa,0x77e0faf2e074e070,0x6760e7aae1f2e70c,0xcc1e0e1faa0c6aa7,0x2e07b5e074e02b00,0xf74c0e7664c71e04,0xab4bf2cab0e76672,0xc11ab1e0ab00c4bf,0x1e07076766d70e02,0xe07064bf77676117,0xf110c1e00c061171,0xb9b1bab1e077f077,0xb99262690ea1bab9,0x26f1e9b062600b00,0x9b69b9baa61f9b9b,0xb66bd0df96bcabab,0xf26fab950b0b5999,0xbaaabab0c26fab26,0xb0660b60b6661fa,0xb626f9b6900b060b,0xa60b61f7aa9b69b9,0xb90b896aa76969a,0x5e161faa0c0baa98,0xe012e018bf2e12e0,0x1e05094c0b0b4c90,0xc02c8bf4c8bf2c4c,0xb942e01e14c11e0b,0xb1e01e10b2e00b90,0x16d11e01c0015e07,0x4412e05e4011e01e,0x51e0503e54e00e48,0x403e51e0500e585,0x81e060b60b3e03e8,0x7e41e03e82e018e0,0xe044002e48441441,0xb75e5002e58be50,0x3e0b00b071e80e01,0x8710b10bdd0e43e8,0x1dd00b0dd95e8080,0xb0e0100111c02fe,0xb56650b50e0b66bc,0xb0c1cab1c1cab0b0,0x1e1ab1bcab00aba,0x5f0b0b60b61c0b0e,0xb0b60b3e10b6001,0xc3e1460040b67b,0x3b110103e10c11c0,0x1120e101210107e1,0xb9b6c91da0dfbe12,0x5dab99b669d996ca,0xaaabab0ceafabeaf,0xe101019b1015dab,0x9b0c97e1eaf2e19b,0x699b9aa61f99b9b9,0x1e161faa0c6aa769,0x7b5e16b4e12b11cc,0xb669d90e01100411,0xb9b6680f9b9dab99,0xc3bfab3bf5dab9ba,0xe01e1ab15d00ab0,0x9b160079b696d0f9,0x763bf9b9b69b1e1,0x115f000c1e19b160,0x3e5011015f2e10c,0x551e01e11e01e81e,0x1e1511e0500e58,0xb0e9591e01e1ce04,0x46b272746b5e059f,0x5c5e010898c0e989,0xdf2c4c6b4c7796b0,0x1e09d02c00f4cbe0,0x6b01fe09001e14c1,0xe0d0f01e11e076b7,0xabe0cb2e01e16d11,0xc3e015e017e03c00,0xf2c4c6b4c7796b05,0x993b92c00f4cae0d,0x1fe09001e14c193b,0x2b6b72b6b76b76b0,0xe16d11e90c972e17,0x1e13e01e1cb10e01,0xc1e01ee01e15b113,0xf2c4c6b4c7796b05,0x993b92c00f4cce0d,0xb01fe093e09d093b,0x72b6b72b6b76b76,0x2e0d0f01e90c992e,0x6fb1e6fb61b0e601,0xefb7b0efb63631e,0x23660e34efb73737,0x67668b0e60c2e623,0xe61e369b0e60b0e,0x69b4e60e3630e60c,0xc7373736362e363,0x673739b79b5b9b5b,0x1e1b521b21b2e21e,0x2e2624e1b2e31b8b,0x61e30e68b0e62e26,0x2e232e28b1e20b2e,0x30e28b0e28b2e20b,0x220b0e20b0e230e2,0xe61e30b31e0b1e3,0xefb5e6fb1e6fb61b,0xbfbfb2e70efb7b0,0xe62623e6fbfb0bfb,0x763630e68b0e60c2,0xb6675e60c5e69b66,0xb0b9b0b9b1e7de60,0xe21e6770b0b770c9,0x1b8b1e1b521b21b2,0x2e262e2624e1b2e3,0xe21e63e30e68b0e6,0xb2e20b2e232e28b1,0xe230e230e28b0e28,0xe0b1e3220b0e20b0,0xe588e52e45e53e31,0x45e866232366434a,0x31e49b0e60b0e60e,0x81e460e432e482e4,0x3e8383836362e383,0x5cb4549e573739b7,0x43e84643e38e581e,0x49e3834349b2e60e,0xe31e49b4432e481e,0x2e45e51e39b32e82,0x2620e6464ae588e5,0x4e4763630e65e866,0xe84465e464482e46,0x5770b0b777e85e61,0xe68e581e5ac4549e,0x461e472e63e84643,0x5e474481e45e63e8,0x1e41e0b70b7e840b,0xe4224ae58be52525,0x23322331e475e48a,0x3232322322323232,0xe350f30e23380e38,0x1e360f32e84e30b0,0x24ae58be525251e4,0x3b0b7e49b448ae42,0x23232828223b0b22,0x50f0b5e8220b220b,0x4e83380e20b0b1e3,0xb34b730b0b311f0b,0x5fb5fb5b4bcb34b4,0x75b370e374b0b4b3,0x7339b3749c464676,0x232335b330b0b70b,0x50f01f335b35b1e3,0x323234fdd0df3232,0x1f0b3382f0e360f3,0xb7b87b8325f0b331,0xb730b3e30b0b5b35,0x5beb4b3eb34b72c4,0x2c4b70f2c980df4b,0xc34b54bfb2c54bfb,0x4b0b4b0b2cbc4b3b,0x9c675b79c773374b,0xe79b339b749c674,0xf35b35b9b70b0b,0x30b33233b00f233b,0xeb85b330b330b0b3,0xc331c5b7beb85b7b,0xe0b1c5b0b0b0e5b1,0x330b0b82f0b2e30,0x1b3e21b2e20e01b0,0xb11e01b00e1b8b1b,0x8b0020022e01e11,0x5e21e01e20e01be,0x5e01e11e01e2121e,0xb1b3e21b2e20e01b,0x1b11e01b00e1b8b1,0xe08b0020022e01e1,0xe05e21e01e20e01b,0xb1e0101e11e01e23,0x96cfb97d773b20f3,0xa62fa62fa7fa7f79,0xb703052f9702b00e,0x72b2b73a1f372b42,0x61fa7e1fa75b7a7f,0x7a7f0e707071f970,0x90c0c99f2feb99aa,0x74c790b1f7a7aa7a,0xfb996c5bf5bf777d,0x4900eb707014c09d,0x67790015f1077f00,0xa7aa675bf7717067,0xd0feb990c17076a,0xe0ab0e013e0116d,0xc2e672f66c2e66c6,0xe11e0fbab6c0cfb6,0x5e07b006002b2e01,0x1e11e01e60c60e01,0x11e01e11e060c1e6,0xc4c0cb2e0ac5e01e,0x4c0bf2c4c2c4c774,0x1e02c5aa54c2c0bf,0xf3e0a7e064f3e0bb,0xf7cd76d1e0a7e091,0x7b0bfa7ba6d7aa81,0xb99cb2c95c9b5c9b,0xea5ca5c87f87f9,0xf0b9b900b033f99b,0xea9b1ea1c9b90b23,0xe909054f99b09b1,0xa81fa79b0ea9b87f,0x73c3c9936feb991e,0xcd87fa7a71ea7a7a,0x9b559553551e10ea,0xdf5de0df7b59b55,0x17bde1514b53588e,0x2e393801105e142e,0x3039b81e7b832e1,0xe17b7b37b381419b,0xe154e103f10d17b2,0x58552e4cb4543e50,0x18114112b6e1514e,0x7671e801105e142e,0x140400e481e41e16,0xe34b31e07e13e83e,0x5bfb4b33533cb352,0x1e14b11e0fb4b4b,0x3e01e35b3ae05bbe,0x3e13e037b1e33e1,0x3e091f1001e15b2e,0xbcb4b99b339d9011,0xf5d4b9b4bcb33cb9,0x15d994b5b1bf4b1b,0x101090e10101e14b,0x90e0110110110110,0x32e139399b393d0f,0x9a39b31bf5b9b35b,0xb95b2e103f19b13a,0x10e01e15b17beb97,0xe480f4543e50e151,0xb6e1515001e58552,0x10e042e181142e12,0x41e170073e80e00e,0x8081e1414004481e,0x74b710103e181880,0x97f97f799ac2c9fc,0x3053f9700eafcafc,0x30ea5b77374f3770,0x707046f97073a3a7,0xa81fa770ea797f0e,0x71d1d9942feb991e,0xd97fa7a71ea9ba9a,0x7557556551e00eac,0xe0df5ee0df7b5755,0x9e02c50b51e05089,0x2e087683e048e07b,0x4087b0e7860b60b6,0xb87b2e0710b10b70,0x31fdd007b7b87b0,0xe4ac4543e50e054e,0x1e51e0500e58552,0xe048e08004002b2e,0x481e467671e01e83,0x3e81e04141443e0,0x6566ac652e66c67e,0x6c0fbab6c0cfb6c6,0x16e00cbe01e11e0,0xe63e13e01e60c60e,0x2e11e03e13e067b1,0xb4c76e064f1000c,0xe70b0bac7ac0e70b,0xc2c2bf4c2bf2c4c0,0x1fe077e0bc02c994,0xb70b770b70b6d70,0x70b2bf770b70b2e0,0x2e031f0700ba7a0b,0x2e01c07beb97b96d,0xe65696566ab1e601,0x70eab0cabab1e690,0x646061e9ab91e7ab,0x6062626001fe6260,0xe66b6676680e6968,0x51e4541e71e91e79,0xe42400e404ce58de,0x62323061e469e431,0x6b60600e60e45e80,0x3836363633633838,0xe9b07373973e838,0x796b796b6bcb705c,0x5cfe0dfeb5c6b9b7,0xe95c9959959eb00f,0x9b07909707007001,0x9009004904909b0,0xb796b76b9b77a70e,0x116b6b746b171146,0xb72b6b76b70e6b17,0xb2e9776b776b72b6,0x4b1e10e01e9e0f97,0xb663390e65696561,0x33ab75bab4b0cab4,0x100e10102e14b177,0x12121002fe131132,0x603034680e696860,0x12e3636110100e14,0x172e10c737371e16,0x58de51e4542e156f,0xe461e42400e404ce,0x5e8062626067e463,0xe61e80e4760600e6,0xb1e0770b0b777e87,0xe66b0e6566b6560a,0xe0ab00eab0cabab1,0x67e0990b0bab91,0x80e66b68609fe06,0x601e6462616465e,0xc90b90b91e01e61e,0x5c0e712e066f9000,0xfeb5c1e797791e71,0x59959eb00f5c1f0d,0x7717017011e7fc79,0x7114714717171771,0x47793e7370e1711,0xb4e707000e747070,0xf77b2e94e72b772,0x2e31b31e00e11e7e,0x5b4b1b0e3223b33b,0x1b1b1e01b08b4b1b,0xde05b9e04b1b1b0b,0x3880df30201e38b3,0x1e0232325e02322e,0x1b1e13e05b0b0b8b,0xb3b1b0b1b1b0b1b,0x1c1c1b0b1b3b223b,0x4b1b331b1b8b1c1b,0xe1221101102e11b1,0xdf2e0b8b0bde11c0,0xb20b0e20b0b33780,0x8b221e1221232320,0x2e21b21e07e15b33,0xb00e1b8b0e1b2e25,0x10bfe01e11b11e01,0x11e23e01e28b20e0,0x2125e0228b0e2822,0xc91e01e11e02210e,0xbe7fe7f2ccb2ccb4,0x7f1e014b0bc2c994,0x10b039393a3a6e0e,0x1010e05bebeb5b3,0x115b01ce7f995b0e,0x4c334c92e013e010,0xbfb2c54bfb2c54b9,0xbc05bb5f4bb5f2c4,0xb5fbe01e14b11e0,0x3939232b9232b9ce,0xcb5f85b32e10b2e0,0x1c2e01085b8cb5f8,0x10013e01e15b11e0,0x350e350e3224b31e,0xb38b4b1b5b4b1bfb,0x1011222e11b11e31,0x32203ae15b1e100e,0x1212232232323220,0x1010e2338c0e3832,0xb1e07e11e38b302e,0x1b1e0501b6c226c1,0x11b18b7bf1b7bffb,0x8b28b8e07bf7e01e,0x1b1e01e15e021212,0xb0b0b51b1b0b224c,0x1c1b1c2c1bfb0b51,0x1b0b1b1b1e01b08b,0x210bae01cbe00b1b,0xb1e020b20b2210b2,0x8c0e0b80b220b220,0xe01e0b8b0bce080b,0x5954b5b4b33cb393,0xba030730b4b34b4b,0x390e30b737464675,0xb0b1e32323213f9,0x323200335b35b1e3,0x301130e0310022ba,0x5b35b7b8980030e1,0x2521e430b3e30b0b,0x2e2ce580e52e252e,0x26e482e4200e2024,0x282e20b2e232284e,0x200e2020210e280e,0xe01e31e81e30210e,0x1e1511b6c226c1b1,0xb08b6bf1b6bffb1b,0x8b21214e06bfbe01,0x34b5e01e11e028b2,0x4b5b4b334b4b54b5,0xb733740404b4b34b,0xb5e30303dd77375,0xb330b30b87b7b813,0xdd5b1e30b3e35b35,0xb0b4bcc5cc50bbc3,0x10b4bbcbc1c1cbc0,0xd9b9b1c90b0b7414,0xb30b20b20b9b0b0,0xb87b7b801e30b0b3,0xb0b1c0b5b0e30b0,0xd1c0b330e0b30b3,0x9c76b001fac0df0b,0xd9dd39330b2a79b,0x4bfb5fb534b74b39,0x5b50f34b33ac0df3,0x700e370b4b34b4b,0xb0b3375b3749404,0xb8a392e35b330303,0xe35b35b0e30b87b7,0xcb2ccbeb930b30b2,0xcb1f994b22f22f2c,0x22f22f6b09094b9b,0x390a0a7799b9c797,0x5bebeb5b330b0b39,0xeb995b0e30e0b233,0xd0b0e30b0b95b91c,0xb33eb974b9c730b0,0xb1f54bfbb1f54b9e,0x5b22f4b22feb4bfb,0xb0b0e4bbc33bc4b,0x90749c077337bc4b,0x3375b22f722f9c74,0x2b9032b99b0b0b77,0xb0b330b0e393903,0xceb8ceb85b330b33,0xb335b0e30e0b85b8,0xe430b391c0b0b5b5,0xe402e4ce58de51,0x2b6b1e4dd5e483e4,0xb71e800b2b6b00b,0xddd0e45e83e0b70b,0xbdd97e83700b00b0,0xe3224b31e0dd70b0,0xb5b4b1bfb350e350,0xb1b1b1e01b08b4b1,0x1fe05bbe04b1b1b0,0x383232322e023230,0x13130d3020338c0e,0x1e05b0b0b8b1e033,0x413144342e588e54,0xe4380e40400b0441,0x38030323231e40b1,0x301130100d0b31e2,0xe30e130b2238380,0x3220b30b0e0331e8,0x4b74b3343f0b30e8,0x4b33bc0df34b34b3,0x300b4b554b5b60f3,0xc44775b373013030,0x35b0e010b070b049,0x32121235b0e03322,0x9232dd35b35b30e1,0x3dd0b3343f0b3232,0x4b9c0e00b5b7b7b,0xcb33cb4b9eb33eb9,0x5bb7f4bb7feb4b4b,0xb0b4b4bb1f59954b,0x7003007030bc4b0,0xc04905bb7f0b7f9c,0xd9b000b31fdd0049,0x3923939390e0133d,0x5b33c5b330b330b2,0xdd2310b1143dd3c3,0xb97b95b3310b1133,0x1c5b0b0b5b5b7be,0xce589e522551e40e,0xe483e400e4044224,0x2232323220322038,0x23380e3832323223,0x32e84e303030d30e,0x4ce58de51e41e3dd,0x40d4483e400e402e,0x3838032b9032b97e,0x30d0d5e83393392e,0x4e83380e40b9b030,0xbeb9eb9c30d930d9,0x70f9c2ccb2ccb9cc,0xb95c9fccc595ebeb,0x947471f97eb9c1e6,0x9746f979954f99b4,0x5b779972b72b0a0a,0x700452f99c5beb9c,0xb009033f99c23400,0xb8983007053f99c0,0xdf90e70e9eb9eb7,0x5352e34b31e0796c,0x5b4b4b7c3fb350e3,0x994b4b1e04b00e4b,0xe303fe05bbe04b4b,0x338c0e382e31e01,0x95b1e0431313435e,0xb22bc1b1e13e05b9,0xb0b51b0b0b51b1b0,0xb1b8b1c1b1c1c1bf,0x1222e11b14b1b331,0x2ae11c1e100e101,0x21232320b20b0211,0x80b8c0e0b80b2212,0xb0e20b0b03030d0b,0xb66bc0b9e15b338,0xbfb0b50e0b50b50e,0xb0c1cab1c1cab7c0,0x6e1ab15cab77aba,0xe10de11c1e100e1,0x1e160b60b60b60b0,0xb40b80b8c0e0b80b,0x210100e140b00b00,0xcb3cb397e11c770c,0xb91b4b5b70f34b33,0xe05b3e014b04bfb1,0x30023232a1f93398,0x9335b35b313110b0,0x2e02322ba323252f,0xb8b98b3132e10b03,0x22e013e0115b05b5,0x7c21b2e25252e21b,0x1e01b00e1b8b1b1b,0xb2be08bde01e11b1,0xe282e2123e01e28,0x2210e2125e0228b,0x3bc0b0112e01e11e,0xe0b33cb0bcb0e0b3,0xb4b5b1c4b1c1c4b0,0x1001e14b1bc1b991,0x1101c10100100100,0x1100164f1001010,0x3f0b0b30b31c0b0e,0xbb0f133e10b30b32,0xa0ba30b0b30b33c0,0xe15b11c995b35e13,0x5252e21b21e10e01,0x1b8b1b1b7c21b2e2,0xe21e11b11e31b30e,0x28e18b0e1200e202,0x40e28b0e286e235e,0xe322020210e20202,0x4b0b4b34b74b7e11,0x5b11f34b33cc0df3,0xb0313134b554b,0xb3149c44775b370b,0xe1332235b1100319,0xb0e0320e020b5b0,0x323292320d35b35b,0x5b7b7b30d0e343f3,0xeb33eb914b9c0e13,0xb4bbccb0b0bcb4b9,0x9954b5bc7f4bc7fe,0x314bbc33bc4bb1f5,0x1c7f9c19010b0171,0xd1149c14915bc7f,0x11030b0d711303f,0x330b332392393939,0xd5b0b1c0b5b5b0b,0xb30d23030040b,0x7beb97b95b0b0b03,0x1e00e15b1c331c5b,0x4b2e3cb3cb2e34b3,0x4b1b991b1e4b5b4b,0x91f7e05b00fe04b0,0x1e374f2e35b35e0,0x3a5e35b3e2f033e,0x12e05b05b995b35e,0x4ce589e522551e40,0x8e483e400e404422,0x2328280210b0210b,0xd0b5e8220b220b23,0x83380e20b0b03030,0x21e030b0b30d0b4e,0x7c21b2e25252e21b,0x1e01b00e1b8b1b1b,0x1e2be08bbe03e1b,0x228b0e282e20b21e,0xb1e02210e2425e0,0x5e79775c1e73e01e,0x91e7fc7cc950e959,0x74767476ae71e95c,0xae7672b7672b01fe,0x796e79ae76787678,0xc6b996beb5ceb5c7,0x93b0e93b9eb5ceb5,0x95c0e96b6bfc920f,0xf2f91eeb6b996b1e,0xe96b6b36f97b2e9,0x2b6b96b96b1e942f,0xb6b96b6b992b6b99,0xe9c0f0e96b996b96,0x1f0e96b6bf1f98c2,0x997e0df92e6b4e9f,0x4543e50e05006b6b,0xe0500e58552e472f,0x42e02b2e051151,0x171e03e80e048e08,0x41141e040481e471,0x3e08818181e080]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 148 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w312,w0,w2,w1,w3,w4,w5],[w154,w24,w0,w2,w1,w3,w4,w5],[w154,w0,w2,w1,w3,w4,w5],[w155,w31,w0,w2,w1,w3,w4,w5],[w155,w0,w2,w1,w3,w4,w5],[w156,w24,w0,w2,w1,w3,w4,w5],[w156,w0,w2,w1,w3,w4,w5],[w192,w31,w0,w2,w1,w3,w4,w5],[w192,w0,w2,w1,w3,w4,w5],[w22,w24,w0,w2,w1,w3,w4,w5],[w22,w31,w0,w2,w1,w3,w4,w5],[w22,w26,w0,w2,w3,w4,w5],[w22,w37,w0,w1,w3,w4,w5],[w22,w60,w0,w1,w3,w4,w5],[w22,w0,w14,w1,w3,w4,w5],[w22,w0,w27,w1,w3,w4,w5],[w22,w0,w2,w1,w19,w3,w4,w5],[w22,w0,w2,w1,w3,w11,w4,w5],[w22,w0,w2,w19,w3,w4,w5],[w332,w0,w2,w1,w3,w4,w5],[w236,w0,w2,w1,w3,w4,w5],[w101,w24,w0,w2,w1,w3,w4,w5],[w101,w31,w0,w2,w1,w3,w4,w5],[w101,w0,w2,w1,w3,w11,w4,w5],[w101,w0,w2,w1,w3,w4,w5],[w24,w31,w0,w2,w1,w3,w4,w5],[w24,w60,w0,w2,w1,w3,w4,w5],[w24,w0,w143,w2,w1,w3,w4,w5],[w24,w0,w27,w2,w1,w3,w4,w5],[w24,w0,w2,w172,w1,w3,w4,w5],[w24,w0,w2,w1,w121,w3,w4,w5],[w24,w0,w2,w1,w19,w3,w4,w5],[w24,w0,w2,w1,w3,w11,w5],[w338,w0,w2,w1,w3,w4,w5],[w31,w37,w0,w2,w1,w3,w4,w5],[w31,w0,w170,w2,w1,w3,w4,w5],[w31,w0,w14,w2,w1,w3,w4,w5],[w31,w0,w2,w173,w1,w3,w4,w5],[w31,w0,w2,w119,w1,w3,w4,w5],[w31,w0,w2,w1,w19,w3,w4,w5],[w31,w0,w2,w1,w3,w11,w4],[w340,w0,w2,w1,w3,w4,w5],[w26,w0,w14,w2,w1,w3,w4,w5],[w26,w0,w27,w2,w1,w3,w4,w5],[w26,w0,w2,w1,w3,w11,w4,w5],[w348,w0,w27,w2,w1,w3,w4,w5],[w74,w0,w14,w2,w1,w3,w4,w5],[w75,w0,w2,w1,w3,w11,w4,w5],[w75,w0,w2,w1,w3,w4,w5],[w37,w60,w0,w1,w3,w4,w5],[w37,w0,w14,w2,w1,w3,w5],[w37,w0,w27,w1,w3,w4,w5],[w37,w0,w2,w149,w1,w3,w4,w5],[w37,w0,w1,w19,w3,w4,w5],[w198,w0,w2,w1,w3,w4,w5],[w60,w0,w14,w1,w3,w4,w5],[w60,w0,w27,w2,w1,w3,w4],[w60,w0,w2,w48,w1,w3,w4,w5],[w60,w0,w1,w19,w3,w4,w5],[w199,w0,w2,w1,w3,w4,w5],[w253,w0,w2,w1,w3,w4,w5],[w254,w0,w2,w1,w3,w4,w5],[w40,w2,w1,w19,w3,w4,w5],[w40,w2,w1,w3,w4,w5],[w0,w17,w2,w1,w3,w11,w4,w5],[w0,w17,w2,w19,w3,w4,w5],[w0,w170,w2,w1,w3,w4,w5],[w0,w143,w2,w1,w3,w4,w5],[w0,w107,w2,w1,w3,w11,w4,w5],[w0,w107,w2,w1,w3,w4,w5],[w0,w14,w27,w1,w3,w4,w5],[w0,w14,w2,w149,w1,w3,w4,w5],[w0,w14,w2,w1,w66,w3,w4,w5],[w0,w14,w2,w1,w19,w3,w4,w5],[w0,w14,w2,w1,w3,w11,w5],[w0,w14,w1,w19,w3,w4,w5],[w0,w274,w2,w1,w3,w4,w5],[w0,w27,w2,w48,w1,w3,w4,w5],[w0,w27,w2,w1,w71,w3,w4,w5],[w0,w27,w2,w1,w19,w3,w4,w5],[w0,w27,w2,w1,w3,w11,w4],[w0,w27,w1,w19,w3,w4,w5],[w0,w2,w275,w1,w3,w4,w5],[w0,w2,w277,w1,w3,w4,w5],[w0,w2,w172,w1,w3,w4,w5],[w0,w2,w280,w1,w3,w4,w5],[w0,w2,w173,w1,w3,w4,w5],[w0,w2,w65,w1,w3,w11,w4,w5],[w0,w2,w119,w1,w3,w4,w5],[w0,w2,w1,w121,w3,w4,w5],[w0,w2,w1,w92,w3,w4,w5],[w0,w2,w1,w223,w3,w4,w5],[w0,w2,w1,w224,w3,w4,w5],[w0,w2,w1,w292,w3,w4,w5],[w0,w2,w1,w45,w19,w3,w4,w5],[w0,w2,w1,w45,w3,w4,w5],[w0,w2,w1,w303,w3,w4,w5],[w0,w2,w1,w66,w3,w4,w5],[w0,w2,w1,w55,w19,w3,w4,w5],[w0,w2,w1,w55,w3,w4,w5],[w0,w2,w1,w304,w3,w4,w5],[w0,w2,w1,w71,w3,w4,w5],[w0,w2,w1,w19,w3,w11,w4,w5],[w0,w2,w1,w3,w4,w506,w5],[w0,w2,w1,w3,w4,w507,w5],[w0,w2,w1,w229,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 148) (nx := stop_x_8) (decHints stop_P 11033 [0x61df3e050e07c0e0,0x80e08c0e02b0e01,0xc666c91e010e018e,0xdf6c2e0dffb6c96,0x1e16c11e06c0fbed,0x1e11e06969101fe0,0xdf1b1e25e01e11e0,0x1e06223b3b1e2611,0x18f3228b0e28b0e2,0xe21b0e20b0e2a0e2,0xe060f02044220050,0xe232280e28b0e20,0xe21b206600b0e20b,0x1b30e1b8b1b1b1,0x608b6020203e1b33,0xe03e20b60662e06,0xb31e0b30031e202,0x50e427c50e423030,0x844284420e00e43b,0x281df4121442dc44,0x2e581e522550440,0xe048044040205e50,0x20032828440411f2,0xb0dc2e800820b20b,0x121df1b1e200e200,0xe210e26223b3b1e2,0x30e230e28b0e28b0,0x50e21b0e296f0b22,0x8b3e2f2f122441e2,0xb2230e230e280e2,0x8b1b1b1e21b21661,0x111b1b1e31b30e1b,0x316618b611e21b1b,0xb1e31be21e13313,0xc50e423311330b11,0x421120e43b50e427,0x1df4020442844284,0xe522551441ec4457,0x441422155118e581,0x281e1441471f1481,0x883382120b232328,0xb0e04200311ec811,0xb0e0dc22e03b0e01,0xa1e053f0e08b0e08,0x21b0e208f0b1e0fd,0xe26e054f0201b0e,0xe210e20208b0e28b,0x1b1b1e21b21e00b0,0x3e1b1e01b00e1b8b,0x201e20b9e08b3e0,0xb01e0b1e01e22e,0xe0dc2e050e07c4e,0x11e0db14e080e08c,0x6c226c1b1e0961df,0x8b4af1b4affb1b1b,0xf3e01e11b11e01b0,0x11e028b28b19e04a,0xe21e0101e11e0212,0x21223b0e21b0e240,0xe28b0e28b0e2ec0e,0x6f122dbf31e22d31,0x3f1221b0e21b0e28,0x8b0e28b3e2001e20,0x1b22e122320200e2,0x1b30e1b8b1b1b1e2,0x8b111e21e11b11e3,0xe11e31be21e135e1,0xe050e07c0e01e132,0xb2e080e08c0e0ec2,0xb1e0100561df2e0b,0x5affb1b1b6c226c1,0x1b11e01b08b5af1b,0xb28bae05af3e01e1,0x1e11e021211e028,0x3b0e0423e0bb29e,0xe08b0e022e03b0e,0xe053f2e0bb2e08b,0x50e23b0e20b0e0a,0x28b0e26e064f020e,0xb0e210e202080e,0x3b3b1e22b20e03b0,0x3e3b1e03b00e3b8b,0x1e20bbe08b0023e0,0xe01e22b23e02022b,0x202021e00b01e0b1,0xb0e240e20202db0e,0xe28b3e21223b0e23,0xb11e230e230e28b0,0xe23b0e286f11e2d,0xe2001e256f122025,0x2320200e280e28b3,0xb1e22b20e13b0e12,0x11e33b30e3b8b3b3,0xe18b11212e21e13b,0x7e23222b1e23e135,0xf4001e132e11e311,0x2e45e085e052e09c,0xe01e446f80e40405,0xe5855041e01e11,0x1ce04001e1511e05,0xbe07b0040059e01e,0x5e02b00e6f1e088f,0x53551e042f2e06af,0x5086af56af7b54b5,0xe7b382c511551e0,0x81e08031151f1e03,0x5101100e11e07b11,0xf0e0101107b10411,0x2b11e6f3e101105c,0x110042f117af5e1,0x7af7b5cc550b550e,0xe151cc5005587af5,0xb00c1f80e7b0b81,0x102e1817b0081e1,0xdc3e02b1e0cb3e,0xb0e0e6f001de0a2f,0xa2ffb4bfb6c336c4,0x1e14b11e0fba2f4b,0x5b18e0a2f002b4e0,0x1e11e03a2f5ba2f3,0xac6e0101e1a2f2e0,0xb2f00ec3e02b1e0,0x6c6c0e0e6f3e019e,0xf6cb2ffb6cfb6c66,0x4e01e11e06c0fbb2,0x2f60c18e0b2f002b,0x1e01e11e06b2f0cb,0xe050e056e0b2f2e1,0x18e080e080e02b0,0x252e2520e040010e,0x585531f252e23b25,0x23e01e1511e0500e,0x2821be04002b2004,0xe210e2125e02280e,0xe2125e02280e280,0x70f4e01e11e0221,0x92f0e0dc2e0cb0e,0x61df3e0aa3e03c0e,0xe012e010e0361df2,0xe00b0df0012e014,0xb92f2c4b94c334c9,0x2c59fb954b5b92f4,0xe01e14b11e0bc0fb,0x42f91fae092f0093,0x2f992f391ae010e0,0xb2e0232b9232b939,0x92f897b985b32e10,0x101e15b11e01c07b,0xe02b42e054e016e0,0x241f4540e047e082,0x11e0500e58550e42,0x241be04004001e15,0xe11e021211e02844,0xe043e050e03b4e01,0x18e080e08c0e02b0,0xb1e2b0e03b0010e0,0xe3bab0df3b3b2b3,0xb2e01e13b11e03b0,0x1e2b1be0ab0df002,0xb4e01e11e01e11e0,0xe02b0e043e050e03,0x10e018e080e08c0,0x2b3b332b2b0e03b0,0x3b00e3b8b0df3b3b,0x2b2e01e13b11e0,0x32b32b1be08b0df,0xe21e01e11e01e11e,0x62023b0e21b0e210,0xe28b0e2a0e200e2,0xb0e20b2243f3228b,0xe260e260e21b0e21,0xfda223228b0e28b3,0xe21b21e6a1f0b1e2,0xe31b30e1b8b1b1b1,0xe61e21b1baa1b1b1,0x31e237e26aa61e31,0xe21e30b30baa0b1e,0x60e23b0e21b0e200,0xe28b0e2a0e210e2,0xb0e248f0b223228b,0xe260e260e21b0e21,0x1e22d3228b0e28b3,0xe21b21e60b2213f3,0xe31b30e1b8b1b1b1,0xe61e21b1baa1b1b1,0xb1e3abe26aa61e31,0x70f399cb4e30baa0,0x3aa30750f3970399,0x32ba9a9955f3993c,0x74b24f7ada9aeda9,0xb55f24f4b97d3399,0xa24f2ea1ba5b24f4,0x73371ea4b0ea33bc,0xa66f2ea6a5b755f7,0xa39391ea70ea339b,0x33a0b33a333ea239,0x31ca55f2ea8ba33a,0xa2da2e34ea5b0ea3,0x251b7c27c1b5233a,0x8c8b82aa20642460,0x1f0b2d13f388b8c2,0x22c3f1b61bab6ada,0xf1b55f24f1b1bc3f,0x1b4b1b331b1b8b24,0x60c66226bc1baa1b,0x8b28b9baa673368b,0x5b338b2a20b23232,0x22d0e23a3a1caa8b,0xb0e2020210e2bb0e,0xe210e260e23b0e23,0xb11e23228b0e28b3,0xe23b0e248f0b1e2d,0x8b3e200e262023b0,0x32202bb01e28b0e2,0x1e22b21e62b2243f,0x1e33b30e3b8b3b3b,0x1e22b23b3baa3b3b,0x7e22b26aa61e31e6,0x30baa0b1e32b3e23,0x6b944262e323f0b3,0xcc956446b9112611,0x40b646100b0599b6,0xb7897b67b9862e04,0xb0b1a119ba9b63d9,0xdf0e9b3bab4cf9b9,0x6262b90ea3bab9d0,0xbf5f0e9b8b9b2b92,0xe09b9b1e03d9b8b9,0x6680f90bcabab9b1,0xf5fabf5ff5fab99b,0xabab3dab00abab0c,0xb060b00b609babaa,0xd0e09b09b9b0f5f9,0x9b76969a00aa003,0x3d000c6aa0b09b0e,0xa09ba9b9baa0c9b,0x40606b6626b6629b,0x6b6620e060f024e0,0xb61216620606b662,0x601b3e03b0ab0e06,0xab1b0cab1b66226b,0x1b0b1b1b1e01b08b,0xc0e02b0e023e091b,0x90e0a8e08b0e00,0x6262e0602626ee02,0x1e09090b0b8b1e02,0xdf062e050e6fb656,0x1f068e021f020d51,0x6080e67b6862e01,0xb0ab0e09b61a1a66,0xbab1e6ab60ab3e03,0xbab1e0ab00eab0ca,0xe028f24e0ababaaa,0x8b0e00c0e02b2b1,0xa8e00c2e06009b7e,0x6aa62e0601e61e0,0x9b000c9ba9ba9b1e,0x56626b6522e033f,0xb6826e0442254f02,0x6626b66276386626,0xb66b0e601b0e606b,0xcab1b66226b0e63,0xb71b001b1b8bab1b,0x2200e291b1b0b1b1,0x6070e0606060620,0xe66b2e62b6221e06,0xa0e62b61e02b66b2,0x60e06326266b6a6,0x790b0b8b70072626,0xb26b1b0b2700b09,0x6b60b26b60b26b1b,0xb0b26b0b0b212ea2,0xaa1f0b226b0b36b0,0x6b1b61bab6fda22a,0x1b0b0b3b1b1b0b22,0x5c1b1c5c1b6b0b3b,0x1b1b6b1b331b1b8b,0xb0b0662260b1baa,0x73368b69b66b0b06,0xa222b0b9b0ba0ba6,0x3a20b320b20b022b,0xb6b0b22a220ba0b,0xb3032b2b1e0b6b0e,0xb336b0e22b0bbb00,0xb6ba1c0ba0ba0b6,0x23b0e20b30ba3f7f,0xdf0202244220050e,0x2bb0e240e28e0841,0x210e232280e28b0e,0xe22b26063b600b0e,0xb52f23b2e23b23b2,0x33003b30e3b8b3b3,0x2b0e2002b2003e3b,0x6030e0306608b602,0xe03e22b20e00b606,0xb0e28b222b1e2020,0x2bb020e018f31e28,0xb300322a0e20b0e,0xb9cb0b30300b31e,0xb0ea190b910bcb9,0x2ba2ba0b3c90b93c,0xb1adb1fda0b2b91a,0xcb99bcbf6fcbf7f0,0xb0aff6fcb9cb0b0b,0x6f3baa3bcb3cf6fc,0xb0b9bccbaacbcbf,0x4faa9b3c9b0af9b9,0x90b99bfdaa33f9b7,0xa0b0ba2b0ea2b90b,0xc0afaa3c23f0bafd,0x3bbbbba1c3caa3c3,0xb40b46b00b52e3b5,0xb80b1e2b02b12b06,0xb0e2b86b8c0b8c6,0x2b1e3bad0b1a0a2d,0xbbb0df3b3b2b3b1e,0xb3b3baa1e3baa2e3,0x9b1c9bbb0df9b1e2,0x1cde2b9baa9badaa,0xeafda1caa1cadaa,0x77002300774423ad,0x6003157732c75344,0x37b7830e10144334,0xcf77303007373877,0xad0df0e73b74d771,0x2b723232b70e33b7,0xd70e17706f0e78b7,0x3f714b0e71771e14,0xf4b06f06f4b7733c,0x14b4b7733ab75b06,0x6f716313314d4b1,0xd0e1713113311771,0xc7170e1772e37374,0x7117a4d115b77330,0x224161966296623,0x9662112f2f122110,0xe161730203629662,0x229611b3e13b1ab1,0x1b8bab1b0cab1b66,0xe21e11b171b331b,0xe10c0e12b11e211,0x1e26e170e130e18b,0xe126123232626ce1,0xb6531e172e173371,0x51df16100215663f,0x10011001181f121b,0xb6830e10171f130e,0x1617303036386637,0xab614b3e13b1ab1e,0x5bab4b0cab4b6633,0xbf28e14b17733ab7,0xe10c0e12b2b1121e,0x10c2e137e17118b0,0xe1612e36367e132e,0x76f172e10c737372,0x3f122566296522e1,0x968211202e144220,0x1966736273628662,0xe63b690e611b0e6,0xbab1b0cab1b66229,0x111b1b71b331b1b8,0x1616161e210e291b,0xb61e21190e161613,0x61e3668b2e692e62,0x2326262b61e12b67,0x18b7337161126623,0x9332933237117791,0x233200e373327332,0x23313f3229332933,0x33b361b769332d32,0xb5b4b1b33229392e,0xa1b1b1e31b38b4b1,0x32237310e31391ba,0xe2337aa672e37676,0x30e23390e38b0e31,0x20e3db133132b2b3,0x3a0e323322322323,0x338f9339aa8b5b2e,0x4220250e23b0e22e,0x2002e2741df01e24,0xb0e2db0e240e210e,0xb22320200e280e28,0x3b2e22b26163b612,0x3b3bcbf23b2e23b2,0x3b3b1e33b30e3b8b,0x2b2e22b2123b3b11,0x613313316618b612,0xe235e22b1e20b0e1,0xe230e28b0e28b214,0xdb11e296f0b1e230,0x311330b110b1e322,0x3073703cb939cb0e,0xba2ba33c9393c3aa,0x303bb02d332b9032,0xc33ac974b07f738f,0xb07f4b1af07f4b9a,0xac4b07f3baa3b4b5,0xb71af773374bac33,0x72d3376f7bbfaa75,0xe3a2baa32b93939,0x5b1afaa5b23f332d,0xb53dbdba5b1d331d,0x743470353b3b33b3,0x8c9832b32b313030,0xb2d303032d3898c3,0xb3b332b2b1e3b0e2,0x332e3b9b0df3b3b2,0x2b332b3b3baa1e3b,0xaa773375b79b0df7,0x2b332b0e32b32bed,0x5b5b335b32b2b30e,0x50e432da32daedaa,0xe0dc040dc04050e4,0xe15e0681e4681e40,0x85e5043e05050e05,0x3e01e1511e0500e5,0xe080e080e02b0e06,0xe042e040e010e013,0x182e01e11e03e81c,0x50e450e41e0101e,0x81e40e0ec040ec04,0x50e05e15e0681e46,0x500e585e5043e050,0xb0e063e01e1511e0,0xe017e080e080e02,0x3e81e018e042e04,0xb3e082e11e01e11e,0xdc97cb796b00f796,0x1df7b0df7796b0e0,0x4946b3c3c7796b48,0x769f9674a46baa67,0xba51df99700a0909,0xe51df97711a17196,0xb7796b05c5c9c5c0,0xf5c7b0dfeb5c6be,0xfc9cc950e959eb0,0x970099115c0e90,0x490049009c09c09,0xb796b10010e01001,0x72b6b672b6be0f76,0x89771716b9709076,0xe900e0f97b980e9,0x1f12e00e19911e0f,0x6056fb0e6560011d,0x6866e0ec060e0ec0,0xb0e05e15e0867b0e,0x1e66c60ab3e03b0a,0x6c0fbab6c0cfb6c,0xc4e065e01e16c11e,0xe060e017e00c0e00,0x1e60c61e018e00c4,0xe00c2e11e03e13e0,0xdc06056fb0e6563,0x7b0e6866e0dc060e,0x3b0ab0e05e15e086,0xfb6c1e66c60ab3e0,0xc11e06c0fbab6c0c,0xe00c4e065e01e16,0xe060e010e013e00c,0x3e01e60c61ce00c4,0x1e0101e10c2e03e1,0x7d70f9c70febcb9c,0xc761df0cf990eacb,0xc14feb3c9c9950f9,0xe01e11e03ceb14f9,0xb1f7d907d9c9c7d2,0x4f7d14feb7d97d7d,0xebacca50ea5aeb1,0x78f9c0aa11eb0ea0,0xc14f014f9c0991f0,0x10010aa004a4a009,0xfae0f9eb910010e0,0x74fa0a0a66f2ea68,0xba80ea8abbfa1a1a,0xa11e0f0ea00e0fa7,0xe400113d12e00e1a,0xe4861df3e450e450,0xe00e180e480e42b0,0x5002e585e500e451,0x40442f044055111e,0x10010e0100104804,0x84d114d3d003d1e8,0x4010a88111e8008,0x45040440011bb10,0x41100448040446cf,0xf14514144000e100,0xe010414481414484,0x5002e585e50e0110,0xd3d003d1e855111e,0x88111e800884d114,0x48e02b4e040010a,0x585e5042e055e010,0x43e089e01e1510e,0xac05e11e815e042e,0x17e08af2e011f8e0,0xf7b52c55755052e0,0x11551e05088af58a,0x8e07b2e0a8f002c5,0x807114d1e087b784,0xc3e07b7b17b181e0,0x3b720fb3f20f73b5,0x9b00b0742b46b0ea,0x70b72b702b0740b4,0x3fd2f71db3f2b70b,0xe14d4d0e11d7d2fb,0xb15c5cb3f5c14d71,0xf6b2c6b59b2c9b56,0x2fd2f5c6b79f7751,0xaa79f5cd6fd2f5cd,0x9b014d5c110e5cad,0x7146b051f01451f4,0x1d2fb3f1751f151f,0x4d1a11aa11b3fd2f,0xb7b9b86b0e14d0e1,0x6b0a0aad6b89b7b6,0x17aa776b76b0e7ad,0xaa60dfad77114d17,0x4a11a4d114dadada,0x442b004004404450,0x400448042b400400,0x43e5681df04044dc,0x5002e58552e4cb45,0xf30038383880e05e,0xe00e481e4351f351,0x800881e498f44040,0x7c0e0500dc0dc3e,0xe080e021f0e02b8e,0x2f3e010e043e08c0,0x2c4c2c4c774c4c07,0xe079f02c27f4c27f,0x3cf002c4c114c4c1,0x727f76dae027f2e0,0xdf07114d1e02cf0,0xe04d04d116d1e0a6,0xbaf2e171f8e1cb11,0x50e11e01010e00e1,0x5baf7b5cc559b550,0x1e151cc500558baf,0x1107b10110c8f10,0x3d87b7b811011041,0x7b7b07b081e19b00,0x101e14110103e181,0x57e0145e10102b0,0xde0500e585e5042e,0x1e86e042e043e08,0xfc6f20f9b3bfc5e,0x31742b490ea3b9b2,0x7372b912b1943471,0x6fc2f9b5ba4f2b93,0xb1e03d3d5b9bc2fc,0xfcfcc6ffc1e03d9,0x7780f9cc957cc759,0x2ffcc2fc2ffc980f,0xfc3dfc00fcfca4fc,0xc1f4700fcedaa80f,0xf0c1f70471c1f004,0x4fc2f0c2fc6f07c1,0xa00aa003d0e03d0a,0x9b7877b97b7890e0,0x7979ed71a1aed99b,0xd7aa99b7003d09b0,0xededaaa4fed3d003,0x1411441445140a0a,0x8142b411411442b1,0xc41251df14144144,0x58552e4ac4543e5e,0xbc1f3e80e155118e,0x81e40b110b0bc1f0,0xe84140e13e4b8f44,0xe151ec11ec88113,0xe12b1001e100117c,0xe18c0e180e181f0,0x80f0e11e0111e04,0x5d9d5d9d9b9b9d9d,0x9d9d5d17f9d17f,0x8cf101e180f15d9d,0x13e011017f10110,0x3d9b17f9bd0f10,0x13d003d1e17cf19b,0xe05001103d2e1a4f,0x80e02b0e048e03b0,0x10e094f3e08c0e0,0xb3b2b3b1e2b03b3e,0x1e03b00e3b5b0df3,0xe02b003b3b113b3b,0xb112b1e02b01e2be,0xb0df116d1e0c0f02,0x13b0e1511e0d8f05,0x12b0e141001e1001,0xe094f0e18c0e180e,0x1e2b03b0e11e0111,0xe3b6b0df3b3b2b3b,0xb101e13b13b3b002,0xb10013e010101102,0xc0f1e12b12b002e2,0x8f2e1c0f16b0df00,0x5525251e4540110e,0x3b44ae581e53b454,0x9f2e4f8f4487e42,0x23828288431f21e4,0x4284428423b23b23,0x29f44282f44219f4,0xcf2e83384225f442,0x57c553b544530b3f,0x57c57c7be20df585,0x43b557c557c557c5,0x482f4dcf4848431f,0x3b83b7b8425f4ecf,0xf3b25f3b52f3b82f,0xdf7b87b87b87b8cb,0xf0e082f25f82f641,0x7796b05c3e0cb000,0xf4cf9f2c4c6b4c,0xe09d0fb950e9592c,0x9f0e092e01e14c11,0xf93e0aa3e03c0e0f,0x11e0d8f2e0a2e094,0xafe0900e8f11e0a,0x672b6b796bf9f76b,0x8972e192e0672b6b,0xd11e0d0f07b980e9,0xe053e016e0101e16,0xe58552e43b4542,0x9cf42e01e1511e05,0x41be040047e082e0,0x1e11e01e11e0481e,0x6c90fc3e0507c4e0,0x6c6e0dffb6c96c66,0x6c11e06c0fb0e0df,0xc0e040e0db3e01e1,0xf0010e018e080e08,0x11e069691de0741d,0x507c6e01e11e01e,0xc6b6c666c6b05c3e,0xbfd0df6c5e0dffb6,0x3e01e16c11e06c0f,0x80e08c0e040e0bb,0xe0841df0010e018e,0x1e01e11e066b66be,0xe0cb070f4e0101e1,0x2c4c94c774c907d3,0x2ea6ca2c12f4c12f,0xe01e14c11e09d0fb,0x12f0e090e0b71df3,0x4d0e04a003c0e0,0x12f2e0a41df003d1,0xfa797900fe0aa2e0,0x2e19b2e062ea941d,0xe0d0f012f2ea0ca7,0x2e016e0101e16d11,0x66c6c072f3e0507c,0x2f6c12ffb6cfb6c6,0x1e16c11e06c0fb1,0xc0e02b0e0c71df3e,0xe0b6f0012e080e08,0x1e060c60c8e012f2,0xe0ac5e01e11e01e1,0x6cfb6c666c6c0cb2,0x6c0fbf3f6cf3ffb,0x3e0bb1e01e16c11e,0x16e0f3f2e0651df,0xae0f3f2e0051df3e,0x2e01e11e060c60c1,0x39f100f3f2e1f3f,0x5c3e13b120f0e12e,0xbfb6b5abfb9b56b1,0x75f5dab6b9b669d6,0xcabaaabab0c75fab,0xdf0b110105e1ab15,0x1e12b2b110101a71,0xe12b2b1e1061df0b,0x2e14d111d0e175f0,0xdf9b11017cf2e1db,0xf2e19b1e10101f41,0x7b9b86bae1a2e175,0xb0a0aad6b89b7b6b,0x6aa766b66b1619b6,0x175fadaada0c64e1,0x4b3e01b0ab0e07e,0x5363cb650e6336c6,0xb0cfb4bb31df6fb6,0xe14b11e06c0fbab4,0xc0e02b60069e01,0x30e010e013e08b0e,0x1ce00c5e0dc36e0,0x63e13e063630c60e,0xe05e15e0837b6638,0xe05054e0101e10c2,0xe4cb4543e5004042,0xe0500e5855dcf452,0x2b0e023e01e1511,0x3e080e080e0d1f40,0x40e040046e010e01,0x10e010e045e040e0,0x41e11e08383880e0,0x2e05e15e04480e48,0xcb0e12e0101e18,0xcbcb9bcbcb0cb0e1,0x3c35fcb35f5dcb5d,0x101e1cb15d5aa5cb,0x10110110d71df101,0xe100e10dba1103c,0x1011049f100e10db,0xe10a11011035f,0x35f9b3c1100139f1,0x6f2e19baad41df9b,0x13c17b35fa7ba3c7,0x355cc05ccab1e01e,0x44cb1b0dfcb54b55,0x37f537f7b5f8f5cb,0x2b0cc511554b0058,0xb7b0fbfd1f62b603,0xf101b6f044087b07,0x3003837b3880e08c,0x3437f837f483119b,0x1f411e41df9b41e0,0xc7b1187b7b07b087,0x517c0e1dc01049fd,0x559b55080f0e1011,0x558daf5daf7b5cc,0x1e1001e151cc50,0xe12b0e1e71df0e1,0x1e11e041180e18c,0x10daf10110251df1,0x7b81001001001001,0x7b081e19b003d87b,0xe010103e1817b7b0,0x7570fc3e03b020f0,0xcab77664c7fb750e,0xe0ab00c65fab65f2,0xf36e02cabaaabab1,0xf31e02b2b3e0871d,0x5f0e02b2b1e0f51d,0xcf2e0bb2e05b0e06,0xe0551df71e03d002,0x74e0a8e065f2e075,0x1aed7060877b0e78,0x6aa764e06760e71a,0xe065fedaeda0c1e0,0x66c60ab3e01b0ab6,0xcf6fb650e6ac652e,0x6c0fbab6c0cfb6cb,0x60069e01e16c11e0,0x17e08b0e00c0e02b,0xc5e0ec66e060e0,0x13e01e60c64e018e,0xe15e0867b0e6863e,0x5056e00c2e11e05,0x4ac4543e5004042e,0x500e5855ecf452e,0x2b0e023e01e1511e,0xe080e080e0a3f400,0xe040e040046e017,0x3e80e0411e017e04,0xe04480e4841e11e0,0xcb7e082e11e05e15,0x2cac77acac0ac2e0,0xac2c45fac45f2cac,0x81df6e0ac02c5aa5,0xb5e0bba0e03c5e01,0x3e045f2e059f3e0b,0x45f71d2e039f4e0a,0xd33f2e07aa351df7,0x2e01d07b45fa7ba1,0x55655cc05ccab001,0xac44ac2b0dfac5ab,0x5847f547f7b509f5,0x62b0cc115cc5005,0x7b7b058fa3f62b6,0x4413cf0e0b6f087b,0xb6007887b6880e0,0xdf7447f847f48611,0x841e10b11f400451,0xfec7b7b17b187b00,0xc1e072f2e0ec1059,0xf7b52c5575500507,0x11551e0508aaf5aa,0xaf2e0681df7e02c5,0x2b0e0381df00fe0a,0xb7847e080e08c0e0,0x81e0807114d1e087,0xb443b4e07b7b17b1,0xb553b6553b3b5503,0x3b53e0df3b52b552,0x3b553b553b500558,0x42b02b4044004400,0xe040404004004040,0x888c68c6b881e2b1,0x6f6b1616b69f60e4,0xe2b002b2b82b2b8a,0x97b8987b7b07b083,0xe450d1f090a51df,0x5002e586e52e4540,0x40464f04400e45e,0x1e0404040e0d1f04,0xe2f81e43c81e4bb4,0xc51df0e41e02b0e4,0x66b60071e8441414,0x3b109092e800866b,0x3b6553b3b5513b44,0x4e0df3b52b552b55,0x11553b553b5583b5,0x12b41440144013b5,0x114114141414142b,0xc68c9881e2b11014,0x21df7060769f6888,0x113e2b82b2b80e42,0x7b17b187b8782b2b,0x517a3f11e51df97b,0x8e586e52e45410e4,0x1456f14410e45511,0x140e1a3f14141414,0x81e43c81e4db4110,0x40404951df0e4b0f,0x7671e84400e12b0e,0xc71198112e861196,0xf996b00f5c00f5,0xc6b7d0e96b96bcb9,0xa00f00f5cf1f00f5,0x5c2eafca20f2ea3b,0x6b09771df906b1ea,0xf1ff1fd6f6b996b9,0xa68f2ea941dfad6f,0x4ea351df2ead41df,0x96b581dff1f0e96b,0xfda9a2da9a3c3c0e,0x2b2ea96b96b2da9a,0xfa92ea92ea9a2ba,0x6f2eaf1faf1f2eac,0x74bd9f71eaadaead,0x33c3f97c9537c359,0x9f4b3afd9f4b9c3f,0xa0e4bfc33fc4b5bd,0x33747034307fc4ba,0xcf732d375b73af77,0x313db32b3edaa71,0x2d13f3838c98c389,0xe39392b31a032b9,0x2d35b3a3943f332d,0x3edaedaa5b3af5b3,0xf6b9b5cc9f9b2d3a,0xb6ba80df0b0ba80d,0xf5c7c6b50b7c0b56,0xbc5c1cc9f5c2afc9,0x6bbc5caa0e5cbcaa,0xb00b40b06b6b0b0b,0xdaa9b1c9b2af9b46,0x2b0b4cf9bafda9ba,0xb6b0b6b0a1abb0b,0x8f0bafda0b0baa6b,0xb80b8c6b8c0b86b4,0xa1f0b2b0b0a0a2b6,0x1cafda1cadaa1c2d,0x4b1e0aadaaada2af,0xb7c2e0504b4c334c,0xdf05b85f4b85f2c4,0x2c4b114b4b1e0b80,0x2b05cfbe085fbe0,0xf53f2e035b35b42e,0xf3e08c0e08031151,0xe085f0e010e0361d,0x52e011e085f115b1,0x7b57c2e0501b5225,0xb551e05089af59af,0xcf9e09afde02c550,0x3e027b8b7b280406,0x8e08c0e08020b20b,0x80b83e010e0661df,0xb0b9dbc0112e07b,0xf5d1c7c2e151bc9d,0xc00bcbc1c95fbc95,0x10101e1c80df15db,0x11095f1011001100,0xb110010088f0e010,0xc1f0b1c0b1c42e12,0xc0e18186f2e10b00,0xe0111e0361df0e18,0x2e195f195f001c0,0x511b522551e10010,0xaf5caf7b57c11212,0x122e1514b553558c,0x1caf1e1021200e12,0xb7b281421e184f5e,0x81121211232327b8,0x102461df1128c112,0x7b338020e120e120,0x7e5220e500e405e1,0xf45442423b0df454,0x3005e5002e585519,0x4e40044dc3004400,0xe4004030480440,0x32834e0223344047,0x31e0232322020332,0xd61df30e23380e38,0x2042844284331313,0x42271df0e4220040,0xdf32e83030342dd4,0x5535504403030371,0x7b57c4b557c3554b,0x54b50055857f557f,0x44004040cc55cc5,0x400457f057f40440,0x3b8f404451df0400,0xc0337b381e0dc32b,0x83dd3780df18f30d,0x1df0e4838c7b8c38,0x36f31dd13f61dfa6,0xc7b87b87b7b07b08,0xe40dc0dc0471dfd,0x7c452e43b4544e50,0x42b05e5002e5855,0x40e0dc04804402e4,0x442b0e404551df0,0x32b32b300338381e,0xe41e0dc0e480e484,0x8008441414671df0,0x1b01bab00dc0dc2e,0x1b1b060df22060df,0xf7c1b527c23ba9f5,0x9f1be9fa9f1b7cac,0xb1b4b1b001b1b8ba,0x200600200bc1b111,0xbe9f0e9f0c046004,0xc8f101651df2e08,0xdf28b2670df8b0e,0x61df0bdc200dc367,0xc8b8c288bebf2120,0x1df0b421e0dc3828,0x5b008b81f20e1297,0x10d71dfdc1c118b,0x47e5220e510e41dc,0x9f45442424b0df45,0x20b1155118e58552,0x4e40144ec0b01441,0xb144149b1481441,0x211222b0b0e41141,0xb23238282881120,0x1df0b5e81e122122,0x2840e20b0b0303d6,0xd442271df442844,0x8338442211412242,0xb11f71df0b881818,0x55cc550b55144130,0x67f7b57ccc557c0b,0x155cc55cc55867f5,0x440144014141cc51,0xe41df1467f167f41,0x2b0b41141198f414,0xdf87b0b800e1ec0b,0xb1ec10b0b0d0b880,0x888c7b8c0b8896f0,0xd00bf61dfb61df,0x187b87b80e444f0b,0x11081dfec7b7b17b,0xb4544e510e41ecec,0x118e58557c452e43,0x4814412e4142b155,0xe1ec14414f41df1,0xe2b1e800e1442b44,0xdf0e480e4842b112,0xe1ec0e40404071,0xb0ec11ec8112e844,0xdf22570df1b01ba,0x27c23bb9f51b1b57,0xfb9f1b7cccf7c1b5,0xb001b1b8bb9f1be5,0x200bc1b111b1b4b1,0x5f0c046004200600,0xe0051df08be5f0e,0x2e5f8b0e01010a8f,0xf200f51df3e5f28b,0xc288bec212ec0b28,0x1e0171df3828c8b8,0x8b420e12ec0b21f2,0x81dfec1c118b5b00,0xf04b89f9c00ec101,0x9fcb4b9eb33eb989,0xf70f4bcb370f3cb8,0x4b04feb4b641dffc,0xb1f59cc954b5b04f,0x110e4bbc00bc4bcc,0xc09979700900bc4b,0x41df005b04f004f9,0x478f49c0049b6fa,0xec00dc010049fdc1,0xe0f90e0ec100159f,0x232b9232b9e0f393,0xb331310b0b300b03,0xf3c304f5b04f33c5,0xdfe61dfd61dfc61d,0xf23aa34f94a23f61,0x471dfdc371df3450,0x71df0bdc3a0dc0e0,0x3a1ec0e1081dfecf,0x5b7beb897b985bec,0x1c5b110e5b1c001c,0x440e011dc12e00e1,0xb45455002e585e50,0x405511557c452e43,0x1e40100a10404040,0x4a00a1e841001a00,0x88a11aabf2e42b,0x832f482e43c48488,0x1100db4a488118,0x62e011bba44010a1,0xb1b7d227d1b61bab,0xdf1b1e0dffa0df1,0x3ba50ea331ba8bfa,0x1ea1ba7ca7ca52a2,0xaa33a8b60c66226,0x328b28b1ea4a0242,0xaa2a20ea2d2a232a,0xa8ca82a23ca8aa33,0x3a031202a31ea01f,0xb443b5021a12aa3a,0x5585652b552b0e53,0x2b3b553b553b553b,0x84842b46f2b2b42b,0x82b2b88464646464,0x1df686868685e2b8,0x79b748]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 106 = stop_d_9.length := by decide +kernel
def stop_d_10:=[[w22,w0,w2,w1,w3,w4,w5],[w24,w0,w2,w1,w3,w4,w5],[w31,w0,w2,w1,w3,w4,w5],[w26,w0,w2,w1,w3,w4,w5],[w37,w0,w2,w1,w3,w4,w5],[w60,w0,w2,w1,w3,w4,w5],[w0,w17,w2,w1,w3,w4,w5],[w0,w14,w2,w1,w3,w4,w5],[w0,w27,w2,w1,w3,w4,w5],[w0,w2,w48,w1,w3,w4,w5],[w0,w2,w149,w1,w3,w4,w5],[w0,w2,w1,w19,w3,w4,w5],[w0,w2,w1,w3,w11,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 106) (nx := stop_x_9) (decHints stop_P 1370 [0x3b3b7c07c41f3b0,0x3c083f31f91f2b2b,0x60f03cbdbd0bdbd,0x121f0d41df0bb0bb,0xf41f0f41df1db0db,0xb3b41f2b41f03b41,0xbd3bbdbd3b2b41f3,0xb3b41f3b003b3bbd,0x1f91f2b041f3b113,0xbd0bdbd02b71f2b3,0x3f081f0e054f0bd,0xbd2bbdbd2b36f101,0xf2f112b44f002bbd,0x42fbd11bdbd00bd,0x7cb4f7cb4f3b3b01,0x1df43f60f50f3b3b,0xbb8cf52fb0fe2f74,0xb3c3c1e90f3c3c0e,0xbfddbfda1f56f0e2,0x4f3bb4f3b39ff7fd,0xf3b2bcb3b3bcb2bb,0x3b3b3c90f3b90f90,0x3bfd3b3bbb3b3bbb,0xc2b44f53f2bb4f3b,0x33f1ebb3c90f90f3,0x3c2b90f2b74ffdfd,0x2bbb2b2bbbbb2b2b,0xcfd3c1ebb23f2bfd,0xb3b1ebb08fbb90f3,0xf3b3b7cc4f7cc4f3,0x32f941dfbbf21f11,0xd0edb7cf611df01f,0xf66f3c1d1ea0f3c1,0xb6fcbfbb2dbb2da1,0x2bc4f3bc4f3b0e2b,0xfa0f3b2bac3b3bac,0xb2d3b3b1da0f3ba0,0x3b3bdb3b3bc4f3b3,0xf1d2bf2f76f2bdb,0x28f2d2dabf1da0fa,0xd2b1d2ba0f2b1edb,0x2bdbdb2b2b23f2b2,0xedba0f1d2d1ddb2b,0xb43b52b41edb38f2,0xb40e2b83f2b43b52,0xb4c51dfca0df2b82,0xbb2b2b410f3c2b82,0xb2b2b4641df2b2b4,0x443b5841df2b2b4d,0xdf3b52b552b0e53b,0x53b553b5583b5ca0,0x2b2b42b2b3b553b5,0xd1f4dbf48482b71f,0x82b2b884a3f486f4,0xb87b87b87b85e2b8,0x3b4d1fa3fd1f96f7,0xb4bbbb03b07c47c0,0xc42b0b0f4e41df02,0xa6f03c0d3f4d3f03,0xfcf0db4db058f4bb,0xcc55cc550cb44cb0,0x500558d3f5d3f7b5,0x78f40cc55cc55bb,0xf04d3f0d3f40481f,0x468f0bbbb0bb0a6,0xbb00bb87b7b8fbf4,0xb8008828f4d4d0cf,0x3b40bb0bb7b87b8b,0xb4dbdb13b17c47c1,0xc42b101f4051df12,0x58f43c1e3f4e3f13,0xdb84f1dcf1bb4bb1,0xcc55cc551ac44ac1,0x5cc558e3f5e3f7b5,0x1a8f41db51155cc5,0xf14e3f1e3f41436f,0x1db184f1fbf41488,0xd3d98f87b7b8dbdb,0x7b87b8db11db74f3,0x2b0db11dbdb81188,0x1e3b02b03b2b3b2b,0x93f3b3b2b3b1e2b0,0x3b3b111e3b002e3b,0x3f2b2b00e2bbd2b0,0xb0bb02b03c2b2b09,0xf12b0db12b03cf02,0xf00e2b02bc8f2b4c,0x2b2b1012e0c0f093,0xb112b2b001e2b93f,0x3f11c0f93f00c0f2,0xb7c63f3b0010b8f9,0xcbcb63fcb07c03bc,0xb63fcbcb63fcbcb0,0xbb3c30fcb30f30fc,0xb11cbcbbbbb0063f,0x31df2b0bbbb063fc,0xb121df60f0451dfb,0x3c30f030f30f3c02,0xdb194f0bba6f03c,0x4f0ccfacf02cf1db,0xc30f030f30f0dbf5,0x8f0a6f0bb0bbbb03,0xc30f30f3c88f101d,0xbabf11e8fbb00bb3,0xf113c30fbb0bb0b,0x3f3b0bb010bcfbb3,0x73fac07c03bac7c7,0xacac73facac0acac,0x40fac40f40fac73f,0xfdb73fac00acac1d,0x2b0dbdb0dbdb1173,0x2bebf21f069fecf,0x3c1d40f040f40f3c,0xf11cf0bb0bb094f0,0xf03f029f09f0db84,0x1d40f040f40f086,0xb0dbdb168f0e0d8f,0xf1d40f40f1d84f1d,0x1ddb11db33f00f8,0xb40fdb1db1db40f0,0xe2b1e3b0db1019fd,0xb2b3b3e2b3b2b3b0,0xdf0e2bce3be4f3b3,0x4f3c3e2b64f2b351,0xdedf8f1ebb3ce4fe,0xc0e2be4f3e2b98fe,0xe2bdb0e2bbb2b2b3,0x5e2bbbbb3e2b48f0,0xebbe4f3ced3c1ebb,0xb3b2b3b0e2b1e3b1,0x3bf4f3b3b2b3b3e2,0x2b46f2b59f0e2bce,0xde8f1df4ff4f1d3e,0x4f3e2b1edb0cfada,0xe2bbb0e2b3c0e2bf,0xdb7e2bdb2b2b18f0,0xbf4f1dad1d1e2bdb,0xb5583f5483f455ed,0x7c48d83f3b52b553,0xf7b56cf5cf7c53b4,0x5cc55cc55883f505,0x1f2bc8f2bcc55cc5,0x5f482b2b42b431f9,0x4dc4ccfacf405f80,0xa8f4ec429f09f78f,0x882b7b8831fbd91f,0xf2bec2b53f2bdc2b,0x3c405f805f43c876,0x4bbdcbb4251df49f,0xdb4651df551dfb0f,0xb87b87b801f4dbec,0xbdcecdc951df7b87,0xd4fcbcbd4fcbd4fc,0xbf0ff0fcbd4fcbcb,0x3ba7ca3bcb3cf0fc,0xbbbbbaaacbb7cd4f,0x51dfb8fdbdbaacbd,0xcf0ff0f3c96f42f9,0x4faa51dfa94f9cf3,0xaabcfbb58f221df3,0xcdbdbaa19fdbbbbb,0x2ba41df3cf0ff0f3,0xba1f13f2bab51dfa,0xadbadb08fbbabbab,0x3caf0fa3c3c38fdb,0xbbbbaa1dbbf0ff0f,0xabbdbadbdbaa3cdb,0xbbadba0ebbabbbb]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 13 = stop_d_10.length := rfl
def stop_d_11:=[[w0,w2,w1,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 13) (nx := stop_x_10) (decHints stop_P 49 [0xdbbbb2e8d10f9e8d,0x1f60f8d8ddbdb1e8,0xb11f1e10f32f34f7,0x50fdbdb21f01fbbb,0xfe2fbbbb44f1e10f,0xbbbb10fb0fdbdbf2,0x81f10fdbdb10f10f,0xbbdbbb]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 17574175318159593311
def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.not, [14]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [15, 18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 32) (p1 := 49) (p2 := 57) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127893__k14

theorem PEqualNP.Outside.V_meta_127893__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17574175318159593311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17574175318159593311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127893__k14.upper, PEqualNP.Outside.V_meta_127893__k14.lower⟩
