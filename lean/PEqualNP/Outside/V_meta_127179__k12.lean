import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127179__k12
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
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18374966859414961920
def w4 : Nat := 1084258154755919628
def w5 : Nat := 17654379923751630080
def w6 : Nat := 18446462603027742720
def w7 : Nat := 14973571339666640844
def w8 : Nat := 17365598692207165440
def w9 : Nat := 18432332555757604044
def w10 : Nat := 14916149568230969088
def w11 : Nat := 17721934948970067440
def w12 : Nat := 18446479095702163200
def w13 : Nat := 3689345503322124336
def w14 : Nat := 14252984404003309004
def w15 : Nat := 14613277871834974924
def w16 : Nat := 17725892160038831360
def w17 : Nat := 18086185627870497280
def w18 : Nat := 18085043209519168250
def w19 : Nat := 18070969245931993800
def w20 : Nat := 18014673391583296000
def w21 : Nat := 18442521884633399280
def w22 : Nat := 1080880403494997760
def w23 : Nat := 18014674465325120250
def w24 : Nat := 18432388630850633676
def w25 : Nat := 3674993371882992384
def w26 : Nat := 18374686483949813760
def w27 : Nat := 71776119077928960
def w28 : Nat := 17709549861013353924
def w29 : Nat := 723401728380766730
def w30 : Nat := 17578658688232845552
def w31 : Nat := 18442505391958978800
def w32 : Nat := 792363097690933770
def w33 : Nat := 17294086455919964160
def w34 : Nat := 18082228416801733360
def w35 : Nat := 13416428008381659696
def w36 : Nat := 12249977906276641280
def w37 : Nat := 12250066897999035120
def w38 : Nat := 18229723555195321596
def w39 : Nat := 3472328296227680304
def w40 : Nat := 18446727516610621680
def w41 : Nat := 264913582878960
def w42 : Nat := 8444378152304670000
def w43 : Nat := 6124988953138320640
def w44 : Nat := 18374910784321932288
def w45 : Nat := 18374950366740541440
def w46 : Nat := 6125165905790957040
def w47 : Nat := 9944099712153979392
def w48 : Nat := 4972049856076989696
def w49 : Nat := 3530540633703776256
def w50 : Nat := 722838769837279752
def w51 : Nat := 361419384918639876
def w52 : Nat := 18446479147241770764
def w53 : Nat := 720586935663331840
def w54 : Nat := 13892690936171643084
def w55 : Nat := 360293467831665920
def w56 : Nat := 3689292520605548544
def w57 : Nat := 18446687779573189836
def w58 : Nat := 18446475848706886668
def w59 : Nat := 17578393774649966592
def w60 : Nat := 18388477864458649392
def w61 : Nat := 18446686903399861248
def w62 : Nat := 3746713415867891712
def w63 : Nat := 17348130476094714048
def w64 : Nat := 14770906264011328764
def w65 : Nat := 14703351238792891404
def w66 : Nat := 18229670572478745804
def w67 : Nat := 868294004923223244
def w68 : Nat := 18442520853841248000
def w69 : Nat := 1081144286285725440
def w70 : Nat := 14757382013288497344
def w71 : Nat := 18374702976624234240
def w72 : Nat := 57646071807790284
def w73 : Nat := 14757394382794312704
def w74 : Nat := 3689348595698578176
def w75 : Nat := 17361640450346250240
def w76 : Nat := 1085102528146640640
def w77 : Nat := 17365863605790044400
def w78 : Nat := 13889313184910721216
def w79 : Nat := 868082074056920076
def w80 : Nat := 14699973487531969536
def w81 : Nat := 57421771435671756
def w82 : Nat := 14757170082422194176
def w83 : Nat := 225176545447116
def w84 : Nat := 67555025218437360
def w85 : Nat := 17361376567555522560
def w86 : Nat := 1085086035472220160
def w87 : Nat := 18446742978492890880
def w88 : Nat := 280375465148160
def w89 : Nat := 17348147020308742092
def w90 : Nat := 11574251045037015040
def w91 : Nat := 12297641735351828480
def w92 : Nat := 723390690314813440
def w93 : Nat := 12297791853048793224
def w94 : Nat := 12297642465496268970
def w95 : Nat := 6872211557990727680
def w96 : Nat := 11596945995831746800
def w97 : Nat := 18084954904991541930
def w98 : Nat := 723578337436019370
def w99 : Nat := 11574427654092267680
def w100 : Nat := 5787213827046133840
def w101 : Nat := 6148820867675914240
def w102 : Nat := 18158738002157816832
def w103 : Nat := 3327647950551526958
def w104 : Nat := 17216735958916801058
def w105 : Nat := 18374862405810298880
def w106 : Nat := 17723248521768181920
def w107 : Nat := 18084855562397962320
def w108 : Nat := 14178673876263027908
def w109 : Nat := 18446650250148948650
def w110 : Nat := 187647121205930
def w111 : Nat := 4251462920413657856
def w112 : Nat := 3530875984750326016
def w113 : Nat := 4254277713131092746
def w114 : Nat := 15852912584593300480
def w115 : Nat := 15875430926332779600
def w116 : Nat := 5832426432385577200
def w117 : Nat := 4919281870686178508
def w118 : Nat := 17149931685391944704
def w119 : Nat := 13474826163322893056
def w120 : Nat := 6149008514797120170
def w121 : Nat := 17197782431443897344
def w122 : Nat := 13522676909374845696
def w123 : Nat := 3746751529407685290
def w124 : Nat := 18374873400926579200
def w125 : Nat := 14699992179229646080
def w126 : Nat := 14699898720741263360
def w127 : Nat := 18374779942438196480
def w128 : Nat := 18374897590182395904
def w129 : Nat := 13527593556008217258
def w130 : Nat := 17578605705516269760
def w131 : Nat := 578900199373056682
def w132 : Nat := 9800020438561106602
def w133 : Nat := 14771525306237779968
def w134 : Nat := 9838301035402668714
def w135 : Nat := 13546733854428998314
def w136 : Nat := 17293822573129236480
def w137 : Nat := 1152640029898506240
def w138 : Nat := 18226291996584102912
def w139 : Nat := 67818908009165040
def w140 : Nat := 17577605424812667648
def w141 : Nat := 14771737443262513392
def w142 : Nat := 12297818344407081120
def w143 : Nat := 3689517697150995660
def w144 : Nat := 768614333720210090
def w145 : Nat := 720763587668257450
def w146 : Nat := 17510051430386381568
def w147 : Nat := 1085350949055099120
def w148 : Nat := 3675006566022528768
def w149 : Nat := 3674990073348108288
def w150 : Nat := 9838263505978427528
def w151 : Nat := 17216961135462248174
def w152 : Nat := 16204198715729174752
def w153 : Nat := 17149969068787297792
def w154 : Nat := 17216698429492559872
def w155 : Nat := 262705969688302
def w156 : Nat := 15046755950319947984
def w157 : Nat := 15924971278159633664
def w158 : Nat := 18446500132451983906
def w159 : Nat := 15986934255957377024
def w160 : Nat := 2459565876494606882
def w161 : Nat := 13474975696904305408
def w162 : Nat := 18446537661876225092
def w163 : Nat := 13527405908887011328
def w164 : Nat := 4919131752989213764
def w165 : Nat := 11529390970613309440
def w166 : Nat := 6845575888801652480
def w167 : Nat := 18446639212082995360
def w168 : Nat := 176609055252640
def w169 : Nat := 18084767257870336000
def w170 : Nat := 275951648832250
def w171 : Nat := 14902075604643794638
def w172 : Nat := 18446473641093696010
def w173 : Nat := 17723071912712929280
def w174 : Nat := 15914838024376868060
def w175 : Nat := 10127624197330734220
def w176 : Nat := 12610271374108307200
def w177 : Nat := 18446550907555369040
def w178 : Nat := 12659337080509235200
def w179 : Nat := 5832250510525092080
def w180 : Nat := 12249790989299875840
def w181 : Nat := 18446649520004508160
def w182 : Nat := 186916976765440
def w183 : Nat := 6196671613727866880
def w184 : Nat := 18446556061516125440
def w185 : Nat := 12321567108377804800
def w186 : Nat := 17216923606038006988
def w187 : Nat := 5787390436101386480
def w188 : Nat := 6125175870115086080
def w189 : Nat := 14757320200119158920
def w190 : Nat := 3689330050029789730
def w191 : Nat := 17361553176610775200
def w192 : Nat := 17361464872083148880
def w193 : Nat := 11574515958619894000
def w194 : Nat := 12250071364765024000
def w195 : Nat := 3038287259199220266
def w196 : Nat := 4539697694678990592
def w197 : Nat := 18446674533894045888
def w198 : Nat := 4557361348983324672
def w199 : Nat := 12153149036796881064
def w200 : Nat := 6076574518398440532
def w201 : Nat := 18158790778715962368
def w202 : Nat := 18229445395933298688
def w203 : Nat := 278159262022908
def w204 : Nat := 11719107999768421026
def w205 : Nat := 17510262536618963712
def w206 : Nat := 2497847057451721386
def w207 : Nat := 17197820544983690922
def w208 : Nat := 13902824189954408688
def w209 : Nat := 18446518678120772352
def w210 : Nat := 17577817561837401072
def w211 : Nat := 2459715994191571626
def w212 : Nat := 3675217672255110912
def w213 : Nat := 17361588498421825728
def w214 : Nat := 12297679264776069666
def w215 : Nat := 18374742559042843392
def w216 : Nat := 13889366167627297008
def w217 : Nat := 14700029562624999168
def w218 : Nat := 768438411859724970
def w219 : Nat := 18446726485818470400
def w220 : Nat := 263882790727680
def w221 : Nat := 11577242446809702570
def w222 : Nat := 6148909172203540560
def w223 : Nat := 12297652773417781770
def w224 : Nat := 11574438692158220970
def w225 : Nat := 17294102948594384640
def w226 : Nat := 48038393173158570
def w227 : Nat := 17361377598347673840
def w228 : Nat := 12297829379609722880
def w229 : Nat := 13525154109072801792
def w230 : Nat := 6148909175066849520
def w231 : Nat := 12297829379744467466
def w232 : Nat := 12948869965690413216
def w233 : Nat := 12297829382304563200
def w234 : Nat := 12297829379618635946
def w235 : Nat := 13489312229022214656
def w236 : Nat := 12297641734779174912
def w237 : Nat := 17216886076041068544
def w238 : Nat := 4919244341261893632
def w239 : Nat := 6149085781258793200
def w240 : Nat := 12295107361049214720
def w241 : Nat := 17433715636620689408
def w242 : Nat := 18379470802642862064
def w243 : Nat := 17221957393072525056
def w244 : Nat := 18370458792986996976
def w245 : Nat := 1220564491560874224
def w246 : Nat := 1296755218578341888
def w247 : Nat := 17357137537910501376
def w248 : Nat := 1084821096119406336
def w249 : Nat := 12295014589755599520
def w250 : Nat := 1229852478635503856
def w251 : Nat := 12297828652328593920
def w252 : Nat := 1229857632596262656
def w253 : Nat := 13525341713244334752
def w254 : Nat := 4921392383256185932
def w255 : Nat := 17216886368098844876
def w256 : Nat := 12297829381900337152
def w257 : Nat := 17216875037975117824
def w258 : Nat := 17216885345896628224
def w259 : Nat := 12297829382472335360
def w260 : Nat := 18442240478376099840
def w261 : Nat := 12297829382472337920
def w262 : Nat := 18442256971050520320
def w263 : Nat := 18446744069414584320
def w264 : Nat := 12658122847609163520
def w265 : Nat := 18422724877111787520
def w266 : Nat := 13524516048731159472
def w267 : Nat := 12320347721359687920
def w268 : Nat := 18084954904823070720
def w269 : Nat := 13527600178847789232
def w270 : Nat := 4919326022949991668
def w271 : Nat := 13527611517561453312
def w272 : Nat := 6148914329027608320
def w273 : Nat := 4919337361663655748
def w274 : Nat := 12948693356635160576
def w275 : Nat := 5497853135693827148
def w276 : Nat := 2863311530
def w277 : Nat := 12948869962675519488
def w278 : Nat := 3014893728
def w279 : Nat := 12655308057587265440
def w280 : Nat := 18446744069666246400
def w281 : Nat := 723655603897692400
def w282 : Nat := 720856316012199680
def w283 : Nat := 17723336826295808240
def w284 : Nat := 18443928228725128960
def w285 : Nat := 18446744073541058560
def w286 : Nat := 723672160828129280
def w287 : Nat := 3689557434188427504
def w288 : Nat := 14757434996005073136
def w289 : Nat := 17207315197258934784
def w290 : Nat := 13489312225881489408
def w291 : Nat := 3140725248
def w292 : Nat := 1083695196212432650
def w293 : Nat := 18443912766842859760
def w294 : Nat := 48132216722554880
def w295 : Nat := 47851476196393130
def w296 : Nat := 2831285391855370
def w297 : Nat := 17721664537829048320
def w298 : Nat := 12297922110816976640
def w299 : Nat := 1082551661169606400
def w300 : Nat := 12295108391841366000
def w301 : Nat := 6869677183688113920
def w302 : Nat := 6194121777542983920
def w303 : Nat := 16204128071568064512
def w304 : Nat := 18374399485611405552
def w305 : Nat := 1012758004473004032
def w306 : Nat := 1157513409570337008
def w307 : Nat := 17149894301426122752
def w308 : Nat := 18441958634029907712
def w309 : Nat := 66991774614945792
def w310 : Nat := 1225072557988839168
def w311 : Nat := 3689572896070696704
def w312 : Nat := 281406257299440
def w313 : Nat := 6148908831469465600
def w314 : Nat := 18379172491392184320
def w315 : Nat := 6151635617443676160
def w316 : Nat := 18445242875264368640
def w317 : Nat := 12658117350051020800
def w318 : Nat := 12297834877167865600
def w319 : Nat := 4919127340053479616
def w320 : Nat := 1229781835013369904
def w321 : Nat := 18422730374669930240
def w322 : Nat := 12295003594639319200
def w323 : Nat := 6147501797319659600
def w324 : Nat := 72056494543077120
def w325 : Nat := 14757451334060670924
def w326 : Nat := 14757170958595522764
def w327 : Nat := 5788621204625551600
def w328 : Nat := 18229710309516177648
def w329 : Nat := 18432387754677305088
def w330 : Nat := 3689573990428311552
def w331 : Nat := 17216323083710540448
def w332 : Nat := 3689309013279969024
def w333 : Nat := 18446744072850505728
def w334 : Nat := 12297818341543772160
def w335 : Nat := 3689557433329385472
def w336 : Nat := 12297828649465282560
def w337 : Nat := 3689572895211651072
def w338 : Nat := 18446744073708503040
def w339 : Nat := 4503595332403200
def w340 : Nat := 18446744073708506880
def w341 : Nat := 4487102657986560
def w342 : Nat := 4919140583441976396
def w343 : Nat := 4919132337104766156
def w344 : Nat := 17940089119807373312
def w345 : Nat := 8608349214746279936
def w346 : Nat := 17651002172490708212
def w347 : Nat := 17650732843681447936
def w348 : Nat := 4968672104816067828
def w349 : Nat := 12252792698994076170
def w350 : Nat := 5711777382218878788
def w351 : Nat := 17650807902529930308
def w352 : Nat := 18393901841219077188
def w353 : Nat := 17072196900484849824
def w354 : Nat := 17365863666171248640
def w355 : Nat := 18419899089289257120
def w356 : Nat := 70644695842880250
def w357 : Nat := 18084768331612160250
def w358 : Nat := 18446473598144023040
def w359 : Nat := 17725886662480691200
def w360 : Nat := 723666641963645690
def w361 : Nat := 18377512271783528970
def w362 : Nat := 723671108729634570
def w363 : Nat := 18397485201154441040
def w364 : Nat := 18397292786619535440
def w365 : Nat := 17207390840222969548
def w366 : Nat := 4957412933946328268
def w367 : Nat := 13489125312045449216
def w368 : Nat := 18081952508102574080
def w369 : Nat := 18082217421685453040
def w370 : Nat := 6192543978356758000
def w371 : Nat := 18082139425079339520
def w372 : Nat := 17361657973812822000
def w373 : Nat := 17339123139398922400
def w374 : Nat := 18422537230001766400
def w375 : Nat := 281105609588650
def w376 : Nat := 17362783942439403520
def w377 : Nat := 18446479138651836170
def w378 : Nat := 18422818335611355050
def w379 : Nat := 1083959766197927850
def w380 : Nat := 18422553765625859850
def w381 : Nat := 17364456273855836410
def w382 : Nat := 17364191317323284480
def w383 : Nat := 18446463333172183210
def w384 : Nat := 18398611856975790080
def w385 : Nat := 45300909867069680
def w386 : Nat := 17364192047467724970
def w387 : Nat := 48115702584504570
def w388 : Nat := 48131851661541290
def w389 : Nat := 18422630688490149120
def w390 : Nat := 17721757996317431040
def w391 : Nat := 18085032171453214960
def w392 : Nat := 17339122452204154880
def w393 : Nat := 1083695153262759680
def w394 : Nat := 6147694899049332720
def w395 : Nat := 12320160764286075120
def w396 : Nat := 12657946198299774720
def w397 : Nat := 12297906648934707440
def w398 : Nat := 6149101243141062400
def w399 : Nat := 14757357729543400106
def w400 : Nat := 18442428082547632800
def w401 : Nat := 14757245141270676548
def w402 : Nat := 18442334280461866320
def w403 : Nat := 18398892232440938240
def w404 : Nat := 17207409531920646092
def w405 : Nat := 18082233914359873520
def w406 : Nat := 5832162549594849520
def w407 : Nat := 6193857894752256240
def w408 : Nat := 6869413300897386240
def w409 : Nat := 18446463633819894000
def w410 : Nat := 18378908608601456640
def w411 : Nat := 1080863910820577280
def w412 : Nat := 16492674420480
def w413 : Nat := 12297922840961417130
def w414 : Nat := 18428941610357145792
def w415 : Nat := 18378077429350272012
def w416 : Nat := 868349255382531852
def w417 : Nat := 18226067696211984384
def w418 : Nat := 3688729501932519408
def w419 : Nat := 14770681912099602672
def w420 : Nat := 14973359357260730112
def w421 : Nat := 3472540227093983472
def w422 : Nat := 1084258103216312064
def w423 : Nat := 17577830755976937456
def w424 : Nat := 18216198479838769152
def w425 : Nat := 18442296759627559728
def w426 : Nat := 6148914326164296960
def w427 : Nat := 17678035916428738560
def w428 : Nat := 12297817657212313600
def w429 : Nat := 6193856863960104960
def w430 : Nat := 6869396808222965760
def w431 : Nat := 12297818387356754090
def w432 : Nat := 12658210811234942890
def w433 : Nat := 11577066524949217450
def w434 : Nat := 13892479829939060940
def w435 : Nat := 18446727512315658240
def w436 : Nat := 12297834898642698240
def w437 : Nat := 18422724877122972330
def w438 : Nat := 72057589742960640
def w439 : Nat := 14754004313567183040
def w440 : Nat := 723407225938906890
def w441 : Nat := 3689573114254983168
def w442 : Nat := 17940362863843014904
def w443 : Nat := 8574984534393648896
def w444 : Nat := 18446612720724707464
def w445 : Nat := 11038065953290
def w446 : Nat := 18422817605466914560
def w447 : Nat := 1085097073538173450
def w448 : Nat := 14757432788391882478
def w449 : Nat := 17361652519204354810
def w450 : Nat := 18226345803934399728
def w451 : Nat := 17361654726817545468
def w452 : Nat := 12658122850304700330
def w453 : Nat := 14757183328101338124
def w454 : Nat := 12249978636421081770

def s0_T : Nat := 18145279773672274896
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[4,7,8,11,13,14],[0,3,5,10])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [16,128,256,2048,8192,16384]
def s0_QM : List Nat := [1,8,32,1024]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 6 4 16 1118481 16777215 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 8391460049216894068
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,16,32,64]
def s1_QM : List Nat := [1,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 4 2 4 85 255 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 6138499958182008112
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[4,5,8,12],[0,6,9,13])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [16,32,256,4096]
def s2_QM : List Nat := [1,64,512,8192]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 1 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 17402174496269463936
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[7,8,13,14],[0,3,5,6,9,10])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [128,256,8192,16384]
def s3_QM : List Nat := [1,8,32,64,512,1024]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 4 6 64 266305 16777215 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 15625477333024561368
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [8,16,128]
def s4_QM : List Nat := [2,4,32]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 3 3 8 73 511 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 17708423943926379968
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[6,7,10,13,14],[2,4,11])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [64,128,1024,8192,16384]
def s5_QM : List Nat := [4,16,2048]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 17722725566550099200
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (1085102592571150095,4,[0,1,4,3],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (6148914691236517205,5,[1,2,4,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (1085086035472220160,3,[3,0,1],true) := mkSlice (w := 16) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (3674993371882992384,3,[4,2,0],true) := mkSlice (w := 8) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_6 : SliceProp true s6_R s6_T (280375465148160,3,[1,2,0],true) := mkSlice (w := 8) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_7 : SliceProp true s6_R s6_T (14757395258967641292,4,[0,4,2,3],false) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(1085102592571150095,4,[0,1,4,3],false),(12297829382473034410,5,[1,3,2,4],false),(6148914691236517205,5,[1,2,4,3],false),(217020518514230019,3,[0,3,4],false),(1085086035472220160,3,[3,0,1],true),(3674993371882992384,3,[4,2,0],true),(280375465148160,3,[1,2,0],true),(14757395258967641292,4,[0,4,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_7
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[8,10,14,15,16,17,20,22,23,24,26,28,29,31],[0,1,2,4,6,7,9,11,12,13,18,19,25,27])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [256,1024,16384,32768,65536,131072,1048576,4194304,8388608,16777216,67108864,268435456,536870912,2147483648]
def s6_QM : List Nat := [1,2,4,16,64,128,512,2048,4096,8192,262144,524288,33554432,134217728]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 8 8 16383 14 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,65535]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[3,5,0,4,2,1,6,7,8,10,12,13,14,19,9,11],[17,18,15,16,31,20,21,23,25,26,27,28,30,33,34,35],[22,24,29,36,38,39,41,32,37,40,42,43,45,46,47,48],[49,50,52,58,59,60,61,62,63,64,65,66,67,68,69,44],[51,53,54,55,56,57,73,70,71,72,74,75,76,77,78,79],[80,81]]
def s6_d_3 : List (List Nat) := [[w4,w1,w5,w6],[w7,w2,w5,w6],[w1,w2,w8,w5],[w2,w5,w9,w6],[w1,w10,w11,w6],[w7,w11,w3,w6],[w1,w11,w3,w12],[w13,w11,w3,w6],[w14,w2,w3,w6],[w15,w2,w3,w6],[w1,w2,w16,w3],[w1,w2,w17,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 12 = s6_d_3.length := rfl
def s6_d_4_0 : List (List Nat) := [[w4,w1,w18,w3,w6],[w1,w2,w19,w3,w6],[w1,w2,w20,w21,w6],[w7,w2,w18,w3,w6],[w1,w2,w8,w18,w3],[w22,w1,w2,w20,w6],[w2,w18,w3,w9,w6],[w1,w2,w23,w3,w6],[w1,w2,w5,w24,w6],[w25,w1,w2,w5,w6],[w1,w2,w5,w21,w6],[w22,w1,w2,w5,w6],[w1,w2,w5,w26,w6],[w27,w1,w2,w5,w6],[w1,w2,w28,w3,w6],[w29,w4,w1,w3,w6],[w29,w1,w30,w3,w6],[w29,w7,w2,w3,w6],[w29,w1,w2,w8,w3],[w29,w2,w3,w9,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_0 : LevelN true s6_T 4 s6_d_4_0 := levelStep_fast (nl := 12) (nx := s6_x_3) (decHints s6_P 8 [83097824236472]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_1 : List (List Nat) := [[w29,w1,w3,w31,w6],[w32,w1,w2,w3,w6],[w1,w33,w34,w3,w6],[w22,w1,w34,w3,w6],[w35,w1,w2,w3,w6],[w36,w1,w10,w2,w6],[w36,w7,w2,w3,w6],[w36,w1,w2,w3,w12],[w13,w36,w2,w3,w6],[w37,w1,w2,w3,w6],[w1,w11,w38,w3,w6],[w39,w1,w11,w3,w6],[w1,w33,w11,w3,w6],[w22,w1,w11,w3,w6],[w1,w11,w3,w6,w40],[w41,w1,w11,w3,w6],[w42,w1,w2,w3,w6],[w43,w1,w10,w2,w6],[w43,w1,w2,w44,w6],[w43,w7,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_1 : LevelN true s6_T 4 s6_d_4_1 := levelStep_fast (nl := 12) (nx := s6_x_3) (decHints s6_P 6 [50058080442]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_2 : List (List Nat) := [[w43,w1,w2,w3,w12],[w13,w43,w2,w3,w6],[w43,w1,w2,w45,w6],[w46,w1,w2,w3,w6],[w47,w1,w10,w2,w6],[w48,w1,w10,w2,w6],[w49,w0,w1,w10,w2],[w50,w4,w1,w3,w6],[w51,w4,w1,w3,w6],[w4,w0,w1,w3,w52],[w53,w7,w2,w3,w6],[w53,w54,w2,w3,w6],[w53,w1,w2,w3,w12],[w53,w1,w2,w8,w3],[w55,w7,w2,w3,w6],[w55,w54,w2,w3,w6],[w55,w1,w2,w3,w12],[w55,w1,w2,w8,w3],[w0,w7,w2,w3,w12],[w0,w7,w2,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_2 : LevelN true s6_T 4 s6_d_4_2 := levelStep_fast (nl := 12) (nx := s6_x_3) (decHints s6_P 16 [3128694677441248027,1885326237808057]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_3 : List (List Nat) := [[w0,w54,w2,w3,w12],[w0,w54,w2,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4_3 : LevelN true s6_T 4 s6_d_4_3 := levelStep_fast (nl := 12) (nx := s6_x_3) (decHints s6_P 0 []) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4 : List (List Nat) := ((s6_d_4_0 ++ s6_d_4_1) ++ (s6_d_4_2 ++ s6_d_4_3))
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := (LevelN_append (LevelN_append s6_l_4_0 s6_l_4_1) (LevelN_append s6_l_4_2 s6_l_4_3))
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 62 = s6_d_4.length := rfl
def s6_d_5_0 : List (List Nat) := [[w1,w2,w18,w3,w24,w6],[w25,w1,w2,w18,w3,w6],[w56,w1,w2,w18,w3,w6],[w1,w2,w18,w3,w21,w6],[w22,w1,w2,w18,w3,w6],[w1,w2,w20,w3,w6],[w1,w2,w18,w26,w3,w6],[w27,w1,w2,w18,w3,w6],[w1,w2,w5,w3,w6],[w29,w1,w2,w3,w24,w6],[w29,w25,w1,w2,w3,w6],[w29,w56,w1,w2,w3,w6],[w29,w1,w2,w3,w21,w6],[w29,w22,w1,w2,w3,w6],[w29,w1,w2,w26,w3,w6],[w27,w29,w1,w2,w3,w6],[w1,w2,w34,w3,w6],[w36,w1,w2,w38,w3,w6],[w39,w36,w1,w2,w3,w6],[w36,w1,w2,w3,w6,w57]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_0 : LevelN true s6_T 5 s6_d_5_0 := levelStep_fast (nl := 62) (nx := s6_x_4) (decHints s6_P 70 [13417701357106051970,10050715071728555072,10068829701191456091,4991873415453025732,869118581316367029,14723845102472218562,11284]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_1 : List (List Nat) := [[w36,w1,w33,w2,w3,w6],[w22,w36,w1,w2,w3,w6],[w36,w1,w2,w3,w6,w40],[w41,w36,w1,w2,w3,w6],[w1,w2,w11,w3,w6],[w43,w1,w2,w38,w3,w6],[w39,w43,w1,w2,w3,w6],[w43,w1,w2,w3,w6,w57],[w43,w1,w33,w2,w3,w6],[w22,w43,w1,w2,w3,w6],[w43,w1,w2,w3,w6,w40],[w41,w43,w1,w2,w3,w6],[w0,w1,w2,w3,w58],[w0,w1,w2,w59,w3],[w0,w1,w2,w60,w6],[w0,w1,w10,w2,w3,w6],[w0,w1,w10,w2,w6],[w0,w1,w2,w3,w61],[w62,w0,w1,w2,w3],[w0,w1,w63,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_1 : LevelN true s6_T 5 s6_d_5_1 := levelStep_fast (nl := 62) (nx := s6_x_4) (decHints s6_P 111 [13950855051813854277,18211690845891743176,15763110329742803981,13575205237897843730,3752697993220604,2454479401988980753,17858514660532966417,8138901866156597856,2382932174635536640,274]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_2 : List (List Nat) := [[w4,w0,w1,w2,w3,w6],[w4,w0,w1,w3,w6],[w0,w1,w2,w44,w3,w6],[w0,w1,w2,w30,w3,w6],[w22,w0,w1,w2,w3,w6],[w0,w64,w2,w3,w6],[w0,w65,w2,w3,w6],[w53,w22,w1,w2,w3,w6],[w55,w22,w1,w2,w3,w6],[w22,w0,w7,w2,w3,w6],[w0,w7,w2,w3,w6],[w22,w0,w54,w2,w3,w6],[w0,w54,w2,w3,w6],[w22,w0,w1,w2,w3,w12],[w0,w1,w2,w3,w12],[w22,w0,w1,w2,w8,w3],[w0,w1,w2,w8,w3],[w0,w2,w66,w3,w6],[w67,w0,w2,w3,w6],[w0,w1,w2,w68,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_2 : LevelN true s6_T 5 s6_d_5_2 := levelStep_fast (nl := 62) (nx := s6_x_4) (decHints s6_P 131 [10446116317106157396,3248801842392076055,1234658130978368518,15184366708140806434,15982443555962149336,8146731285177302509,15695175628427736247,15767403424992333693,16378831203388555518,7978745829642984401,1234549674768229150,77310534162]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_3 : List (List Nat) := [[w69,w0,w1,w2,w6],[w0,w70,w2,w3,w6],[w13,w0,w2,w3,w6],[w0,w1,w2,w45,w3,w6],[w0,w1,w2,w71,w3,w6],[w41,w27,w0,w1,w2,w3],[w0,w2,w3,w9,w6],[w72,w0,w2,w3,w6],[w0,w1,w2,w3,w31,w6],[w0,w73,w2,w3,w6],[w74,w0,w2,w3,w6],[w0,w1,w75,w3,w6],[w76,w0,w1,w3,w6],[w0,w1,w2,w77,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5_3 : LevelN true s6_T 5 s6_d_5_3 := levelStep_fast (nl := 62) (nx := s6_x_4) (decHints s6_P 62 [6740818890376504166,1616706173729533184,3683382713479401473,1288911302040892177,6751313]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5 : List (List Nat) := ((s6_d_5_0 ++ s6_d_5_1) ++ (s6_d_5_2 ++ s6_d_5_3))
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := (LevelN_append (LevelN_append s6_l_5_0 s6_l_5_1) (LevelN_append s6_l_5_2 s6_l_5_3))
def s6_x_5 := toC16 s6_d_5
set_option maxHeartbeats 0 in
theorem s6_n_5 : 74 = s6_d_5.length := by decide +kernel
def s6_d_6_0 : List (List Nat) := [[w1,w2,w18,w3,w6],[w29,w1,w2,w3,w6],[w36,w1,w2,w3,w6],[w43,w1,w2,w3,w6],[w0,w78,w1,w2,w3,w6],[w0,w1,w2,w38,w3,w6],[w79,w0,w1,w2,w3,w6],[w39,w0,w1,w2,w3,w6],[w0,w80,w1,w2,w3,w6],[w0,w1,w2,w3,w24,w6],[w81,w0,w1,w2,w3,w6],[w25,w0,w1,w2,w3,w6],[w0,w82,w1,w2,w3,w6],[w0,w1,w2,w3,w6,w57],[w83,w0,w1,w2,w3,w6],[w56,w0,w1,w2,w3,w6],[w0,w1,w33,w2,w3,w6],[w0,w1,w2,w3,w21,w6],[w84,w0,w1,w2,w3,w6],[w22,w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_0 : LevelN true s6_T 6 s6_d_6_0 := levelStep_fast (nl := 74) (nx := s6_x_5) (decHints s6_P 641 [10389869245921304578,5815609686871450692,12890520274225797982,3488888590337973832,3873978775056884400,1289246534356847795,1228464529803751899,14115712892581037692,4328734527863412060,11271877754524844769,2684784354179245740,226060832488825106,13061916667884343842,1288089975727981261,1152959185770524784,1225186219395317776,2690096003613204482,1084561551293284932,8215168040936088356,9008367574270720,798245931450626,6058486483407732737,1303247902863348052,4698204414380155197,72620681501627728,4611792868641605123,12768654932129682517,4991695933003601587,72341268574834693,4958378733548404742,2306796298787042629,4995617969184781091,1225031944192918016,1090773075556696320,3703695641135899237,2617246765450014822,2450556342554600020,13020788473377007570,72063182952284442,1384350156984492321,2477243825016624420,1234604438486937840,4997042116204892706,2385448327401939184,13523982976736804194,3703667612078693500]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_1 : List (List Nat) := [[w0,w1,w85,w2,w3,w6],[w0,w1,w2,w3,w6,w40],[w41,w0,w1,w2,w3,w6],[w86,w0,w1,w2,w3,w6],[w0,w1,w2,w26,w3,w6],[w0,w1,w2,w3,w6,w87],[w88,w0,w1,w2,w3,w6],[w27,w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6_1 : LevelN true s6_T 6 s6_d_6_1 := levelStep_fast (nl := 74) (nx := s6_x_5) (decHints s6_P 246 [15132769995544875604,1220790096815518223,7143327356292232738,3679212559339887667,4399791651657151344,144753065162187283,12437572397831426594,3478279406184702464,7162468479326892806,8099253701171687986,7066695784978247926,6067493509037887795,17514554060375806804,2248179405146940209,3892329725063017237,1288986198302405408,2242811324404158787,17734643957990896150,3223984]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6 : List (List Nat) := (s6_d_6_0 ++ s6_d_6_1)
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := (LevelN_append s6_l_6_0 s6_l_6_1)
def s6_x_6 := toC16 s6_d_6
theorem s6_n_6 : 28 = s6_d_6.length := rfl
def s6_d_7 : List (List Nat) := [[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 28) (nx := s6_x_6) (decHints s6_P 44 [6077965293032068180,13310302596315239499,13172102896767121077,14756521125547589309,312258]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 8 := lowSearch s6_B s6_l_7 (by decide +kernel)

def s7_T : Nat := 8592999207785232192
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[6,9,10],[2,4,5,7,11])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [64,512,1024]
def s7_QM : List Nat := [4,16,32,128,2048]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 15096296302146802048
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(18374966859414961920,3,[2,1,0],true),(17361641481138401520,3,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[7,8,14],[0,3,5,6,9,10])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [128,256,16384]
def s8_QM : List Nat := [1,8,32,64,512,1024]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 63 3 6 64 4161 262143 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,3,1]]
def s8_d_3 : List (List Nat) := [[w43,w0,w1,w2],[w0,w78,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 4 [12816]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 16091607007031779152
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[4,6,8,9,10,12],[0,2,5,7,13])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [16,64,256,512,1024,4096]
def s9_QM : List Nat := [1,4,32,128,8192]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 6 5 32 34636833 1073741823 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 8304764433519899456
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[6,8,12,14],[2,4,7,10,11])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [64,256,4096,16384]
def s10_QM : List Nat := [4,16,128,1024,2048]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 31 4 5 32 33825 1048575 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 18244360477325983024
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[4,8,11,13,15],[0,6,9])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [16,256,2048,8192,32768]
def s11_QM : List Nat := [1,64,512]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 17714120788549120768
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,19,23),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,5,[1,4,2,3],false) := mkSlice (w := 1) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (18374966859414961920,4,[2,4,0,1],true) := mkSlice (w := 8) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,5,[1,4,2,3],false),(3689348814741910323,4,[0,2,4,3],false),(18374966859414961920,4,[2,4,0,1],true),(217020518514230019,3,[0,4,3],false),(1085102592571150095,4,[0,1,3,4],false),(17361641481138401520,4,[0,1,3,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,1,2)]),(0,[(0,1,2)]),(0,[]),(0,[(1,0,3)]),(1,[]),(2,[]),(3,[]),(0,[(3,0,3)]),(4,[]),(5,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[8,9,13,16,20,23,24,26,29,30,31],[0,6,10,15,17,19,21,25,27])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [256,512,8192,65536,1048576,8388608,16777216,67108864,536870912,1073741824,2147483648]
def s12_QM : List Nat := [1,64,1024,32768,131072,524288,2097152,33554432,134217728]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 10 10 511 11 9 512 (ofL [18049651735527937,1075843080]) (ofL [1152921504606846975,549755813887]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[2,9,8,4,5,6,0,1,10,12,13,14,15,3,16,17],[7,18,19,11,20,21,22]]
def s12_d_3 : List (List Nat) := [[w0,w1,w89,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w90,w91,w1,w3,w6],[w92,w91,w1,w3,w6],[w91,w1,w2,w24,w6],[w25,w91,w1,w2,w6],[w91,w1,w85,w3,w6],[w86,w91,w1,w3,w6],[w0,w2,w24,w6,w57],[w86,w0,w1,w24,w6],[w25,w56,w0,w2,w6],[w86,w25,w0,w1,w6],[w93,w1,w2,w3,w6],[w0,w2,w3,w9,w6],[w94,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 3 [2166]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 13 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w91,w1,w2,w3,w6],[w0,w1,w2,w24,w6],[w25,w0,w1,w2,w3,w6],[w25,w0,w1,w2,w6],[w0,w1,w2,w3,w6,w57],[w56,w0,w1,w2,w3,w6],[w0,w1,w85,w3,w6],[w86,w0,w1,w3,w6],[w0,w1,w2,w26,w3,w6],[w88,w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 13) (nx := s12_x_4) (decHints s12_P 65 [10570706647994337464,3694160419627942699,8887488085263496539,6156622067424014491,8884302107618926866,565904299]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 10 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 10) (nx := s12_x_5) (decHints s12_P 33 [4085945811096079584,1419216701550015401,307969608466]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 2238323168904224528
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[4,8,9,12],[0,5,6,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [16,256,512,4096]
def s13_QM : List Nat := [1,32,64,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 4 5 32 33825 1048575 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 6291624682010466128
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[4,6,8,9,10],[0,2,5,11])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [16,64,256,512,1024]
def s14_QM : List Nat := [1,4,32,2048]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 5 4 16 69905 1048575 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 18140776105324379072
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[6,7,8,11,12],[2,3,4,5,10])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [64,128,256,2048,4096]
def s15_QM : List Nat := [4,8,16,32,1024]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 31 5 5 32 1082401 33554431 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 18232154592584769536
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,12,13),(1,25,27),(2,9,13),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (18446462603027742720,4,[3,1,2,0],true) := mkSlice (w := 16) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18374966859414961920,4,[1,0,2,4],false) := mkSlice (w := 8) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(14757395258967641292,5,[0,2,3,4],false),(3689348814741910323,5,[0,2,3,4],false),(18446462603027742720,4,[3,1,2,0],true),(18374966859414961920,4,[1,0,2,4],false)]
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
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(3,0,3)]),(1,[(0,1,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[13,15,16,18,24,27,28,29,30],[0,7,9,10,11,14,17,19,20,21,22,25])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8192,32768,65536,262144,16777216,134217728,268435456,536870912,1073741824]
def s16_QM : List Nat := [1,128,512,1024,2048,16384,131072,524288,1048576,2097152,4194304,33554432]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 6 6 4095 9 12 4096 (ofL [281543712968705,68736258049]) (ofL [1152921504606846975,281474976710655]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,3,2,6,7,8,9,10,11,4,5,12,13,14,15],[16,17,18]]
def s16_d_4 : List (List Nat) := [[w95,w0,w1,w2,w3],[w0,w1,w2,w20,w6],[w0,w1,w11,w3,w6],[w96,w0,w1,w3,w6],[w1,w2,w97,w3,w6],[w98,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 6 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w99,w0,w1,w2,w3,w6],[w0,w1,w2,w18,w3,w6],[w29,w0,w1,w2,w3,w6],[w100,w0,w1,w2,w3,w6],[w36,w0,w1,w2,w3,w6],[w43,w0,w1,w2,w3,w6],[w91,w0,w1,w2,w3,w6],[w101,w0,w1,w2,w3,w6],[w0,w1,w33,w2,w3,w6],[w22,w0,w1,w2,w3,w6],[w0,w1,w85,w2,w3,w6],[w86,w0,w1,w2,w3,w6],[w0,w1,w2,w26,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 6) (nx := s16_x_4) (decHints s16_P 36 [1153220576685409040,684565495924392310,4113]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 13 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 13) (nx := s16_x_5) (decHints s16_P 39 [3582932943464685584,16146213973419492019,2861671656486740913,35]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 18428682400490837248
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,11,15),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[8,10,12,15,16,18,20,23,25,30],[0,7,9,11,13,22])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [256,1024,4096,32768,65536,262144,1048576,8388608,33554432,1073741824]
def s17_QM : List Nat := [1,128,512,2048,8192,4194304]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_5 : List (List Nat) := [[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [736]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 5854768852264571200
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[6,8,12],[0,2,4,7,10,13])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [64,256,4096]
def s18_QM : List Nat := [1,4,16,128,1024,8192]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 63 3 6 64 4161 262143 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 6271068968527024128
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (18446462603027742720,4,[3,1,0,2],true) := mkSlice (w := 16) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(4919131752989213764,3,[2,3,4],false),(18446462603027742720,4,[3,1,0,2],true)]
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
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[12,14,16,17,18,24,25,26,28],[0,4,6,8,9,10,13,15,19,20,27,29])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4096,16384,65536,131072,262144,16777216,33554432,67108864,268435456]
def s19_QM : List Nat := [1,16,64,256,512,1024,8192,32768,524288,1048576,134217728,536870912]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 5 5 4095 9 12 4096 (ofL [281543712968705,68736258049]) (ofL [1152921504606846975,281474976710655]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[5,0,1,2,3,4,6]]
def s19_d_3 : List (List Nat) := [[w86,w0,w1,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w0,w1,w33,w2,w6],[w86,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 1) (nx := s19_x_3) (decHints s19_P 2 [0]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 2 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 2) (nx := s19_x_4) (decHints s19_P 12 [111257387680545]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 18090907274398650448
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,7,15),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (9838263505978427528,3,[2,3,4],false) := mkSlice (w := 3) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (3472328296227680304,3,[3,4,0],true) := mkSlice (w := 4) s20_B s1_B s1_L (by decide +kernel)
def s20_Z : List SliceD := [(9838263505978427528,3,[2,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(3472328296227680304,3,[3,4,0],true)]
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
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,6,12,14,15,16,17,18,19,24,27,28,29,30,31],[0,1,3,5,7,8,9,10,11,13,20,21,22,26])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,64,4096,16384,32768,65536,131072,262144,524288,16777216,134217728,268435456,536870912,1073741824,2147483648]
def s20_QM : List Nat := [1,2,8,32,128,256,512,1024,2048,8192,1048576,2097152,4194304,67108864]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 3 3 16383 15 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,65540]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[2,0,1,5,3,24,39,46,4,20,22,26,28,31,33,34],[38,57,59,69,6,7,8,9,10,12,13,14,15,16,17,21],[23,29,30,32,36,45,47,54,63,70,116,172,191,11,18,19],[25,27,35,40,41,42,48,49,51,52,53,55,56,58,60,61],[62,64,65,67,68,155,157,37,43,44,50,66,71,72,77,78],[79,80,86,89,90,91,94,99,100,111,112,117,118,119,124,125],[126,127,131,132,137,138,139,140,143,149,159,173,175,184,186,73],[74,75,76,81,82,83,84,85,87,88,92,93,95,96,97,98],[101,102,103,104,105,106,107,108,109,110,113,114,115,120,121,122],[123,128,129,130,133,134,135,136,141,142,144,145,146,147,148,150],[151,152,153,154,156,158,160,161,162,163,164,165,166,167,168,169],[170,171,174,176,177,178,179,180,181,182,183,185,187,188,189,190],[192,193]]
def s20_d_3 : List (List Nat) := [[w98,w2,w102,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := rfl
def s20_d_4_0 : List (List Nat) := [[w103,w0,w2,w3,w6],[w0,w104,w2,w3,w6],[w98,w1,w2,w3,w6],[w0,w1,w2,w105,w6],[w1,w2,w106,w3,w6],[w1,w2,w107,w3,w6],[w108,w2,w3,w6,w109],[w110,w108,w2,w3,w6],[w111,w0,w2,w3,w6],[w25,w0,w2,w5,w6],[w1,w2,w5,w6,w109],[w110,w1,w2,w5,w6],[w112,w0,w2,w5,w6],[w113,w0,w2,w3,w6],[w0,w114,w2,w3,w6],[w0,w115,w2,w3,w6],[w116,w0,w1,w3,w6],[w110,w117,w2,w3,w6],[w0,w118,w2,w3,w6],[w0,w119,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_0 : LevelN true s20_T 4 s20_d_4_0 := levelStep_fast (nl := 1) (nx := s20_x_3) (decHints s20_P 0 []) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_1 : List (List Nat) := [[w117,w2,w3,w6,w109],[w120,w1,w2,w3,w6],[w0,w121,w2,w3,w6],[w0,w122,w2,w3,w6],[w123,w0,w2,w3,w6],[w0,w80,w2,w124,w6],[w0,w125,w2,w3,w6],[w0,w126,w2,w124,w6],[w0,w80,w2,w127,w6],[w0,w1,w2,w128,w6],[w129,w78,w2,w3,w6],[w0,w2,w130,w3,w6],[w131,w1,w2,w3,w6],[w79,w0,w2,w44,w6],[w132,w1,w2,w3,w6],[w0,w80,w133,w2,w6],[w0,w80,w2,w44,w6],[w129,w80,w2,w3,w6],[w134,w80,w2,w3,w6],[w0,w80,w2,w26,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_1 : LevelN true s20_T 4 s20_d_4_1 := levelStep_fast (nl := 1) (nx := s20_x_3) (decHints s20_P 0 []) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_2 : List (List Nat) := [[w135,w80,w2,w3,w6],[w132,w80,w2,w3,w6],[w62,w0,w80,w2,w26],[w0,w80,w136,w2,w6],[w137,w0,w80,w2,w6],[w80,w2,w97,w3,w6],[w98,w80,w2,w3,w6],[w0,w2,w138,w3,w6],[w0,w80,w2,w71,w6],[w139,w0,w80,w2,w6],[w0,w2,w140,w3,w6],[w98,w25,w2,w3,w6],[w0,w141,w2,w3,w6],[w25,w142,w2,w3,w6],[w25,w0,w2,w45,w6],[w143,w0,w2,w3,w6],[w0,w82,w2,w44,w6],[w83,w129,w2,w3,w6],[w144,w1,w2,w3,w6],[w145,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_2 : LevelN true s20_T 4 s20_d_4_2 := levelStep_fast (nl := 1) (nx := s20_x_3) (decHints s20_P 2 [17]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_3 : List (List Nat) := [[w67,w2,w97,w3,w6],[w98,w2,w66,w3,w6],[w98,w67,w2,w3,w6],[w0,w85,w2,w102,w6],[w0,w2,w102,w3,w6],[w0,w2,w102,w6],[w0,w2,w146,w3,w6],[w147,w0,w1,w3,w6],[w148,w0,w2,w3,w6],[w149,w0,w2,w45,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_3 : LevelN true s20_T 4 s20_d_4_3 := levelStep_fast (nl := 1) (nx := s20_x_3) (decHints s20_P 3 [1044]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4 : List (List Nat) := ((s20_d_4_0 ++ s20_d_4_1) ++ (s20_d_4_2 ++ s20_d_4_3))
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := (LevelN_append (LevelN_append s20_l_4_0 s20_l_4_1) (LevelN_append s20_l_4_2 s20_l_4_3))
def s20_x_4 := toC16 s20_d_4
set_option maxHeartbeats 0 in
theorem s20_n_4 : 70 = s20_d_4.length := by decide +kernel
def s20_d_5_0 : List (List Nat) := [[w110,w150,w1,w2,w3,w6],[w0,w78,w151,w2,w3,w6],[w0,w80,w151,w2,w3,w6],[w83,w0,w151,w2,w3,w6],[w0,w1,w152,w2,w3,w6],[w0,w1,w153,w2,w3,w6],[w0,w1,w154,w2,w3,w6],[w155,w0,w1,w2,w3,w6],[w0,w1,w156,w2,w3,w6],[w0,w1,w157,w2,w3,w6],[w0,w1,w2,w3,w6,w158],[w0,w1,w159,w2,w3,w6],[w79,w160,w0,w2,w3,w6],[w160,w0,w80,w2,w3,w6],[w160,w0,w82,w2,w3,w6],[w0,w161,w1,w2,w3,w6],[w0,w1,w2,w3,w6,w162],[w0,w163,w1,w2,w3,w6],[w110,w164,w1,w2,w3,w6],[w165,w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_0 : LevelN true s20_T 5 s20_d_5_0 := levelStep_fast (nl := 70) (nx := s20_x_4) (decHints s20_P 16 [72765753095432257]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_1 : List (List Nat) := [[w166,w0,w1,w2,w3,w6],[w90,w0,w1,w2,w3,w6],[w0,w1,w2,w3,w6,w167],[w168,w0,w1,w2,w3,w6],[w95,w0,w1,w2,w3,w6],[w99,w36,w1,w2,w3,w6],[w43,w99,w1,w2,w3,w6],[w99,w91,w1,w2,w3,w6],[w101,w99,w1,w2,w3,w6],[w99,w0,w80,w2,w3,w6],[w25,w99,w0,w2,w3,w6],[w110,w1,w2,w18,w3,w6],[w0,w1,w2,w20,w3,w6],[w0,w1,w2,w169,w3,w6],[w170,w0,w1,w2,w3,w6],[w99,w0,w1,w2,w3,w6],[w0,w171,w2,w3,w6],[w0,w108,w2,w3,w6],[w0,w1,w2,w5,w3,w6],[w0,w1,w2,w5,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_1 : LevelN true s20_T 5 s20_d_5_1 := levelStep_fast (nl := 70) (nx := s20_x_4) (decHints s20_P 35 [13522902454740451347,202903648157565200,492636959992577]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_2 : List (List Nat) := [[w0,w1,w2,w3,w6,w172],[w0,w1,w2,w173,w3,w6],[w29,w1,w2,w3,w6,w109],[w110,w29,w1,w2,w3,w6],[w29,w25,w0,w2,w3,w6],[w0,w174,w2,w3,w6],[w175,w0,w2,w3,w6],[w0,w176,w1,w2,w3,w6],[w0,w1,w2,w3,w6,w177],[w0,w178,w1,w2,w3,w6],[w100,w36,w1,w2,w3,w6],[w100,w91,w1,w2,w3,w6],[w100,w0,w80,w2,w3,w6],[w179,w0,w1,w2,w3,w6],[w180,w0,w1,w2,w3,w6],[w0,w1,w2,w3,w6,w181],[w182,w0,w1,w2,w3,w6],[w183,w0,w1,w2,w3,w6],[w36,w1,w2,w3,w6,w109],[w110,w36,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_2 : LevelN true s20_T 5 s20_d_5_2 := levelStep_fast (nl := 70) (nx := s20_x_4) (decHints s20_P 36 [2390299637949906099,15040616484361212139,153704049651286275]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_3 : List (List Nat) := [[w36,w0,w1,w2,w26,w6],[w96,w0,w1,w2,w3,w6],[w0,w1,w2,w3,w6,w184],[w0,w185,w1,w2,w3,w6],[w110,w43,w1,w2,w3,w6],[w43,w0,w1,w33,w2,w6],[w110,w91,w1,w2,w3,w6],[w110,w0,w1,w2,w3,w6],[w91,w0,w186,w2,w3,w6],[w0,w186,w2,w3,w6],[w117,w91,w0,w2,w3,w6],[w117,w0,w2,w3,w6],[w187,w0,w1,w2,w3,w6],[w188,w0,w1,w2,w3,w6],[w91,w1,w2,w3,w6,w109],[w91,w0,w80,w2,w3,w6],[w25,w91,w0,w2,w3,w6],[w0,w80,w2,w3,w6,w109],[w0,w189,w2,w3,w6],[w190,w0,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_3 : LevelN true s20_T 5 s20_d_5_3 := levelStep_fast (nl := 70) (nx := s20_x_4) (decHints s20_P 34 [723128233437954337,75160232712508864,7429773466477]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_4 : List (List Nat) := [[w0,w1,w191,w2,w3,w6],[w0,w1,w2,w124,w3,w6],[w0,w1,w2,w124,w6],[w91,w0,w1,w2,w3,w6],[w0,w1,w192,w2,w3,w6],[w0,w1,w2,w127,w3,w6],[w110,w101,w1,w2,w3,w6],[w110,w0,w80,w2,w3,w6],[w110,w25,w0,w2,w3,w6],[w193,w0,w1,w2,w3,w6],[w194,w0,w1,w2,w3,w6],[w101,w0,w80,w2,w3,w6],[w195,w0,w1,w2,w3,w6],[w196,w0,w1,w2,w3,w6],[w0,w1,w2,w3,w6,w197],[w198,w0,w1,w2,w3,w6],[w25,w0,w78,w2,w3,w6],[w56,w0,w78,w2,w3,w6],[w199,w1,w2,w3,w6],[w200,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_4 : LevelN true s20_T 5 s20_d_5_4 := levelStep_fast (nl := 70) (nx := s20_x_4) (decHints s20_P 32 [3098810870261723393,338810711350192933,17948689]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_5 : List (List Nat) := [[w0,w1,w2,w201,w3,w6],[w0,w1,w2,w201,w6],[w0,w1,w2,w202,w3,w6],[w203,w0,w1,w2,w3,w6],[w204,w0,w1,w2,w3,w6],[w0,w1,w2,w205,w3,w6],[w0,w1,w2,w3,w6,w58],[w0,w1,w2,w59,w3,w6],[w79,w25,w0,w2,w3,w6],[w79,w0,w2,w3,w6,w57],[w206,w0,w1,w2,w3,w6],[w0,w1,w2,w3,w6,w61],[w62,w0,w1,w2,w3,w6],[w25,w0,w80,w2,w6],[w0,w80,w2,w3,w6,w57],[w56,w0,w80,w2,w3,w6],[w0,w80,w1,w2,w26,w6],[w0,w80,w207,w2,w3,w6],[w206,w0,w80,w2,w3,w6],[w0,w80,w2,w3,w6,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_5 : LevelN true s20_T 5 s20_d_5_5 := levelStep_fast (nl := 70) (nx := s20_x_4) (decHints s20_P 43 [15060617769080914178,2504266452473498375,77015898201460738,9901]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_6 : List (List Nat) := [[w62,w0,w80,w2,w3,w6],[w0,w80,w33,w2,w6],[w0,w80,w85,w2,w3,w6],[w41,w0,w80,w2,w3,w6],[w0,w80,w2,w26,w6],[w0,w208,w1,w2,w3,w6],[w0,w1,w2,w3,w6,w209],[w0,w1,w133,w2,w3,w6],[w25,w0,w82,w2,w3,w6],[w83,w25,w0,w2,w3,w6],[w25,w0,w2,w210,w3,w6],[w25,w0,w208,w2,w3,w6],[w25,w0,w2,w3,w6,w209],[w25,w0,w133,w2,w3,w6],[w25,w0,w85,w2,w3,w6],[w25,w0,w2,w3,w6,w40],[w41,w25,w0,w2,w3,w6],[w86,w25,w0,w2,w3,w6],[w211,w0,w1,w2,w3,w6],[w212,w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_6 : LevelN true s20_T 5 s20_d_5_6 := levelStep_fast (nl := 70) (nx := s20_x_4) (decHints s20_P 46 [8224101424462626063,7913430440886517180,6566813555695995601,1220492115190994352,140977]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_7 : List (List Nat) := [[w0,w82,w2,w3,w6,w57],[w0,w1,w213,w2,w3,w6],[w0,w1,w2,w44,w3,w6],[w0,w1,w2,w44,w6],[w214,w0,w1,w2,w3,w6],[w0,w1,w2,w215,w3,w6],[w83,w56,w0,w2,w3,w6],[w129,w1,w2,w3,w6],[w134,w1,w2,w3,w6],[w0,w216,w1,w2,w3,w6],[w0,w217,w1,w2,w3,w6],[w218,w0,w1,w2,w3,w6],[w0,w1,w136,w2,w3,w6],[w0,w1,w2,w3,w6,w219],[w220,w0,w1,w2,w3,w6],[w137,w0,w1,w2,w3,w6],[w0,w1,w33,w2,w26,w6],[w221,w0,w1,w2,w3,w6],[w0,w1,w2,w3,w6,w12],[w0,w1,w2,w8,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_7 : LevelN true s20_T 5 s20_d_5_7 := levelStep_fast (nl := 70) (nx := s20_x_4) (decHints s20_P 46 [12783962191025385999,1418936313296461847,1153222881708020109,5832455911958909967,1]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_8 : List (List Nat) := [[w1,w85,w2,w97,w3,w6],[w1,w2,w97,w3,w6],[w98,w0,w1,w2,w3,w6],[w98,w1,w85,w2,w3,w6],[w98,w1,w2,w3,w6],[w0,w85,w2,w66,w3,w6],[w0,w2,w66,w3,w6],[w67,w0,w85,w2,w3,w6],[w67,w0,w2,w3,w6],[w41,w0,w1,w85,w3,w6],[w41,w0,w1,w2,w3,w6],[w69,w0,w1,w2,w3,w6],[w0,w1,w85,w3,w6,w40],[w142,w0,w1,w2,w3,w6],[w142,w1,w2,w3,w6],[w222,w1,w2,w3,w6],[w0,w70,w2,w3,w6],[w13,w0,w2,w3,w6],[w0,w1,w2,w45,w3,w6],[w0,w1,w2,w45,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_8 : LevelN true s20_T 5 s20_d_5_8 := levelStep_fast (nl := 70) (nx := s20_x_4) (decHints s20_P 42 [14803602519749377473,1117157698218029516,13907831461720625433,72076418896432910,2224235]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_9 : List (List Nat) := [[w223,w0,w1,w2,w3,w6],[w0,w1,w85,w2,w3,w6],[w0,w1,w2,w71,w3,w6],[w41,w86,w0,w1,w3,w6],[w224,w0,w1,w2,w3,w6],[w0,w1,w225,w2,w3,w6],[w226,w0,w1,w2,w3,w6],[w139,w0,w1,w2,w3,w6],[w88,w0,w1,w2,w26,w6],[w94,w0,w1,w2,w3,w6],[w0,w1,w227,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_9 : LevelN true s20_T 5 s20_d_5_9 := levelStep_fast (nl := 70) (nx := s20_x_4) (decHints s20_P 15 [85235158705320193,1]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5 : List (List Nat) := (((s20_d_5_0 ++ s20_d_5_1) ++ (s20_d_5_2 ++ (s20_d_5_3 ++ s20_d_5_4))) ++ ((s20_d_5_5 ++ s20_d_5_6) ++ (s20_d_5_7 ++ (s20_d_5_8 ++ s20_d_5_9))))
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := (LevelN_append (LevelN_append (LevelN_append s20_l_5_0 s20_l_5_1) (LevelN_append s20_l_5_2 (LevelN_append s20_l_5_3 s20_l_5_4))) (LevelN_append (LevelN_append s20_l_5_5 s20_l_5_6) (LevelN_append s20_l_5_7 (LevelN_append s20_l_5_8 s20_l_5_9))))
def s20_x_5 := toC16 s20_d_5
set_option maxHeartbeats 0 in
theorem s20_n_5 : 191 = s20_d_5.length := by decide +kernel
def s20_d_6_0 : List (List Nat) := [[w150,w0,w1,w2,w3,w6],[w0,w1,w151,w2,w3,w6],[w160,w0,w1,w2,w3,w6],[w164,w0,w1,w2,w3,w6],[w99,w0,w1,w2,w3,w6],[w0,w1,w2,w18,w3,w6],[w29,w0,w1,w2,w3,w6],[w100,w0,w1,w2,w3,w6],[w36,w0,w1,w2,w3,w6],[w43,w0,w1,w2,w3,w6],[w91,w0,w1,w2,w3,w6],[w0,w1,w2,w3,w6,w109],[w110,w0,w1,w2,w3,w6],[w101,w0,w1,w2,w3,w6],[w0,w78,w1,w2,w3,w6],[w0,w1,w2,w38,w3,w6],[w79,w0,w1,w2,w3,w6],[w39,w0,w1,w2,w3,w6],[w0,w80,w1,w2,w3,w6],[w0,w80,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_0 : LevelN true s20_T 6 s20_d_6_0 := levelStep_fast (nl := 191) (nx := s20_x_5) (decHints s20_P 529 [3314948461931323408,1224980202720854081,2502611656185549592,3242610492155042993,1157707412352709153,15142474206781975580,342555050961292547,13991013888672403712,1950059739992513877,72058949304286316,11241591394196653233,14988085114532053232,15055724444156829192,52925730954207472,2456064665845485840,14992500815352897295,11534002461445573663,1115521576625835776,2670424508458848691,6985084126128909762,2454862027495108897,1065297647480868626,6142633085690122527,8940054219175902976,1522007704752746956,17429266944393980945,17960092537183076705,1302318685136883875,49558318192729794,5494706276879029232,9363292279089985355,17294105212606347551,16225187362516378099,576829157873254897,310470537187893822,6120410641649639214,17428949584734781696,5695170074334744436,14191443724301504522,2246735192090793200,1162512407366529534,1103118094968033296,26742519414926384,3391142358851387743,17464680229078380288,4751827575507566645,3441346098387613215,17429549524282525168,8486233148944450]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_1 : List (List Nat) := [[w25,w0,w1,w2,w3,w6],[w25,w0,w2,w3,w6],[w0,w82,w1,w2,w3,w6],[w0,w1,w2,w3,w6,w57],[w83,w0,w1,w2,w3,w6],[w56,w0,w1,w2,w3,w6],[w0,w1,w33,w2,w3,w6],[w22,w0,w1,w2,w3,w6],[w0,w1,w85,w2,w3,w6],[w0,w1,w2,w3,w6,w40],[w41,w0,w1,w2,w3,w6],[w86,w0,w1,w2,w3,w6],[w0,w1,w2,w26,w3,w6],[w88,w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_1 : LevelN true s20_T 6 s20_d_6_1 := levelStep_fast (nl := 191) (nx := s20_x_5) (decHints s20_P 345 [6850544988276793825,2170484465390346007,16249815881497115680,13110312503306458611,5904749195293345265,3432579846774039025,4323690873371149051,8282119787311670496,1166416862561489648,7998691314169336560,17298326311019835152,16184547514062790694,5111886718429070065,2406874938252652817,1238240441816610546,10444437351297118224,1089904246286979088,3387307970308052730,144715387054854191,17388998503978437743,83300646026964966,17395142011626928113,17449776215800491842,17332085629918380151,17296689040996761751,17428952482791415991,12683247066058059991,17455684978942144784,15793933608966628016,2657151199491649536,17294036905753585906,1157475412141501235,5255877727024521775,1707459292700013296,7561555933425326321,146596356637]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6 : List (List Nat) := (s20_d_6_0 ++ s20_d_6_1)
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := (LevelN_append s20_l_6_0 s20_l_6_1)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 34 = s20_d_6.length := rfl
def s20_d_7 : List (List Nat) := [[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 34) (nx := s20_x_6) (decHints s20_P 42 [2512371681620243332,15263757699508059826,7857476597789117588,5421080694864636955,2736765]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 6293501204762132992
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,9,13),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,4,[2,0,3,4],false) := mkSlice (w := 0) s21_B s7_B s7_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,4,[2,0,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[9,16,17,18],[1,8,11,13,19,21])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [512,65536,131072,262144]
def s21_QM : List Nat := [2,256,2048,8192,524288,2097152]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 63 4 6 64 266305 16777215 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 16073592333640195856
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[4,8,9,12,14],[0,5,6,13])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,256,512,4096,16384]
def s22_QM : List Nat := [1,32,64,8192]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 15 5 4 16 69905 1048575 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 17725909752224879872
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s23_B s7_B s7_L (by decide +kernel)
def s23_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(18374966859414961920,4,[4,2,1,0],true)]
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
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[8,10,12,16,17,24,29,30],[0,2,4,9,11,13,14,25])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [256,1024,4096,65536,131072,16777216,536870912,1073741824]
def s23_QM : List Nat := [1,4,16,512,2048,8192,16384,33554432]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2]]
def s23_d_5 : List (List Nat) := [[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 12 [37452131672592]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 15060266955363635456
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,10,14),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[8,12,14,15],[0,6,9,10,13])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [256,4096,16384,32768]
def s24_QM : List Nat := [1,64,512,1024,8192]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 31 4 5 32 33825 1048575 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 18398822963208372224
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s25_B s5_B s5_L (by decide +kernel)
def s25_Z : List SliceD := [(17361641481138401520,4,[0,1,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[14,15,22,27,29,30],[6,10,12,23])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [16384,32768,4194304,134217728,536870912,1073741824]
def s25_QM : List Nat := [64,1024,4096,8388608]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 15 6 4 16 1118481 16777215 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 17723299511619931904
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (9838263505978427528,3,[4,2,3],false) := mkSlice (w := 3) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
def s26_Z : List SliceD := [(9838263505978427528,3,[4,2,3],false),(217020518514230019,3,[0,4,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[8,11,14,15,16,18,20,21,23,24,28],[0,6,7,12,13,17,19,25])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [256,2048,16384,32768,65536,262144,1048576,2097152,8388608,16777216,268435456]
def s26_QM : List Nat := [1,64,128,4096,8192,131072,524288,33554432]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 2 2 255 11 8 256 (ofL [72340172838076673,1052688]) (ofL [1152921504606846975,268435455]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2,3,4]]
def s26_d_4 : List (List Nat) := [[w91,w1,w2,w3,w6],[w0,w1,w2,w6,w87],[w88,w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 3 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 3) (nx := s26_x_4) (decHints s26_P 12 [73736015381008]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def stop_T : Nat := 13524783573654245120
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,22,23),(1,16,18),(2,8,12),(3,0,8),(4,0,16),(5,13,45)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (2459565876494606882,5,[2,5,3,4],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446744069414584320,8,[1,2,0,4,3],false) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085086035472220160,4,[3,0,5,1],true) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4294967295,7,[1,2,0,3,4],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6124988953138320640,3,[4,1,2],true) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446462598732840960,4,[2,3,0,1],true) := mkSlice (w := 48) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14757395258967641292,7,[2,5,4,0,3],false) := mkSlice (w := 2) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3689348814741910323,6,[2,0,5,3,4],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (9838263505978427528,4,[5,2,4,3],false) := mkSlice (w := 3) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (18374966859414961920,6,[0,5,4,1,2],true) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (71776119077928960,4,[2,0,5,1],true) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14714328930390887475,8,[2,5,1,0,4],false) := mkEqSlice (src := 1) (dst := 3) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (18446462603027742720,5,[0,2,3,5,1],true) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1431655765,4,[1,2,3,4],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1085102592571150095,6,[1,5,0,4,3],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3689348813882916864,5,[0,2,4,3],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (17294086455919964160,4,[1,5,0,4],false) := mkSlice (w := 12) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (17361641477096079360,4,[1,3,0,4],false) := mkSlice (w := 36) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (2863311530,4,[1,2,3,4],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (18374966855136706560,4,[0,4,1,2],true) := mkSlice (w := 40) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (4278255360,4,[0,4,1,2],true) := mkSlice (w := 8) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (71777214277877760,4,[1,0,2,4],false) := mkSlice (w := 32) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (17361641481138401520,5,[1,3,5,0,4],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1085102592318504960,4,[1,0,4,3],false) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (252645135,4,[1,0,4,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (6148914689804861440,4,[1,2,3,4],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (11936128518282651045,6,[1,5,0,3,4],false) := mkEqSlice (src := 0) (dst := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (3435973836,5,[2,4,0,3],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (14699973487531969536,4,[0,5,4,2],true) := mkSlice (w := 10) stop_B s14_B s14_L (by decide +kernel)
def stop_Z : List SliceD := [(2459565876494606882,5,[2,5,3,4],false),(18446744069414584320,8,[1,2,0,4,3],false),(1085086035472220160,4,[3,0,5,1],true),(361700864190383365,3,[1,4,3],false),(4294967295,7,[1,2,0,3,4],false),(6124988953138320640,3,[4,1,2],true),(18446462598732840960,4,[2,3,0,1],true),(14757395258967641292,7,[2,5,4,0,3],false),(3689348814741910323,6,[2,0,5,3,4],false),(9838263505978427528,4,[5,2,4,3],false),(18374966859414961920,6,[0,5,4,1,2],true),(71776119077928960,4,[2,0,5,1],true),(14714328930390887475,8,[2,5,1,0,4],false),(18446462603027742720,5,[0,2,3,5,1],true),(1431655765,4,[1,2,3,4],false),(1085102592571150095,6,[1,5,0,4,3],false),(3689348813882916864,5,[0,2,4,3],false),(17294086455919964160,4,[1,5,0,4],false),(17361641477096079360,4,[1,3,0,4],false),(2863311530,4,[1,2,3,4],false),(18374966855136706560,4,[0,4,1,2],true),(4278255360,4,[0,4,1,2],true),(71777214277877760,4,[1,0,2,4],false),(17361641481138401520,5,[1,3,5,0,4],false),(1085102592318504960,4,[1,0,4,3],false),(252645135,4,[1,0,4,3],false),(6148914689804861440,4,[1,2,3,4],false),(11936128518282651045,6,[1,5,0,3,4],false),(3435973836,5,[2,4,0,3],false),(14699973487531969536,4,[0,5,4,2],true)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2),(3,5,3)]),(2,[]),(3,[]),(1,[(0,0,3),(1,5,2)]),(4,[(0,0,4)]),(1,[]),(5,[]),(6,[]),(1,[(3,2,3)]),(7,[(0,1,3),(2,2,3)]),(8,[]),(4,[(0,0,2)]),(9,[]),(7,[(0,1,3),(1,5,2)]),(7,[(3,0,3),(3,5,2)]),(10,[(0,2,3)]),(11,[]),(1,[(3,0,3),(1,5,2)]),(7,[(0,2,3),(0,1,3)]),(4,[(2,0,2),(3,5,4)]),(12,[]),(4,[(2,0,2)]),(1,[(0,1,3),(1,5,4)]),(4,[(0,1,4),(1,5,3)]),(1,[(0,1,3),(3,5,4)]),(4,[(0,1,4),(3,5,3)]),(13,[]),(7,[]),(14,[]),(1,[(0,3,4),(1,5,1)]),(4,[(0,3,4),(1,5,1)]),(1,[(0,3,4),(3,5,1)]),(4,[(0,3,4),(3,5,1)]),(4,[(1,3,4),(0,5,1)]),(4,[(1,3,4),(2,5,1)]),(15,[(0,0,3)]),(16,[]),(17,[]),(7,[(0,2,4),(1,5,0)]),(7,[(3,0,3),(1,5,2)]),(1,[(0,0,3)]),(10,[(2,2,3)]),(1,[(3,0,3)]),(4,[(0,2,4),(3,0,4)]),(18,[]),(19,[]),(10,[(3,2,4)]),(20,[]),(21,[]),(22,[]),(10,[(3,0,3)]),(1,[(0,2,4),(3,5,3)]),(23,[]),(24,[]),(25,[]),(26,[(3,1,2)]),(4,[(0,2,4),(0,0,4)]),(1,[(0,2,3),(3,0,3)]),(1,[(3,2,3),(3,5,1)]),(1,[(3,2,3),(1,5,4)]),(1,[(3,2,3),(3,5,4)]),(4,[(3,2,4),(3,0,4)]),(4,[(3,2,4)]),(27,[]),(12,[(0,1,3)]),(4,[(3,1,3)]),(1,[(1,1,3),(2,5,2)]),(4,[(1,1,4),(2,5,2)]),(4,[(1,1,4),(0,5,0)]),(4,[(1,1,4),(2,5,0)]),(7,[(1,0,4),(0,5,2)]),(7,[(1,0,4),(2,5,2)]),(7,[(0,0,2),(1,5,4)]),(7,[(0,0,2),(3,5,4)]),(7,[(1,0,2),(0,5,3)]),(7,[(0,2,4),(3,5,0)]),(7,[(1,2,4),(0,5,3)]),(7,[(1,2,4),(0,5,0)]),(7,[(1,2,4),(2,5,0)]),(7,[(0,0,2)]),(12,[(0,2,4),(3,5,1)]),(15,[]),(6,[(1,0,1)]),(7,[(0,1,3)]),(7,[(3,0,3)]),(7,[(0,2,3)]),(1,[(1,0,2)]),(1,[(0,0,3),(0,1,4)]),(4,[(0,1,3)]),(1,[(0,0,3),(1,1,4)]),(4,[(1,1,3)]),(1,[(2,1,4),(0,0,3)]),(4,[(2,1,3)]),(10,[]),(1,[(0,0,3),(3,1,4)]),(1,[(0,0,3),(0,1,3)]),(4,[(0,1,4)]),(4,[(1,1,4)]),(4,[(2,1,4)]),(1,[(3,1,3),(0,0,3)]),(4,[(3,1,4)]),(1,[(0,0,3),(0,3,4)]),(4,[(0,3,4)]),(1,[(0,0,3),(1,3,4)]),(4,[(1,3,4)]),(1,[(3,3,4),(0,0,3)]),(4,[(2,3,4)]),(1,[(2,3,4),(0,0,3)]),(4,[(3,3,4)]),(1,[(3,1,4),(3,5,2)]),(1,[(1,1,3),(0,5,2)]),(1,[(0,1,2),(3,5,3)]),(7,[(0,0,3)]),(1,[(3,1,2),(3,0,3)]),(1,[(3,0,3),(0,1,2)]),(1,[(0,1,2),(3,1,4)]),(1,[(0,1,2),(1,1,3)]),(7,[(0,2,4)]),(7,[(2,2,4)]),(4,[(3,0,4)]),(1,[(3,1,2),(3,5,3)]),(1,[(3,1,2),(3,1,4)]),(4,[(0,2,4)]),(1,[(2,1,2)]),(7,[(2,3,4)]),(1,[(3,0,3),(0,2,4)]),(7,[(0,3,4)]),(7,[(3,0,2)]),(1,[(1,2,4)]),(1,[(2,2,4),(3,5,3)]),(1,[(2,2,4),(3,0,3)]),(1,[(3,3,4),(2,2,4)]),(1,[(3,2,4)]),(7,[(1,0,4)]),(1,[(1,2,3)]),(1,[(1,1,3)]),(1,[(0,3,4)]),(28,[]),(7,[(0,0,4)]),(29,[]),(4,[(0,0,3)]),(7,[(1,0,2)]),(7,[(2,0,4)]),(7,[(3,0,4)]),(7,[(2,0,2)]),(12,[(0,2,4)]),(7,[(3,2,4)]),(7,[(1,2,4)]),(7,[(2,1,2)]),(1,[(3,0,3),(0,1,4)]),(1,[(3,0,3),(1,1,4)]),(1,[(2,1,4),(3,0,3)]),(1,[(3,1,4),(3,0,3)]),(1,[(3,0,3),(0,1,3)]),(1,[(3,1,3),(3,0,3)]),(1,[(3,0,3),(0,3,4)]),(1,[(2,3,4),(3,0,3)]),(1,[(0,1,4),(3,5,3)]),(1,[(3,1,3),(0,1,4)]),(7,[(1,0,4),(0,5,3)]),(1,[(2,1,3),(1,1,4)]),(1,[(3,3,4),(1,1,4)]),(1,[(1,1,4),(0,5,3)]),(1,[(2,1,4),(3,5,3)]),(1,[(2,1,4),(1,1,3)]),(1,[(3,1,4),(1,5,2)]),(1,[(3,1,4),(3,5,3)]),(7,[(3,0,4),(3,5,1)]),(1,[(3,1,4),(0,1,3)]),(1,[(3,1,4),(1,3,4)]),(1,[(3,3,4),(3,1,4)]),(12,[(0,0,4),(3,5,2)]),(1,[(1,1,3),(2,5,0)]),(1,[(1,1,3),(0,5,4)]),(7,[(1,0,2),(0,5,1)]),(1,[(2,1,3),(3,5,4)]),(1,[(3,1,3),(3,5,4)]),(1,[(0,3,4),(1,5,2)]),(1,[(0,3,4),(3,5,2)]),(1,[(1,3,4),(0,5,2)]),(1,[(1,3,4),(0,5,1)]),(1,[(1,3,4),(2,5,1)]),(4,[]),(1,[(3,1,2)]),(1,[(0,1,2)]),(1,[(0,2,4)]),(1,[(2,2,4)]),(1,[(2,2,3)]),(1,[(0,2,3)]),(7,[(3,2,3)]),(1,[(0,1,4)]),(1,[(3,1,4)]),(1,[(1,1,4)]),(1,[(2,1,4)]),(1,[(0,1,3)]),(12,[(0,0,4)]),(1,[(3,1,3)]),(1,[(2,1,3)]),(12,[(2,0,4)]),(1,[(3,3,4)]),(1,[(1,3,4)]),(1,[(2,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,10,11,17,20,21,23,24,27,28,29,31,40,41,42,45,47,48,52,53,55,56,57,59,60,63],[0,1,2,3,4,7,12,13,14,15,19,22,26,30,32,33,34,36,37,39,44,46,49,50,51,54,58,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,1024,2048,131072,1048576,2097152,8388608,16777216,134217728,268435456,536870912,2147483648,1099511627776,2199023255552,4398046511104,35184372088832,140737488355328,281474976710656,4503599627370496,9007199254740992,36028797018963968,72057594037927936,144115188075855872,576460752303423488,1152921504606846976,9223372036854775808]
def stop_QM : List Nat := [1,2,4,8,16,128,4096,8192,16384,32768,524288,4194304,67108864,1073741824,4294967296,8589934592,17179869184,68719476736,137438953472,549755813888,17592186044416,70368744177664,562949953421312,1125899906842624,2251799813685248,18014398509481984,288230376151711744,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 203 203 268435455 26 28 268435456 (ofL [72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,255]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,17,27,11,28,2,36,3,5,6,16,94,53,82,8,37],[29,7,38,41,43,14,46,13,21,30,42,44,95,63,45,58],[66,22,123,57,84,47,9,102,183,12,101,25,86,90,96,106],[114,120,134,19,32,85,100,107,139,39,80,88,142,108,92,103],[31,104,118,125,137,210,15,91,128,144,23,75,97,143,145,147],[211,212,226,227,228,73,74,76,98,119,136,207,208,209,229,230],[231,232,233,77,109,148,203,204,213,216,217,222,223,224,225,234],[235,236,237,241,10,50,286,290,79,111,113,126,127,131,206,214],[215,218,244,245,256,267,269,273,285,61,298,347,348,349,350,352],[354,386,67,390,393,78,99,115,146,205,219,220,221,238,239,240],[243,246,255,263,265,266,268,271,56,275,276,278,287,291,295,296],[299,306,328,337,339,340,342,344,345,362,364,365,374,375,388,389],[394,398,415,418,419,420,421,441,449,89,93,121,507,242,247,248],[249,250,251,26,34,35,254,258,261,264,274,279,280,281,288,289],[293,294,297,300,301,302,303,307,308,314,315,317,319,324,325,326],[330,333,334,335,336,338,341,346,351,358,359,361,363,367,368,376],[377,379,380,381,384,387,391,392,395,397,399]]
def stop_d_3 : List (List Nat) := [[w228,w229,w3,w31]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w230,w163,w1,w2,w3],[w228,w163,w1,w3,w31],[w231,w232,w2,w3,w6],[w56,w233,w2,w173,w3],[w234,w235,w2,w3,w6],[w236,w237,w2,w3,w6],[w238,w237,w2,w3,w6],[w56,w239,w228,w2,w3],[w56,w230,w91,w2,w3],[w56,w91,w228,w3,w31],[w240,w228,w1,w2,w6],[w0,w237,w2,w241,w3],[w0,w237,w2,w242,w6],[w0,w237,w243,w2,w6],[w0,w237,w244,w3,w6],[w245,w0,w237,w3,w6],[w246,w0,w237,w2,w3],[w0,w237,w247,w3,w6],[w248,w0,w237,w3,w6],[w249,w237,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 0 []) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w0,w237,w2,w3,w12],[w0,w237,w2,w8,w3],[w0,w237,w2,w68,w6],[w69,w0,w237,w2,w6],[w142,w237,w2,w3,w6],[w250,w0,w2,w3,w6],[w223,w237,w2,w3,w6],[w0,w237,w3,w31,w6],[w139,w0,w237,w3,w6],[w251,w237,w2,w3,w6],[w252,w0,w2,w3,w6],[w0,w237,w75,w3,w6],[w76,w0,w237,w3,w6],[w94,w237,w2,w3,w6],[w228,w253,w2,w3,w6],[w230,w249,w1,w3,w6],[w230,w0,w1,w68,w6],[w254,w228,w3,w31,w6],[w94,w255,w2,w3,w6],[w256,w82,w2,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 1 [2863]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w256,w82,w2,w68,w6],[w69,w256,w82,w2,w6],[w142,w257,w2,w3,w6],[w256,w82,w3,w31,w6],[w139,w256,w82,w3,w6],[w251,w258,w2,w3,w6],[w56,w259,w2,w3,w260],[w261,w1,w3,w262,w6],[w0,w229,w3,w31,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 1 [2863]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2))
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 49 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w150,w264,w1,w2,w3,w6],[w230,w150,w1,w2,w3,w6],[w150,w1,w2,w3,w265,w6],[w150,w228,w1,w3,w31,w6],[w228,w163,w1,w2,w3,w40],[w86,w228,w163,w1,w2,w3],[w228,w163,w1,w2,w26,w3],[w88,w228,w163,w1,w2,w3],[w0,w163,w1,w3,w31,w263],[w228,w266,w1,w2,w3,w6],[w164,w267,w1,w2,w3,w6],[w164,w264,w1,w2,w3,w6],[w164,w1,w2,w268,w3,w6],[w164,w228,w1,w2,w68,w6],[w69,w164,w228,w1,w2,w6],[w228,w269,w1,w2,w3,w6],[w164,w230,w1,w2,w3,w6],[w270,w228,w1,w2,w3,w6],[w164,w1,w2,w3,w265,w6],[w164,w228,w1,w3,w31,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 49) (nx := stop_x_4) (decHints stop_P 9 [12894020072480181039,3119]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w139,w164,w228,w1,w3,w6],[w228,w271,w1,w2,w3,w6],[w164,w272,w1,w2,w3,w6],[w164,w228,w1,w75,w3,w6],[w76,w164,w228,w1,w3,w6],[w273,w228,w1,w2,w3,w6],[w0,w274,w2,w26,w3,w263],[w275,w0,w3,w31,w6,w263],[w228,w0,w232,w2,w3,w6],[w230,w99,w0,w1,w3,w6],[w276,w0,w232,w2,w3,w6],[w0,w277,w232,w2,w3,w6],[w278,w0,w232,w2,w3,w6],[w0,w279,w1,w3,w6,w280],[w281,w0,w1,w3,w6,w263],[w56,w228,w0,w2,w3,w172],[w56,w228,w0,w2,w173,w3],[w282,w228,w0,w1,w2,w6],[w41,w56,w0,w173,w3,w263],[w276,w56,w0,w2,w173,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 49) (nx := stop_x_4) (decHints stop_P 2 [3857776863]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w56,w0,w173,w283,w3,w263],[w56,w0,w33,w173,w3,w263],[w22,w56,w0,w173,w3,w263],[w56,w0,w2,w173,w284,w263],[w282,w56,w0,w2,w173,w263],[w56,w0,w2,w173,w3,w285],[w286,w56,w0,w2,w173,w3],[w282,w0,w1,w283,w6,w263],[w0,w1,w173,w3,w12,w263],[w282,w286,w0,w1,w2,w6],[w29,w230,w0,w1,w3,w6],[w29,w0,w82,w3,w12,w263],[w29,w287,w0,w3,w6,w263],[w29,w0,w288,w3,w6,w263],[w228,w0,w235,w2,w3,w6],[w0,w289,w2,w21,w6,w263],[w276,w0,w235,w2,w3,w6],[w0,w290,w235,w2,w3,w6],[w291,w0,w235,w2,w3,w6],[w0,w235,w2,w21,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 49) (nx := stop_x_4) (decHints stop_P 3 [202132812623]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w69,w292,w0,w1,w6,w263],[w228,w0,w1,w3,w293,w6],[w0,w82,w3,w293,w6,w263],[w56,w0,w3,w293,w6,w263],[w88,w0,w1,w293,w6,w263],[w294,w0,w1,w3,w293,w6],[w295,w0,w82,w2,w12,w263],[w88,w296,w0,w1,w6,w263],[w56,w0,w2,w297,w3,w263],[w91,w237,w2,w3,w6],[w56,w91,w228,w2,w3,w40],[w86,w56,w91,w228,w2,w3],[w56,w91,w228,w2,w26,w3],[w88,w56,w91,w228,w2,w3],[w91,w264,w1,w2,w3,w6],[w239,w228,w1,w2,w3,w6],[w230,w91,w1,w2,w3,w6],[w91,w1,w2,w3,w265,w6],[w91,w228,w1,w3,w31,w6],[w228,w298,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 49) (nx := stop_x_4) (decHints stop_P 10 [2256859830623072559,420724318454]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w56,w239,w0,w2,w3,w263],[w56,w91,w0,w3,w31,w263],[w56,w0,w85,w283,w3,w263],[w41,w56,w0,w283,w3,w263],[w69,w0,w1,w283,w6,w263],[w299,w0,w1,w2,w6,w263],[w56,w194,w0,w85,w2,w263],[w56,w101,w228,w85,w2,w3],[w41,w56,w101,w228,w2,w3],[w300,w228,w1,w2,w3,w6],[w101,w267,w1,w2,w3,w6],[w101,w264,w1,w2,w3,w6],[w101,w228,w1,w2,w3,w12],[w101,w228,w1,w2,w8,w3],[w101,w1,w2,w268,w3,w6],[w101,w228,w1,w2,w68,w6],[w69,w101,w228,w1,w2,w6],[w101,w230,w1,w2,w3,w6],[w101,w1,w2,w3,w265,w6],[w101,w228,w1,w3,w31,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 49) (nx := stop_x_4) (decHints stop_P 7 [563777477489434869]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w139,w101,w228,w1,w3,w6],[w101,w272,w1,w2,w3,w6],[w101,w228,w1,w75,w3,w6],[w76,w101,w228,w1,w3,w6],[w240,w0,w1,w2,w6,w263],[w301,w0,w1,w2,w6,w263],[w302,w0,w1,w3,w6,w263],[w0,w303,w237,w2,w3,w6],[w0,w237,w2,w304,w3,w6],[w305,w0,w237,w2,w3,w6],[w306,w0,w237,w2,w3,w6],[w0,w307,w237,w2,w3,w6],[w0,w237,w2,w3,w308,w6],[w309,w0,w237,w2,w3,w6],[w310,w0,w237,w2,w3,w6],[w0,w237,w33,w2,w3,w6],[w0,w237,w2,w3,w21,w6],[w84,w0,w237,w2,w3,w6],[w22,w0,w237,w2,w3,w6],[w0,w237,w85,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 49) (nx := stop_x_4) (decHints stop_P 25 [16070056782613839151,9678221297772196864,103308945389387615,17455692602290733279,466739]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w0,w237,w2,w3,w6,w40],[w41,w0,w237,w2,w3,w6],[w86,w0,w237,w2,w3,w6],[w0,w237,w2,w26,w3,w6],[w0,w237,w2,w3,w6,w87],[w88,w0,w237,w2,w3,w6],[w27,w0,w237,w2,w3,w6],[w249,w228,w82,w2,w3,w6],[w0,w267,w82,w2,w3,w6],[w0,w264,w82,w2,w3,w6],[w228,w0,w82,w2,w3,w12],[w228,w0,w82,w2,w8,w3],[w0,w82,w2,w268,w3,w6],[w228,w0,w82,w2,w68,w6],[w69,w228,w0,w82,w2,w6],[w230,w0,w82,w2,w3,w6],[w142,w228,w82,w2,w3,w6],[w287,w228,w0,w2,w3,w6],[w223,w228,w82,w2,w3,w6],[w228,w0,w288,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 49) (nx := stop_x_4) (decHints stop_P 26 [17595338277982308383,6049529962485395282,4549745301525652464,3673001614188179955]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w0,w82,w2,w3,w265,w6],[w228,w0,w82,w3,w31,w6],[w139,w228,w0,w82,w3,w6],[w272,w0,w82,w2,w3,w6],[w251,w228,w82,w2,w3,w6],[w311,w228,w0,w2,w3,w6],[w228,w0,w82,w75,w3,w6],[w76,w228,w0,w82,w3,w6],[w94,w228,w82,w2,w3,w6],[w56,w249,w228,w2,w3,w6],[w56,w228,w0,w2,w3,w260],[w312,w56,w228,w0,w2,w3],[w56,w0,w267,w2,w3,w6],[w56,w0,w264,w2,w3,w6],[w56,w0,w2,w268,w3,w6],[w56,w228,w0,w2,w68,w6],[w69,w56,w228,w0,w2,w6],[w56,w230,w0,w2,w3,w6],[w56,w142,w228,w2,w3,w6],[w56,w223,w228,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 49) (nx := stop_x_4) (decHints stop_P 10 [17811563865064010799,23071324745580355]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w56,w0,w2,w3,w265,w6],[w56,w228,w0,w3,w31,w6],[w139,w56,w228,w0,w3,w6],[w56,w272,w0,w2,w3,w6],[w56,w251,w228,w2,w3,w6],[w56,w228,w0,w75,w3,w6],[w76,w56,w228,w0,w3,w6],[w56,w94,w228,w2,w3,w6],[w313,w0,w1,w2,w3,w6],[w228,w0,w1,w3,w314,w6],[w315,w228,w1,w2,w3,w6],[w249,w228,w1,w3,w6,w40],[w88,w249,w228,w1,w2,w6],[w230,w0,w1,w3,w21,w6],[w228,w0,w1,w3,w262,w6],[w0,w1,w2,w3,w316,w6],[w84,w230,w0,w1,w3,w6],[w0,w264,w1,w85,w3,w6],[w86,w0,w264,w1,w3,w6],[w0,w317,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 49) (nx := stop_x_4) (decHints stop_P 6 [1892426787522079]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w0,w318,w1,w2,w3,w6],[w228,w0,w1,w68,w6,w40],[w230,w0,w1,w85,w3,w6],[w147,w228,w0,w1,w3,w6],[w230,w142,w1,w2,w3,w6],[w230,w0,w70,w2,w3,w6],[w13,w230,w0,w2,w3,w6],[w86,w230,w0,w1,w3,w6],[w319,w230,w0,w2,w3,w6],[w320,w230,w0,w2,w3,w6],[w142,w228,w70,w2,w3,w6],[w13,w142,w228,w2,w3,w6],[w0,w1,w2,w3,w321,w6],[w0,w1,w3,w265,w31,w6],[w139,w0,w1,w3,w265,w6],[w88,w228,w0,w1,w31,w6],[w322,w228,w1,w3,w31,w6],[w323,w228,w1,w3,w31,w6],[w228,w0,w1,w31,w6,w87],[w324,w228,w0,w1,w2,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 49) (nx := stop_x_4) (decHints stop_P 3 [19045741423]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w94,w228,w325,w2,w3,w6],[w94,w228,w326,w2,w3,w6],[w88,w0,w255,w2,w3,w6],[w327,w0,w1,w2,w3,w6],[w0,w82,w328,w68,w6,w263],[w0,w82,w2,w8,w329,w263],[w330,w0,w82,w2,w3,w12],[w330,w0,w82,w2,w8,w3],[w330,w0,w82,w2,w68,w6],[w69,w330,w0,w82,w2,w6],[w330,w142,w82,w2,w3,w6],[w287,w330,w0,w2,w3,w6],[w330,w0,w288,w2,w3,w6],[w330,w0,w82,w3,w31,w6],[w139,w330,w0,w82,w3,w6],[w330,w251,w82,w2,w3,w6],[w311,w330,w0,w2,w3,w6],[w330,w0,w82,w75,w3,w6],[w76,w330,w0,w82,w3,w6],[w0,w331,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 49) (nx := stop_x_4) (decHints stop_P 3 [138348607]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w332,w0,w82,w2,w3,w263],[w276,w0,w82,w2,w8,w3],[w0,w82,w2,w8,w3,w333],[w276,w0,w82,w2,w68,w6],[w0,w82,w2,w68,w6,w333],[w276,w69,w0,w82,w2,w6],[w69,w0,w82,w2,w6,w333],[w334,w142,w82,w2,w3,w6],[w335,w287,w0,w2,w3,w6],[w276,w0,w82,w3,w31,w6],[w0,w82,w329,w31,w6,w263],[w0,w82,w3,w31,w6,w333],[w276,w139,w0,w82,w3,w6],[w139,w0,w82,w3,w6,w333],[w336,w251,w82,w2,w3,w6],[w337,w311,w0,w2,w3,w6],[w0,w253,w2,w3,w6,w263],[w276,w56,w0,w2,w3,w260],[w56,w0,w3,w260,w31,w263],[w56,w0,w2,w3,w260,w338]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 49) (nx := stop_x_4) (decHints stop_P 9 [17757558053468041887,6182403350329]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w339,w56,w0,w2,w3,w260],[w276,w56,w0,w2,w68,w6],[w276,w69,w56,w0,w2,w6],[w56,w334,w142,w2,w3,w6],[w276,w56,w0,w3,w31,w6],[w276,w139,w56,w0,w3,w6],[w56,w336,w251,w2,w3,w6],[w276,w0,w1,w3,w314,w6],[w276,w0,w1,w3,w262,w6],[w0,w1,w3,w262,w6,w340],[w341,w0,w1,w3,w262,w6],[w334,w142,w70,w2,w3,w6],[w13,w334,w142,w2,w3,w6],[w342,w334,w1,w2,w3,w6],[w254,w0,w3,w31,w6,w263],[w343,w336,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 49) (nx := stop_x_4) (decHints stop_P 3 [19050133151]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5))) ++ ((stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)) ++ ((stop_d_5_9 ++ stop_d_5_10) ++ (stop_d_5_11 ++ stop_d_5_12))))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5))) (LevelN_append (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)) (LevelN_append (LevelN_append stop_l_5_9 stop_l_5_10) (LevelN_append stop_l_5_11 stop_l_5_12))))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 256 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w0,w1,w2,w344,w3,w6,w263],[w345,w228,w1,w2,w3,w6],[w345,w0,w1,w85,w2,w3,w263],[w41,w345,w0,w1,w2,w3,w263],[w22,w150,w228,w1,w2,w3,w6],[w150,w228,w1,w2,w3,w6,w40],[w86,w150,w228,w1,w2,w3,w6],[w150,w228,w1,w2,w26,w3,w6],[w88,w150,w228,w1,w2,w3,w6],[w150,w0,w1,w2,w68,w6,w263],[w69,w150,w0,w1,w2,w6,w263],[w150,w0,w1,w3,w31,w6,w263],[w139,w150,w0,w1,w3,w6,w263],[w150,w0,w1,w75,w3,w6,w263],[w76,w150,w0,w1,w3,w6,w263],[w41,w0,w1,w346,w3,w6,w263],[w0,w1,w2,w347,w3,w6,w263],[w0,w161,w1,w2,w21,w6,w263],[w228,w163,w1,w2,w3,w6],[w0,w163,w1,w2,w3,w40,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 74 [4539638590589385609,12895836769395617289,16571752130408132844,5726057205668728812,16107434383227926387,4687667275812958736,15027667569454878943,17451187903883193864,50524320]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w86,w0,w163,w1,w2,w3,w263],[w0,w163,w1,w2,w26,w3,w263],[w88,w0,w163,w1,w2,w3,w263],[w164,w228,w1,w33,w2,w3,w6],[w164,w228,w1,w2,w3,w21,w6],[w84,w164,w228,w1,w2,w3,w6],[w22,w164,w228,w1,w2,w3,w6],[w164,w228,w1,w85,w2,w3,w6],[w164,w228,w1,w2,w3,w6,w40],[w41,w164,w228,w1,w2,w3,w6],[w86,w164,w228,w1,w2,w3,w6],[w164,w228,w1,w2,w26,w3,w6],[w164,w228,w1,w2,w3,w6,w87],[w88,w164,w228,w1,w2,w3,w6],[w27,w164,w228,w1,w2,w3,w6],[w0,w266,w1,w2,w3,w6,w263],[w348,w0,w1,w2,w3,w6,w263],[w164,w349,w1,w2,w3,w6,w263],[w350,w0,w1,w2,w3,w6,w263],[w164,w221,w1,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 72 [1095817110379114291,7841594520078650042,7806128673186443435,7273316693246668971,48132700628803436,772017069212381099,234024607254048831,17341964821049319339,14453960589421752480,6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w0,w1,w2,w351,w3,w6,w263],[w98,w164,w1,w2,w3,w6,w263],[w164,w0,w1,w2,w68,w6,w263],[w69,w164,w0,w1,w2,w6,w263],[w0,w269,w1,w2,w3,w6,w263],[w164,w142,w1,w2,w3,w6,w263],[w270,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w3,w352,w6,w263],[w226,w164,w1,w2,w3,w6,w263],[w164,w0,w1,w3,w31,w6,w263],[w139,w164,w0,w1,w3,w6,w263],[w0,w271,w1,w2,w3,w6,w263],[w164,w251,w1,w2,w3,w6,w263],[w164,w0,w1,w75,w3,w6,w263],[w76,w164,w0,w1,w3,w6,w263],[w273,w0,w1,w2,w3,w6,w263],[w0,w274,w2,w3,w6,w263],[w275,w0,w2,w26,w3,w6,w263],[w27,w275,w0,w2,w3,w6,w263],[w228,w0,w1,w2,w3,w6,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 67 [16010157097439161481,4294259550605773296,5904619922242432091,17375133227864625131,13170130294682153491,2281622630578493939,5994103307089026888,557467465085547311,2736]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w95,w228,w0,w1,w2,w3,w6],[w22,w95,w0,w1,w3,w6,w263],[w22,w99,w91,w1,w3,w6,w263],[w99,w1,w283,w3,w6,w263],[w22,w101,w99,w1,w3,w6,w263],[w56,w99,w228,w0,w2,w3,w6],[w99,w228,w0,w1,w3,w6,w40],[w0,w353,w2,w3,w6,w263],[w22,w99,w0,w82,w3,w6,w263],[w0,w232,w2,w3,w6,w263],[w22,w56,w99,w0,w3,w6,w263],[w22,w0,w279,w1,w3,w6,w263],[w22,w99,w0,w1,w354,w3,w6],[w99,w0,w1,w45,w3,w6,w263],[w0,w1,w2,w3,w355,w6,w263],[w99,w0,w1,w3,w31,w6,w263],[w99,w0,w1,w77,w3,w6,w263],[w56,w0,w2,w169,w3,w6,w263],[w356,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w357,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 38 [3410665301060135680,3338363593881221813,4563259399739733295,167556068218806]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w0,w1,w2,w3,w358,w263],[w0,w1,w2,w359,w3,w263],[w92,w0,w82,w2,w3,w6,w263],[w92,w56,w0,w2,w3,w6,w263],[w41,w92,w0,w1,w3,w6,w263],[w29,w56,w0,w2,w3,w172,w263],[w228,w0,w1,w2,w3,w6,w172],[w56,w0,w2,w3,w172,w263],[w29,w56,w0,w2,w173,w3,w263],[w282,w29,w0,w1,w2,w6,w263],[w228,w0,w1,w2,w173,w3,w6],[w0,w82,w2,w173,w3,w6,w263],[w56,w0,w2,w173,w3,w6,w263],[w56,w0,w2,w173,w3,w263],[w0,w1,w173,w283,w3,w6,w263],[w41,w0,w1,w173,w3,w6,w263],[w0,w1,w33,w173,w3,w6,w263],[w22,w0,w1,w173,w3,w6,w263],[w0,w1,w173,w3,w6,w40,w263],[w0,w1,w2,w173,w284,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 81 [8357290155432879031,9371422034102352655,3960643447416366834,615614408869476016,3596985274202044479,17888111844992152915,11477972991283318644,4542922314793834229,5726884148739898056,17414429541299878824,5114888973]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w282,w0,w1,w2,w173,w6,w263],[w282,w0,w1,w2,w6,w263],[w286,w0,w1,w2,w173,w3,w6],[w29,w56,w228,w0,w2,w3,w6],[w29,w228,w0,w1,w3,w6,w40],[w29,w0,w82,w33,w3,w6,w263],[w29,w22,w0,w82,w3,w6,w263],[w29,w0,w82,w3,w6,w40,w263],[w41,w29,w0,w82,w3,w6,w263],[w29,w56,w0,w33,w3,w6,w263],[w29,w22,w56,w0,w3,w6,w263],[w29,w56,w0,w3,w6,w40,w263],[w41,w29,w56,w0,w3,w6,w263],[w29,w0,w1,w3,w6,w12,w263],[w88,w29,w22,w0,w1,w6,w263],[w29,w360,w0,w1,w3,w6,w263],[w29,w0,w1,w71,w3,w6,w263],[w0,w1,w2,w3,w361,w6,w263],[w362,w0,w1,w2,w3,w6,w263],[w56,w0,w2,w363,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 42 [2085412522782833146,13500095212180238110,3959349957494911199,5726028657648930288,17829633210526495993,684835957261180803,30]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w91,w176,w1,w2,w6,w263],[w56,w0,w176,w2,w6,w263],[w56,w0,w2,w3,w177,w263],[w56,w0,w178,w2,w3,w263],[w91,w1,w2,w107,w3,w6,w263],[w0,w1,w2,w3,w364,w6,w263],[w100,w0,w1,w3,w31,w6,w263],[w0,w365,w2,w34,w3,w6,w263],[w179,w0,w365,w2,w3,w6,w263],[w36,w0,w365,w2,w21,w6,w263],[w366,w0,w2,w34,w3,w6,w263],[w366,w179,w0,w2,w3,w6,w263],[w366,w36,w0,w2,w21,w6,w263],[w0,w367,w2,w3,w6,w263],[w366,w0,w85,w2,w3,w6,w263],[w86,w366,w0,w2,w3,w6,w263],[w0,w82,w2,w34,w3,w6,w263],[w56,w0,w2,w34,w3,w6,w263],[w0,w1,w2,w368,w3,w6,w263],[w88,w0,w1,w2,w34,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 43 [3458805058611712000,364768581953523715,16083199086370863679,151051236479792]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w0,w1,w369,w3,w6,w263],[w228,w0,w1,w2,w3,w6,w181],[w183,w228,w0,w1,w2,w3,w6],[w183,w0,w1,w85,w2,w3,w263],[w36,w91,w1,w2,w21,w6,w263],[w101,w36,w1,w2,w21,w6,w263],[w56,w36,w228,w0,w2,w3,w6],[w88,w36,w228,w0,w1,w2,w6],[w0,w289,w2,w3,w6,w263],[w36,w0,w82,w2,w21,w6,w263],[w0,w235,w2,w3,w6,w263],[w56,w36,w0,w2,w21,w6,w263],[w370,w36,w0,w1,w2,w6,w263],[w0,w1,w2,w371,w3,w6,w263],[w76,w36,w0,w1,w2,w6,w263],[w76,w36,w0,w1,w6,w263],[w36,w0,w1,w2,w372,w6,w263],[w56,w0,w373,w3,w6,w263],[w292,w56,w0,w2,w3,w6,w263],[w292,w56,w0,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 57 [12685144847716311415,12754721515977512714,2062398624725205258,16083251599425789726,134850711150785537,78450918636478742,65063726]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w56,w0,w2,w3,w374,w6,w263],[w56,w0,w2,w3,w374,w263],[w375,w56,w0,w2,w3,w263],[w0,w1,w2,w376,w3,w6,w263],[w292,w0,w1,w85,w3,w6,w263],[w41,w292,w0,w1,w3,w6,w263],[w292,w0,w1,w3,w6,w377,w263],[w292,w0,w1,w376,w3,w6,w263],[w69,w0,w1,w2,w378,w6,w263],[w379,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w3,w380,w6,w263],[w0,w82,w2,w381,w3,w6,w263],[w56,w0,w2,w381,w3,w6,w263],[w0,w1,w85,w381,w3,w6,w263],[w0,w1,w2,w382,w3,w6,w263],[w88,w0,w1,w2,w381,w6,w263],[w228,w0,w1,w2,w3,w6,w383],[w228,w0,w1,w2,w3,w384,w6],[w0,w82,w2,w3,w384,w6,w263],[w56,w0,w2,w3,w384,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 60 [8045846382060453040,14442952402128319432,10979790777759001523,12684224165080501120,474831237365662650,13859954292875]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w0,w1,w3,w384,w293,w6,w263],[w0,w1,w3,w293,w6,w263],[w385,w0,w1,w3,w384,w6,w263],[w88,w0,w1,w2,w384,w6,w263],[w294,w0,w1,w2,w3,w384,w6],[w295,w56,w228,w0,w2,w3,w6],[w88,w295,w228,w0,w1,w2,w6],[w295,w22,w0,w82,w2,w6,w263],[w88,w295,w0,w82,w2,w6,w263],[w295,w22,w56,w0,w2,w6,w263],[w88,w295,w56,w0,w2,w6,w263],[w295,w0,w1,w2,w6,w12,w263],[w295,w22,w0,w1,w85,w6,w263],[w0,w1,w2,w386,w3,w6,w263],[w295,w69,w0,w1,w2,w6,w263],[w387,w0,w1,w2,w3,w6,w263],[w295,w0,w1,w2,w71,w6,w263],[w88,w388,w0,w1,w2,w6,w263],[w88,w295,w0,w325,w2,w6,w263],[w88,w295,w0,w326,w2,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 36 [17415907320447782779,13425084971294342377,5694573989830982337,13038127024067800986,16111740558702344955,3585]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w56,w0,w2,w11,w3,w6,w263],[w0,w1,w2,w297,w3,w6,w263],[w91,w1,w2,w3,w389,w6,w263],[w0,w1,w2,w390,w3,w6,w263],[w0,w82,w2,w391,w3,w6,w263],[w56,w0,w2,w391,w3,w6,w263],[w0,w1,w85,w391,w3,w6,w263],[w91,w0,w1,w392,w3,w6,w263],[w393,w91,w0,w1,w3,w6,w263],[w188,w0,w1,w2,w21,w6,w263],[w120,w91,w1,w2,w3,w6,w263],[w120,w1,w2,w3,w6,w263],[w56,w91,w228,w0,w2,w3,w6],[w91,w228,w82,w2,w3,w6],[w56,w91,w228,w2,w3,w6],[w22,w91,w228,w1,w2,w3,w6],[w91,w228,w1,w2,w3,w6,w40],[w86,w91,w228,w1,w2,w3,w6],[w91,w228,w1,w2,w26,w3,w6],[w88,w91,w228,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 72 [2924675735814614127,8032089944250656952,631032312745821885,10181522515885560287,13889111943937577152,2161569384082949360,886939715113028689,3098036241216544653,271513028730359]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w56,w91,w0,w2,w3,w40,w263],[w86,w56,w91,w0,w2,w3,w263],[w56,w91,w0,w2,w26,w3,w263],[w88,w56,w91,w0,w2,w3,w263],[w394,w0,w1,w2,w3,w6,w263],[w0,w395,w1,w2,w3,w6,w263],[w0,w396,w1,w2,w3,w6,w263],[w91,w0,w1,w2,w68,w6,w263],[w69,w91,w0,w1,w2,w6,w263],[w239,w0,w1,w2,w3,w6,w263],[w0,w397,w1,w2,w3,w6,w263],[w91,w0,w1,w3,w31,w6,w263],[w139,w91,w0,w1,w3,w6,w263],[w398,w0,w1,w2,w3,w6,w263],[w91,w0,w1,w75,w3,w6,w263],[w76,w91,w0,w1,w3,w6,w263],[w0,w298,w1,w2,w3,w6,w263],[w0,w399,w2,w3,w6,w263],[w0,w189,w2,w3,w21,w6,w263],[w0,w1,w2,w124,w21,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 54 [17364174566940414431,8910019396732313574,5958576700753184630,8940172110840174599,11609700562919403776,74766834205110]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w0,w1,w2,w3,w400,w6,w263],[w0,w401,w2,w3,w21,w6,w263],[w110,w56,w228,w0,w2,w3,w6],[w0,w1,w2,w3,w402,w6,w263],[w56,w0,w2,w283,w3,w6,w263],[w0,w1,w85,w283,w3,w6,w263],[w41,w0,w1,w283,w3,w6,w263],[w56,w0,w283,w3,w6,w263],[w0,w1,w283,w26,w3,w6,w263],[w88,w0,w1,w283,w3,w6,w263],[w56,w193,w0,w3,w6,w263],[w193,w0,w1,w26,w3,w6,w263],[w27,w193,w0,w1,w3,w6,w263],[w56,w0,w2,w403,w6,w263],[w0,w1,w85,w2,w403,w6,w263],[w41,w0,w1,w2,w403,w6,w263],[w194,w0,w1,w2,w21,w6,w263],[w84,w194,w0,w1,w2,w6,w263],[w194,w0,w404,w2,w6,w263],[w194,w0,w1,w2,w405,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 61 [1131526447237260480,917524592748909819,17685404860730247999,383029973363727283,914437102064007966,13529673045825814544,301131899400395]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w406,w194,w0,w1,w2,w6,w263],[w56,w194,w0,w2,w6,w263],[w194,w0,w1,w85,w2,w6,w263],[w86,w194,w0,w1,w2,w6,w263],[w56,w101,w228,w2,w3,w6],[w101,w228,w1,w33,w2,w3,w6],[w101,w228,w1,w2,w3,w21,w6],[w84,w101,w228,w1,w2,w3,w6],[w22,w101,w228,w1,w2,w3,w6],[w101,w228,w1,w85,w2,w3,w6],[w101,w228,w1,w2,w3,w6,w40],[w41,w101,w228,w1,w2,w3,w6],[w86,w101,w228,w1,w2,w3,w6],[w101,w228,w1,w2,w26,w3,w6],[w101,w228,w1,w2,w3,w6,w87],[w88,w101,w228,w1,w2,w3,w6],[w27,w101,w228,w1,w2,w3,w6],[w56,w101,w0,w85,w2,w3,w263],[w41,w56,w101,w0,w2,w3,w263],[w300,w0,w1,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 76 [8868906247040777807,1004465426342562545,17636905634744582115,3196135311885369283,3205142912064210607,625767756397345855,11165126103893801279,17494815355086483244,7489822491623293725,17631545240932925291,4791638361998745539,1109258243]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w101,w249,w1,w2,w3,w6,w263],[w407,w0,w1,w2,w3,w6,w263],[w101,w349,w1,w2,w3,w6,w263],[w408,w0,w1,w2,w3,w6,w263],[w101,w221,w1,w2,w3,w6,w263],[w101,w0,w1,w2,w3,w12,w263],[w101,w0,w1,w2,w8,w3,w263],[w98,w101,w1,w2,w3,w6,w263],[w101,w0,w1,w2,w68,w6,w263],[w69,w101,w0,w1,w2,w6,w263],[w101,w142,w1,w2,w3,w6,w263],[w226,w101,w1,w2,w3,w6,w263],[w101,w0,w1,w3,w31,w6,w263],[w139,w101,w0,w1,w3,w6,w263],[w101,w251,w1,w2,w3,w6,w263],[w101,w0,w1,w75,w3,w6,w263],[w76,w101,w0,w1,w3,w6,w263],[w0,w237,w2,w3,w6],[w228,w0,w82,w33,w2,w3,w6],[w228,w0,w82,w2,w3,w21,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 120 [10377079041856748059,17381630743221967640,18379131781152910407,15427064971469488397,12948265994534488560,292155295425282757,12422389983887036395,1898192128556530129,11093405635732855611,1918316949596615135,1287939350668969599,16101246036015521280,16139492244676540465,16365512291397663793,2157578122589761983,5472928167670964004,2159829924347068895,1542569955]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w84,w228,w0,w82,w2,w3,w6],[w22,w228,w0,w82,w2,w3,w6],[w228,w0,w82,w85,w2,w3,w6],[w228,w0,w82,w2,w3,w6,w40],[w41,w228,w0,w82,w2,w3,w6],[w86,w228,w0,w82,w2,w3,w6],[w228,w0,w82,w2,w26,w3,w6],[w228,w0,w82,w2,w3,w6,w87],[w88,w228,w0,w82,w2,w3,w6],[w27,w228,w0,w82,w2,w3,w6],[w56,w228,w0,w33,w2,w3,w6],[w56,w228,w0,w2,w3,w21,w6],[w84,w56,w228,w0,w2,w3,w6],[w22,w56,w228,w0,w2,w3,w6],[w56,w228,w0,w85,w2,w3,w6],[w56,w228,w0,w2,w3,w6,w40],[w41,w56,w228,w0,w2,w3,w6],[w86,w56,w228,w0,w2,w3,w6],[w56,w228,w0,w2,w26,w3,w6],[w56,w228,w0,w2,w3,w6,w87]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 78 [14131715371472470495,4746534651214916600,3755430891258153970,18140229364808133624,8439170378943872951,14697625056079497208,13763949502742331487,6887162678982479357,14078779470351818500,17349380750126226928,2157447972059529155,16713042866623762310,9216318402668917375,16581674115855747327,25417411920591]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w88,w56,w228,w0,w2,w3,w6],[w27,w56,w228,w0,w2,w3,w6],[w228,w0,w1,w2,w3,w6,w219],[w137,w228,w0,w1,w2,w3,w6],[w86,w228,w0,w1,w33,w3,w6],[w249,w228,w1,w2,w3,w6],[w228,w0,w1,w3,w21,w6,w40],[w41,w228,w0,w1,w3,w21,w6],[w88,w228,w0,w1,w2,w21,w6],[w228,w0,w1,w2,w3,w260,w6],[w312,w228,w0,w1,w2,w3,w6],[w0,w267,w1,w2,w3,w6],[w228,w0,w1,w2,w3,w6,w409],[w228,w0,w1,w2,w3,w410,w6],[w84,w228,w0,w1,w3,w6,w40],[w22,w0,w264,w1,w2,w3,w6],[w0,w264,w1,w2,w3,w6],[w411,w228,w0,w1,w2,w3,w6],[w228,w0,w1,w2,w3,w6,w12],[w412,w228,w0,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 101 [2159747542477111647,690301847544530743,6625330888189608055,17478306814329844831,17478319920141930316,570574095636801309,12645315527969802935,12321975444687822325,3429890817966677495,17659141317892719867,12997916032977296490,13323650977069070006,16099149338429044734,2876280689]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w228,w0,w1,w2,w8,w3,w6],[w22,w228,w0,w1,w85,w3,w6],[w22,w86,w228,w0,w1,w3,w6],[w22,w228,w0,w1,w2,w6,w87],[w88,w22,w228,w0,w1,w2,w6],[w0,w1,w2,w268,w3,w6],[w228,w0,w1,w2,w68,w6],[w69,w228,w0,w1,w2,w3,w6],[w69,w228,w0,w1,w2,w6],[w228,w0,w1,w85,w3,w6,w40],[w230,w0,w1,w2,w3,w6,w40],[w230,w0,w1,w2,w3,w6],[w142,w228,w1,w2,w3,w6,w40],[w142,w228,w1,w2,w3,w6],[w222,w228,w1,w2,w3,w6,w40],[w228,w0,w70,w2,w3,w6,w40],[w13,w228,w0,w2,w3,w6,w40],[w86,w228,w0,w1,w3,w6,w40],[w228,w0,w1,w2,w45,w3,w6],[w223,w228,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 107 [13165657221322503295,8860719382023081206,13250424527120103615,14946179149780176758,13801269511043628665,12463824092343574015,10644123529734846303,17725094790867949407,13802108646182483503,2159314345056935418,10346451487806584600,14958696755805534581,1007874437279702896,4674466691780153172,11436996380372977910,4081094868016649]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w228,w0,w1,w2,w71,w3,w6],[w41,w86,w228,w0,w1,w3,w6],[w228,w0,w1,w225,w2,w3,w6],[w0,w1,w2,w26,w3,w265,w6],[w0,w1,w2,w3,w265,w6],[w228,w0,w1,w2,w3,w31,w6],[w228,w0,w1,w26,w3,w31,w6],[w228,w0,w1,w3,w31,w6],[w139,w228,w0,w1,w26,w3,w6],[w139,w228,w0,w1,w3,w6],[w88,w228,w0,w1,w2,w26,w6],[w228,w0,w1,w2,w26,w6,w87],[w272,w0,w1,w2,w3,w6],[w251,w228,w1,w2,w3,w6],[w228,w0,w1,w75,w3,w6],[w76,w228,w0,w1,w2,w3,w6],[w76,w228,w0,w1,w3,w6],[w88,w228,w413,w1,w2,w3,w6],[w88,w94,w228,w1,w2,w3,w6],[w94,w228,w1,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 112 [17076666683570490831,12617671709074781880,17327237491160587769,18356310792624654365,16140039318851096400,18410653681208455313,17575276649565329693,7564086934008166163,10860777024162730463,224600430078791275,2164326619515059391,8337209038920348135,14926601736494194478,7746737707702007667,14659623465564667662,16184047128921890560,2096158249580401]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w88,w228,w0,w325,w2,w3,w6],[w88,w228,w0,w326,w2,w3,w6],[w228,w0,w1,w2,w372,w3,w6],[w88,w27,w228,w0,w1,w2,w6],[w228,w0,w1,w2,w77,w3,w6],[w0,w1,w2,w3,w414,w6,w263],[w0,w78,w1,w3,w31,w6,w263],[w0,w1,w2,w59,w26,w3,w263],[w88,w0,w1,w2,w59,w3,w263],[w0,w1,w2,w3,w415,w6,w263],[w416,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w417,w3,w6,w263],[w0,w1,w85,w328,w3,w6,w263],[w212,w0,w1,w2,w21,w6,w263],[w418,w0,w1,w2,w3,w6,w263],[w0,w1,w419,w2,w3,w6,w263],[w0,w1,w420,w2,w3,w6,w263],[w0,w82,w1,w2,w3,w12,w263],[w0,w82,w1,w2,w8,w3,w263],[w0,w82,w1,w2,w68,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 39 [12342429170474803147,7574483003787022815,10824191557147966897,5229674467006822328,11671096988337077060]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w69,w0,w82,w1,w2,w6,w263],[w142,w82,w1,w2,w3,w6,w263],[w0,w82,w1,w3,w31,w6,w263],[w139,w0,w82,w1,w3,w6,w263],[w251,w82,w1,w2,w3,w6,w263],[w0,w82,w1,w75,w3,w6,w263],[w76,w0,w82,w1,w3,w6,w263],[w0,w82,w328,w3,w21,w6,w263],[w84,w0,w82,w328,w3,w6,w263],[w0,w82,w85,w328,w3,w6,w263],[w86,w0,w82,w328,w3,w6,w263],[w421,w0,w82,w3,w21,w6,w263],[w22,w0,w82,w2,w329,w6,w263],[w422,w0,w82,w2,w3,w6,w263],[w0,w82,w2,w423,w3,w6,w263],[w212,w0,w82,w2,w21,w6,w263],[w330,w0,w82,w33,w2,w3,w6],[w330,w0,w82,w2,w3,w21,w6],[w84,w330,w0,w82,w2,w3,w6],[w22,w330,w0,w82,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 37 [12690962586900406029,1300970602832587543,17987160870395034655,8727399744682277797,13279858283684371956,185946206232452]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w330,w0,w82,w85,w2,w3,w6],[w330,w0,w82,w2,w3,w6,w40],[w41,w330,w0,w82,w2,w3,w6],[w86,w330,w0,w82,w2,w3,w6],[w330,w0,w82,w2,w26,w3,w6],[w330,w0,w82,w2,w3,w6,w87],[w88,w330,w0,w82,w2,w3,w6],[w27,w330,w0,w82,w2,w3,w6],[w218,w0,w82,w2,w3,w6,w263],[w0,w82,w2,w424,w3,w6,w263],[w249,w0,w82,w2,w3,w6,w263],[w418,w0,w82,w2,w3,w6,w263],[w0,w82,w2,w3,w260,w6,w263],[w349,w0,w82,w2,w3,w6,w263],[w0,w82,w419,w2,w3,w6,w263],[w221,w0,w82,w2,w3,w6,w263],[w0,w82,w420,w2,w3,w6,w263],[w0,w82,w2,w3,w12,w263],[w0,w82,w2,w8,w3,w263],[w98,w0,w82,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 67 [10055572458080958539,5438376452515795423,10343503501418175992,1517145243927547656,18123626149571895775,4795076361188838241,4281792187930204299,2385097865625575903,9880321750311336946,10052345057091657201]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w0,w82,w2,w68,w6,w263],[w69,w0,w82,w2,w6,w263],[w27,w0,w82,w85,w2,w3,w263],[w142,w0,w82,w2,w3,w6,w263],[w142,w82,w2,w3,w6,w263],[w287,w0,w82,w2,w3,w6,w263],[w287,w0,w2,w3,w6,w263],[w223,w0,w82,w2,w3,w6,w263],[w0,w82,w288,w2,w3,w6,w263],[w0,w288,w2,w3,w6,w263],[w226,w0,w82,w2,w3,w6,w263],[w0,w82,w2,w3,w31,w6,w263],[w0,w82,w3,w31,w6,w263],[w139,w0,w82,w3,w6,w263],[w251,w0,w82,w2,w3,w6,w263],[w251,w82,w2,w3,w6,w263],[w311,w0,w82,w2,w3,w6,w263],[w311,w0,w2,w3,w6,w263],[w0,w82,w75,w3,w6,w263],[w76,w0,w82,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 131 [2262937727594789311,6995982609593524058,16076478247775797009,13366555608600149409,16085485812605132275,4965532996766027153,4298676426866926047,5720830414889624081,17922116916319336441,2220585906676555719,18266337348787810783,2158545693224942365,12817027961353408794,9519071342654321589,4281548805789137803,2734285657801318305,1524022687316991803,832949521607243258]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w94,w0,w82,w2,w3,w6,w263],[w0,w1,w2,w3,w425,w6,w263],[w218,w56,w0,w2,w3,w6,w263],[w56,w249,w0,w2,w3,w6,w263],[w56,w0,w2,w3,w260,w6,w263],[w56,w0,w2,w3,w260,w263],[w312,w56,w0,w2,w3,w263],[w56,w349,w0,w2,w3,w6,w263],[w56,w221,w0,w2,w3,w6,w263],[w98,w56,w0,w2,w3,w6,w263],[w56,w0,w2,w68,w6,w263],[w69,w56,w0,w2,w6,w263],[w56,w0,w85,w2,w26,w3,w263],[w56,w142,w0,w2,w3,w6,w263],[w56,w142,w2,w3,w6,w263],[w56,w222,w2,w3,w6,w263],[w56,w223,w0,w2,w3,w6,w263],[w226,w56,w0,w2,w3,w6,w263],[w56,w0,w2,w3,w31,w6,w263],[w56,w0,w3,w31,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 87 [5841527108016143807,13204799796993378741,2157613307756023295,12330281813675020683,6916148319658684895,914505262049575861,2161375333697855387,18155894617828038091,4255050285753151967,2701600944031735839,17086339990193760242,2283852742059433457,116977]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w139,w56,w0,w3,w6,w263],[w56,w251,w0,w2,w3,w6,w263],[w56,w251,w2,w3,w6,w263],[w56,w426,w2,w3,w6,w263],[w56,w0,w75,w3,w6,w263],[w76,w56,w0,w3,w6,w263],[w56,w94,w0,w2,w3,w6,w263],[w0,w1,w2,w427,w3,w6,w263],[w428,w1,w2,w3,w6,w263],[w0,w1,w3,w314,w6,w263],[w315,w0,w1,w2,w3,w6,w263],[w249,w0,w1,w3,w6,w40,w263],[w41,w249,w0,w1,w3,w6,w263],[w88,w249,w0,w1,w2,w6,w263],[w0,w1,w3,w262,w6,w263],[w94,w0,w1,w2,w21,w6,w263],[w0,w1,w3,w260,w31,w6,w263],[w339,w0,w1,w2,w3,w260,w6],[w429,w0,w1,w2,w3,w6,w263],[w349,w0,w1,w3,w6,w40,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 88 [11172318098328874015,1530055034513109711,1529883528466260001,4257904956728491809,2466697785181893087,6129729074994732821,2951855523221143619,7111487009991752385,8485308690956206353,12817126960120970383,38573101568446715]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w430,w0,w1,w2,w3,w6,w263],[w221,w0,w1,w2,w6,w87,w263],[w88,w221,w0,w1,w2,w6,w263],[w0,w54,w1,w2,w354,w3,w6],[w431,w1,w2,w3,w6,w263],[w98,w22,w0,w1,w3,w6,w263],[w22,w224,w0,w1,w3,w6,w263],[w22,w251,w0,w1,w2,w6,w263],[w22,w251,w1,w2,w6,w263],[w22,w94,w0,w1,w2,w6,w263],[w98,w0,w1,w3,w6,w40,w263],[w0,w1,w68,w6,w40,w263],[w69,w0,w432,w1,w2,w6,w263],[w69,w433,w0,w1,w2,w6,w263],[w69,w0,w434,w1,w2,w6,w263],[w147,w0,w1,w3,w6,w263],[w0,w1,w85,w3,w31,w6,w263],[w222,w142,w1,w2,w3,w6,w263],[w142,w0,w70,w2,w3,w6,w263],[w13,w142,w0,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 72 [13075816842403577883,5900128358357407607,8871549554036371735,940559597303830113,12788853205357648031,16070448420197454078,13357477844187591744,1044051711495667]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w334,w142,w1,w2,w3,w6,w40],[w142,w70,w1,w2,w3,w6,w263],[w142,w70,w2,w3,w6,w263],[w13,w142,w2,w3,w6,w263],[w142,w1,w2,w3,w6,w435],[w342,w142,w1,w2,w3,w6,w263],[w334,w142,w1,w2,w3,w6],[w222,w436,w1,w2,w3,w6,w40],[w13,w222,w2,w3,w6,w263],[w222,w1,w2,w3,w6,w435],[w0,w70,w1,w2,w3,w6,w435],[w0,w70,w2,w3,w6,w435],[w0,w1,w3,w437,w31,w6,w263],[w139,w0,w1,w3,w437,w6,w263],[w226,w0,w1,w3,w31,w6,w263],[w226,w139,w0,w1,w3,w6,w263],[w88,w226,w0,w1,w2,w6,w263],[w226,w0,w1,w2,w6,w87,w263],[w72,w0,w1,w3,w31,w6,w263],[w72,w139,w0,w1,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 62 [2159126236034366159,13969917707865415548,13969984878662087607,14468026968453657528,1005919762962324978,2068782808113307460,16085476560695839547,1092188141834609728,9130220986850737845,7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w72,w438,w0,w1,w2,w3,w6],[w139,w0,w1,w3,w31,w6,w263],[w438,w0,w1,w2,w3,w31,w6],[w88,w0,w1,w31,w6,w263],[w438,w0,w1,w3,w31,w6],[w322,w0,w1,w3,w31,w6,w263],[w323,w0,w1,w3,w31,w6,w263],[w0,w439,w1,w3,w31,w6,w263],[w0,w1,w31,w6,w87,w263],[w139,w438,w0,w1,w3,w6],[w324,w0,w1,w2,w6,w263],[w343,w251,w1,w2,w3,w6,w263],[w336,w251,w1,w2,w3,w6],[w88,w440,w0,w1,w3,w6,w263],[w94,w0,w325,w2,w3,w6,w263],[w94,w0,w326,w2,w3,w6,w263],[w88,w441,w0,w326,w2,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 256) (nx := stop_x_5) (decHints stop_P 51 [5832464230488011233,18228814134258833983,17370544151090606459,16246592802188630301,16094522711546076659,14610204056769247937,916339103855669960,94821097302888927]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6))) ++ ((stop_d_6_7 ++ (stop_d_6_8 ++ stop_d_6_9)) ++ ((stop_d_6_10 ++ stop_d_6_11) ++ (stop_d_6_12 ++ stop_d_6_13)))) ++ (((stop_d_6_14 ++ (stop_d_6_15 ++ stop_d_6_16)) ++ ((stop_d_6_17 ++ stop_d_6_18) ++ (stop_d_6_19 ++ stop_d_6_20))) ++ ((stop_d_6_21 ++ (stop_d_6_22 ++ stop_d_6_23)) ++ ((stop_d_6_24 ++ stop_d_6_25) ++ (stop_d_6_26 ++ stop_d_6_27)))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6))) (LevelN_append (LevelN_append stop_l_6_7 (LevelN_append stop_l_6_8 stop_l_6_9)) (LevelN_append (LevelN_append stop_l_6_10 stop_l_6_11) (LevelN_append stop_l_6_12 stop_l_6_13)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_14 (LevelN_append stop_l_6_15 stop_l_6_16)) (LevelN_append (LevelN_append stop_l_6_17 stop_l_6_18) (LevelN_append stop_l_6_19 stop_l_6_20))) (LevelN_append (LevelN_append stop_l_6_21 (LevelN_append stop_l_6_22 stop_l_6_23)) (LevelN_append (LevelN_append stop_l_6_24 stop_l_6_25) (LevelN_append stop_l_6_26 stop_l_6_27)))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 557 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w1,w2,w442,w3,w6,w263],[w443,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w3,w6,w444,w263],[w345,w0,w1,w2,w3,w6,w263],[w150,w228,w1,w2,w3,w6],[w150,w0,w1,w33,w2,w3,w6,w263],[w150,w0,w1,w2,w3,w21,w6,w263],[w84,w150,w0,w1,w2,w3,w6,w263],[w22,w150,w0,w1,w2,w3,w6,w263],[w150,w0,w1,w85,w2,w3,w6,w263],[w150,w0,w1,w2,w3,w6,w40,w263],[w41,w150,w0,w1,w2,w3,w6,w263],[w86,w150,w0,w1,w2,w3,w6,w263],[w150,w0,w1,w2,w26,w3,w6,w263],[w150,w0,w1,w2,w3,w6,w87,w263],[w88,w150,w0,w1,w2,w3,w6,w263],[w27,w150,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w346,w3,w6,w263],[w0,w161,w1,w2,w3,w6,w263],[w0,w1,w2,w3,w6,w162,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 377 [4846773699141173296,14637458489917783219,1276265007847606680,3683391000625156918,3684844995279585299,1306420088748000067,5527098992737490995,10967138798192932404,16357288202790252681,16181591805041966257,715720499648316158,8155860799348776110,14643090384996069935,7835619848447735651,12696152265582140163,6869745021147333813,4522947936991533838,5470821395969329970,14651180796497587379,18018720695004111603,13600222432386699076,5471014820876872453,12943867949059615923,3761687870080024582,12256070413779153837,4629851703320180209,3896095483688464864,17380289506116182547,3688452510042886406,1540905228414759730,9455424053778]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w0,w163,w1,w2,w3,w6,w263],[w164,w228,w1,w2,w3,w6],[w164,w0,w1,w33,w2,w3,w6,w263],[w164,w0,w1,w2,w3,w21,w6,w263],[w84,w164,w0,w1,w2,w3,w6,w263],[w22,w164,w0,w1,w2,w3,w6,w263],[w164,w0,w1,w85,w2,w3,w6,w263],[w164,w0,w1,w2,w3,w6,w40,w263],[w41,w164,w0,w1,w2,w3,w6,w263],[w86,w164,w0,w1,w2,w3,w6,w263],[w164,w0,w1,w2,w26,w3,w6,w263],[w164,w0,w1,w2,w3,w6,w87,w263],[w88,w164,w0,w1,w2,w3,w6,w263],[w27,w164,w0,w1,w2,w3,w6,w263],[w275,w0,w2,w3,w6,w263],[w166,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w3,w6,w167,w263],[w95,w0,w1,w2,w3,w6,w263],[w99,w91,w1,w2,w3,w6,w263],[w101,w99,w1,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 443 [3459168357214011456,12256013240378858819,15196021667602727729,3743123595165906097,13835462529655037696,14042395164613017609,17951209538109333001,4571987254850105138,13130160549255926772,8044351561791442791,9366378011625896496,12917571691549285172,9508103765114287812,3106195438255599665,7158176057949012235,5707260257735089981,3476538237064537848,3388008543775072050,17528965909114700853,3581828657187108452,11472691338300093763,8786594327334687030,13686685347964208191,17730594757248394948,10733262356754699789,4840418748269658591,13132440769903333555,3981062163954612765,6921997710040096750,2157757164228359723,16068867542635992384,2406613018025934432,12760300317327300626,2475672549118252726,6925957892608566706,2334626313494798907,9913153415621517648,2667050532762615835,6595970693561647189,7971183669448509173,1154422536610207077,24019625151111761,751907968757724501,3193651438367540526,1436874064]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w99,w228,w0,w1,w2,w3,w6],[w99,w0,w82,w2,w3,w6,w263],[w56,w99,w0,w2,w3,w6,w263],[w22,w99,w0,w1,w3,w6,w263],[w99,w0,w1,w3,w6,w40,w263],[w99,w0,w1,w2,w26,w3,w6,w263],[w27,w99,w0,w1,w2,w3,w6,w263],[w56,w0,w2,w18,w3,w6,w263],[w0,w1,w2,w20,w3,w6,w263],[w0,w1,w2,w169,w3,w6,w263],[w170,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w18,w26,w3,w6,w263],[w88,w0,w1,w2,w18,w3,w6,w263],[w53,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w5,w3,w6,w263],[w92,w0,w1,w2,w3,w6,w263],[w29,w0,w1,w2,w3,w6,w172,w263],[w0,w1,w2,w3,w6,w172,w263],[w445,w0,w1,w2,w3,w6,w263],[w29,w0,w1,w2,w173,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 498 [13204001879614785944,542392797336398710,7998516566459184903,2157333101000223611,6207674038600532192,377744942082603192,1287852743819292512,26265159332087104,908490539795570609,14192467484423292240,1005805062150135637,7665885992015785799,17973821021851611834,16092985431958449060,6320047491107386480,16525692730673004638,134950712863225585,14264597603106807652,15708027050435155547,15267290701126192304,864726428539355397,302929612275122285,9305017377036311393,12611262266840520857,9223840501314493281,6211313001767504025,2657275066077811298,14127513506746669906,11609699306025235404,4701301572265365681,1287785269156852036,9338655333110714667,7744801761165973368,16220565106034164587,1960265772472734241,6384275367617274139,17415903248876107637,1994254260316019479,4272491492345754288,3761134880761634594,2387489583213650980,2586180758202235682,2891893780623074372,12804387003924228505,4764236323407013873,23389]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w1,w2,w173,w3,w6,w263],[w29,w228,w0,w1,w2,w3,w6],[w29,w0,w82,w2,w3,w6,w263],[w29,w56,w0,w2,w3,w6,w263],[w29,w0,w1,w33,w3,w6,w263],[w29,w22,w0,w1,w3,w6,w263],[w29,w0,w1,w3,w6,w40,w263],[w41,w29,w0,w1,w3,w6,w263],[w29,w0,w1,w2,w26,w3,w6,w263],[w88,w29,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w363,w6,w263],[w0,w176,w1,w2,w3,w6,w263],[w0,w176,w1,w2,w6,w263],[w0,w1,w2,w3,w6,w177,w263],[w0,w178,w1,w2,w3,w6,w263],[w100,w91,w1,w2,w3,w6,w263],[w56,w100,w0,w2,w3,w6,w263],[w100,w0,w1,w2,w26,w3,w6,w263],[w27,w100,w0,w1,w2,w3,w6,w263],[w36,w0,w365,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 534 [11482760360627996245,9201130082355393584,17362772976281733107,1278828346095480663,224601341799672495,1377531496737807131,543132614555040648,6554790209181366094,31525678552739933,3459616071339439743,13288699926924665088,18279829813529577656,15308612501598327581,4548564915603196634,17545786596881742587,8634866855533895,16105749634109886469,11725040745691412785,2161076321849440186,720769641174739843,13307885229535079211,2000475587699912705,5989214344099753742,13434482930939933151,7770188035896663,16085955108449398811,3106211724364805681,12686132034919930667,12442432137391239394,18083977664589525375,13101729640194776561,12875981666685935397,4746532314903677713,3127016982334283266,13520010640552407734,4827860441309056501,11061159612016010804,1891298633456889352,3128840880584974523,13793975566270128481,13486982044358942210,2873333808755745777,7090464769998599103,4854326903722549781,9914674694033057332,522944250304745472,10096509837475119109,6043915037251229052,197894510508768000,13380199712645431072,17429024016526524425,4746583986586456183,17411093231192563561,6625129338009890592,6563348711411555825,2036153772653216016,17]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w366,w36,w0,w2,w3,w6,w263],[w366,w0,w2,w3,w6,w263],[w36,w0,w1,w2,w34,w3,w6,w263],[w0,w1,w2,w34,w3,w6,w263],[w179,w36,w0,w1,w2,w3,w6,w263],[w180,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w3,w6,w181,w263],[w182,w0,w1,w2,w3,w6,w263],[w183,w0,w1,w2,w3,w6,w263],[w36,w91,w1,w2,w3,w6,w263],[w101,w36,w1,w2,w3,w6,w263],[w36,w228,w0,w1,w2,w3,w6],[w36,w0,w82,w2,w3,w6,w263],[w56,w36,w0,w2,w3,w6,w263],[w36,w0,w1,w2,w21,w6,w263],[w22,w36,w0,w1,w2,w6,w263],[w36,w0,w1,w85,w2,w3,w6,w263],[w86,w36,w0,w1,w2,w3,w6,w263],[w36,w0,w1,w2,w6,w87,w263],[w88,w36,w0,w1,w2,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 547 [13769402986440754192,72157972979912711,11240671382532456449,16083214023025099747,2183027496377586480,6995989472854979041,3994868839041663153,4331123750177600564,13301805576653571744,16094463122363627511,4905364548086397761,6996150564817351444,1691244156648808747,2314862443523889950,6063028388541742207,2459249079492960849,4770915684208640571,11061440082495091268,3535336793370751528,1234274486282633539,16129625965903483136,4831786126353175600,1306325718583522737,428141036349131916,72058354247205137,6850023489588760592,1004425894579147025,17854510827616460820,504410856843839447,3464217453543157767,439522502630031105,1157434499668189712,1509850554266817504,4872022259015153,1234566861958356913,17464696576227974043,18177055492568080132,13904108155947673227,5041622960800009231,12758699256174220639,13912007471327292944,18239041315489699573,13600684045223553151,1202772610554810128,6780082489553321231,6205384011081777408,1224997790390807537,16264733633277983729,4735317492]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w56,w0,w2,w3,w378,w6,w263],[w0,w1,w373,w3,w6,w263],[w292,w0,w1,w2,w3,w6,w263],[w292,w0,w1,w3,w6,w263],[w0,w1,w85,w2,w3,w378,w6,w263],[w41,w0,w1,w2,w3,w378,w6,w263],[w0,w1,w2,w3,w374,w6,w263],[w375,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w381,w3,w6,w263],[w0,w1,w2,w3,w6,w383,w263],[w0,w1,w2,w3,w384,w6,w263],[w295,w228,w0,w1,w2,w3,w6],[w295,w0,w82,w2,w3,w6,w263],[w295,w56,w0,w2,w3,w6,w263],[w295,w22,w0,w1,w2,w6,w263],[w295,w0,w1,w85,w2,w3,w6,w263],[w41,w295,w0,w1,w2,w3,w6,w263],[w88,w295,w0,w1,w2,w6,w263],[w0,w1,w2,w11,w3,w6,w263],[w0,w1,w2,w3,w6,w184,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 555 [6043848295527238832,13726691078315580912,40286172598824975,1368542029894045888,7305039420179636703,13405990825410046821,4836308972836600736,2157824239885615156,12252901482840037606,1998220808235962123,17415624958450604860,12952830205438400285,801093722543360945,4340550439868801210,5124515860502674107,4400565283596632287,17568372211142648011,17293896525990149045,12261632409311608604,307409286468304906,9914674657273992755,1004783964240422624,10311259851970318566,14923803684844281506,17345782712076710437,13172749658572433181,7089039802929132067,1231903282249601317,2886235406177338800,17417362724816372547,12876215606181885725,6848744018059243537,12464161841036700326,8070986192105609352,8072544485433636559,5257591321949925376,3026535605035074305,18112916438056996082,18122753993032989184,2520608827461554452,9291147830888395231,10308740648726935567,834854492355372275,25996927726915963,8609711442816765866,9358312615631976543,6567654324414772908,14961099775075642831,17294016709672086639,1920705743676184861,5257494116046413297,4863334954403397855,1631113406136053827,2308263591345951199,4774733710742266336,9914674657521391142]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w0,w185,w1,w2,w3,w6,w263],[w43,w91,w1,w2,w3,w6,w263],[w56,w43,w0,w2,w3,w6,w263],[w43,w0,w1,w85,w2,w3,w6,w263],[w86,w43,w0,w1,w2,w3,w6,w263],[w110,w91,w1,w2,w3,w6,w263],[w91,w0,w1,w2,w391,w3,w6,w263],[w0,w1,w2,w391,w3,w6,w263],[w187,w91,w0,w1,w2,w3,w6,w263],[w91,w0,w1,w2,w3,w446,w6,w263],[w188,w91,w0,w1,w2,w3,w6,w263],[w188,w0,w1,w2,w3,w6,w263],[w91,w1,w2,w3,w6,w109,w263],[w91,w228,w0,w1,w2,w3,w6],[w91,w228,w1,w2,w3,w6],[w91,w0,w82,w2,w3,w6,w263],[w56,w91,w0,w2,w3,w6,w263],[w91,w0,w1,w33,w2,w3,w6,w263],[w91,w0,w1,w2,w3,w21,w6,w263],[w84,w91,w0,w1,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 441 [1234375187378746848,6421552599782758400,4922015844798544,5780684529984123920,864862218478428176,473404755810451565,13499555211967067094,5918363296906353488,1971206647658053650,5887712471829296566,3762604665380739931,12745671357094239732,441382042737384951,6176126256281000071,10511237727573353911,6561791165077200378,1276265008300304049,7735803832497733910,16068862284862001515,1175441764343811473,543132357931827232,8091843092030875438,1978051602548592,10129942982444391943,7743573314526612736,14379004087440560608,8970198951360433272,635162616456313996,2159705325502853261,10338452167571453722,3469661369289914618,12256217595704730436,4591597258506241,5476377842122752032,5917731911068931072,142983883824599519,2450263126172087488,17637434941669931248,16112223570576243229,8431155657502845601,16116795135848229659,11664154467540269985,533597136624835436]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w22,w91,w0,w1,w2,w3,w6,w263],[w91,w0,w1,w85,w2,w3,w6,w263],[w91,w0,w1,w2,w3,w6,w40,w263],[w41,w91,w0,w1,w2,w3,w6,w263],[w86,w91,w0,w1,w2,w3,w6,w263],[w91,w0,w1,w2,w26,w3,w6,w263],[w91,w0,w1,w2,w3,w6,w87,w263],[w88,w91,w0,w1,w2,w3,w6,w263],[w27,w91,w0,w1,w2,w3,w6,w263],[w56,w0,w2,w3,w6,w109,w263],[w0,w189,w2,w3,w6,w263],[w0,w1,w2,w3,w21,w6,w109,w263],[w447,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w124,w3,w6,w263],[w110,w0,w448,w2,w3,w6,w263],[w110,w0,w401,w2,w3,w6,w263],[w0,w401,w2,w3,w6,w263],[w0,w1,w2,w449,w3,w6,w263],[w0,w1,w2,w127,w3,w6,w263],[w110,w101,w1,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 401 [8956633838949899761,470891791651642155,2159294630244249627,16076539797637816298,549966477476450481,130641437033004061,5887618685387216886,75164820510210703,17488004681077329755,1491218836304444189,2158827168216821851,130648034102770795,768459631535001777,2157447424167776272,5911328105439371,3502563561345581089,3761407761641889822,2182928763623895326,2159437054667854369,3296909808281451179,2472944656154112480,4468170155155298694,17393383416845762561,2925511416251263773,81387109700607266,2322575377764072224,2306160927611027970,2175241085368617803,4482263829420445664,2182928763624037873,121687029351911969,4260987036602942327,12689060746632473109,1455848737830449413,11031584884296915809,2318951245141936153,2305881355673665829]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w110,w228,w0,w1,w2,w3,w6],[w110,w0,w82,w2,w3,w6,w263],[w110,w56,w0,w2,w3,w6,w263],[w110,w0,w1,w2,w3,w21,w6,w263],[w0,w1,w2,w283,w3,w6,w263],[w0,w1,w283,w3,w6,w263],[w193,w0,w1,w3,w6,w263],[w0,w1,w2,w403,w6,w263],[w194,w0,w1,w2,w3,w6,w263],[w194,w0,w1,w2,w6,w263],[w101,w228,w1,w2,w3,w6],[w56,w101,w0,w2,w3,w6,w263],[w101,w0,w1,w33,w2,w3,w6,w263],[w101,w0,w1,w2,w3,w21,w6,w263],[w84,w101,w0,w1,w2,w3,w6,w263],[w22,w101,w0,w1,w2,w3,w6,w263],[w101,w0,w1,w85,w2,w3,w6,w263],[w101,w0,w1,w2,w3,w6,w40,w263],[w41,w101,w0,w1,w2,w3,w6,w263],[w86,w101,w0,w1,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 496 [2164472685277972888,8102040602628502247,144919059687829511,9223689959551578591,5486193740779916171,13382923481081074258,5925570656396648451,16080711997089348897,4098366785734381233,12805897646906475572,12807550261641736631,7064443203251061179,16132077427320526875,13236562754416680432,13959946897672862449,13024937317714751923,12953420943103343543,7112920352797965835,16071656032848012645,2158726987065984449,13525169478431652732,16144118259997603259,13447944065309864095,13239107220204690928,11581582017918007227,1007734154107861515,7147287655437351875,16179630339935723803,4475665296377377048,61957428160962127,3323588214060605200,945176066278497871,12885325273479639520,2183994837463721211,34906187182956288,16117833073831182380,2158862353395741649,15122961233584709485,14780246430919237113,5751624408632250847,18424753008143250635,18086557387254148125,5476607902859444703,73584867238714112,17202951158170142,13116646083137692127,16091395068139735911,723885331374519505,2157610978799444447,454333530602598462,16115703748660960752,17324536325020384449,16275866245386038813,804766837372755448,17329039864883429825,17996911192611708937,18077975575153941789,16122356636451835165,2157641287309446369,16072750994611452699,2355910079389829585,4258929562992184496,5773084735435660127,15191168738842181659,3172859851]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w101,w0,w1,w2,w26,w3,w6,w263],[w101,w0,w1,w2,w3,w6,w87,w263],[w88,w101,w0,w1,w2,w3,w6,w263],[w27,w101,w0,w1,w2,w3,w6,w263],[w228,w0,w82,w2,w3,w6],[w56,w228,w0,w2,w3,w6],[w228,w0,w1,w33,w2,w3,w6],[w228,w0,w1,w2,w3,w21,w6],[w84,w228,w0,w1,w2,w3,w6],[w22,w228,w0,w1,w2,w3,w6],[w228,w0,w1,w85,w2,w3,w6],[w228,w0,w1,w2,w3,w6,w40],[w41,w228,w0,w1,w2,w3,w6],[w86,w228,w0,w1,w2,w3,w6],[w228,w0,w1,w2,w26,w3,w6],[w228,w0,w1,w2,w3,w6,w87],[w88,w228,w0,w1,w2,w3,w6],[w27,w228,w0,w1,w2,w3,w6],[w196,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w3,w6,w197,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 726 [12754388123118715359,2161413219146517520,3223468054811893709,1006008588221654395,12744375437679784342,18141277692600720892,13063849539130247965,725340252873248016,3395979821851835152,16071095307600731641,11664268101857182961,8006826131722059264,18010422190607430111,17428876810461884189,12947788261170685,13883362473004604587,12365947366234954761,15042279697551240092,15043941157602513094,2733799257373331654,16069302926613428464,16073397595306659249,3311274783633437186,207007450585554768,12695077814874942968,9765897526719546079,15122937398540312439,206988690246904580,3312344946796427121,15194866826576574432,17777599351065011890,12713663044991285121,18064126146867325702,14319031677666422557,13218648605561058997,3312032569124531702,9833435161440054097,8554436905179049991,1094647469393253087,2159143829110730355,1359923773264027519,14633003728214292601,12730456818253858245,18235883861969434294,14249883791096013101,17831640655324182389,207041466756882312,2512729513532025716,8346246681173569009,17575165072427153287,770270696118355778,12819303022730534827,3311872919152504310,2512850412176918386,2273508373489235832,16109989382237003661,18207970783631964706,3313280294077980568,12618506516466528450,12730284314626228959,3310447952714149370,18159408663552194449,1359923342608446175,8574861904496260798,34544227463607007,13771852847856924535,15122937423214834611,16654643435921152506,8072578979665751537,16136943041126251184,13652472252274752530,18054775815649819837,16104922831889874205,17799120691483508482,17888566068613235501,4681618453892882240,10306214260800176376,17428837145351364091,3665792855153061373,3665845631712439801,16626407134917111292,6986979898114125296,7748082980817909263,1039016458273873771,504476685614043615,7712980472638074987,2512845436661467824,4818700630012947314,13705262267571762866,16102846750275719654,4818699056379331650,12327493450487488262,3312752528332440287,15471757047496570849,3888364949648233684,2161395628672677007,2512781190650585087,9962770978160455155,8118770799826463595,17946578894810989279,16099088780055678752,16626167081149005777,14574567800113999344,3594023788873855809,3701401117856784691,6063083433129882403,590964003361]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w198,w0,w1,w2,w3,w6,w263],[w0,w78,w1,w2,w26,w3,w6,w263],[w27,w0,w78,w1,w2,w3,w6,w263],[w0,w1,w2,w205,w3,w6,w263],[w0,w1,w2,w3,w6,w58,w263],[w0,w1,w2,w59,w3,w6,w263],[w79,w0,w1,w2,w26,w3,w6,w263],[w88,w79,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w450,w3,w6,w263],[w0,w1,w2,w3,w6,w61,w263],[w62,w0,w1,w2,w3,w6,w263],[w0,w80,w1,w85,w2,w3,w6,w263],[w86,w0,w80,w1,w2,w3,w6,w263],[w0,w1,w2,w328,w3,w6,w263],[w212,w0,w1,w2,w3,w6,w263],[w0,w82,w1,w33,w2,w3,w6,w263],[w0,w82,w1,w2,w3,w21,w6,w263],[w84,w0,w82,w1,w2,w3,w6,w263],[w22,w0,w82,w1,w2,w3,w6,w263],[w0,w82,w1,w85,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 401 [11620734220418363872,5972707555646386970,7873100374585766758,3738051590074982219,3538499202402432052,2536474406167847443,2397681170734334771,3882156246315504161,5115277964698927925,9914730769121221446,373222574210826975,12804877013197123859,3608841200927110322,3738213425410339380,4747132095075929523,9914704413122753642,5599341294757557216,10967131662987961922,1646984945101561993,1155342093213910555,820719519349674723,217047253964944561,1096137515215303518,11608930936023003953,4697782767894012954,9521246461719098164,5971512741001562265,4507822809517592852,3770321727922230324,3763900075951914426,3765913521603065812,3611879148993624203,9596593855236887263,17708647465080148703,2251064596339311584,5971673247900775473,35003]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w0,w82,w1,w2,w3,w6,w40,w263],[w41,w0,w82,w1,w2,w3,w6,w263],[w86,w0,w82,w1,w2,w3,w6,w263],[w0,w82,w1,w2,w26,w3,w6,w263],[w0,w82,w1,w2,w3,w6,w87,w263],[w88,w0,w82,w1,w2,w3,w6,w263],[w27,w0,w82,w1,w2,w3,w6,w263],[w0,w82,w2,w328,w3,w6,w263],[w421,w0,w82,w2,w3,w6,w263],[w0,w82,w2,w3,w329,w6,w263],[w212,w0,w82,w2,w3,w6,w263],[w330,w0,w82,w2,w3,w6],[w0,w82,w33,w2,w3,w6,w263],[w0,w82,w2,w3,w21,w6,w263],[w84,w0,w82,w2,w3,w6,w263],[w22,w0,w82,w2,w3,w6,w263],[w0,w82,w85,w2,w3,w6,w263],[w0,w82,w2,w3,w6,w40,w263],[w41,w0,w82,w2,w3,w6,w263],[w86,w0,w82,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 547 [1139960131347043039,12917503574040392753,12917505999213934067,6867343181164100945,16100637172898450461,17667050192973462866,4192734764812157424,10052424553288561716,5599135203352396763,2275146908453585716,1221429201662247694,3311098861605220835,9539259159483178822,1632048222493510539,3905149229726189092,217692746040948019,16114793930013487966,15416727946725582690,3539275752593957450,13277214454540807670,17523843911458523320,16733321494382356013,16104372952265451702,3313632138811536784,8277605317532114902,3976100621221047792,7382208304739807967,6853913137607290352,18293012799382564879,1595994344163303168,11844210172728228024,17498439342443033311,4207170907633821229,3310954656807706426,15395099102326167238,9851827191526121378,3951677723082878982,9659811530994525798,17741418304032939512,1253809817688012065,2266119021828964374,1234130192743950867,17906609584043295455,10312671809009475526,16076757819971526428,17321338684592713314,4846785377592158253,17739102607687049951,9430280761390375398,2744530972731409764,16096742432735884646,16069408651695040130,17476268871700953841,7088965374015412269,12865526458933711442,3312019491231533240,9394897390206640056,4258706716229143435,2442659032964211487,11610900253025062674,15920751936039052826,3313477044307111419,640028967]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w0,w82,w2,w26,w3,w6,w263],[w0,w82,w2,w3,w6,w87,w263],[w88,w0,w82,w2,w3,w6,w263],[w27,w0,w82,w2,w3,w6,w263],[w0,w1,w2,w451,w3,w6,w263],[w0,w1,w2,w215,w3,w6,w263],[w83,w0,w1,w2,w3,w21,w6,w263],[w56,w0,w33,w2,w3,w6,w263],[w56,w0,w2,w3,w21,w6,w263],[w84,w56,w0,w2,w3,w6,w263],[w22,w56,w0,w2,w3,w6,w263],[w56,w0,w85,w2,w3,w6,w263],[w56,w0,w2,w3,w6,w40,w263],[w41,w56,w0,w2,w3,w6,w263],[w86,w56,w0,w2,w3,w6,w263],[w56,w0,w2,w26,w3,w6,w263],[w56,w0,w2,w3,w6,w87,w263],[w88,w56,w0,w2,w3,w6,w263],[w27,w56,w0,w2,w3,w6,w263],[w218,w0,w1,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 680 [4381423952808042241,3313736116675671092,1655123380064351799,1047957800158794463,17445025183648848001,1148169347171100973,5273137066118652662,16079580314366506511,2459362517581178258,182598861893148193,7086092775656599024,16122026335596454418,6281946239138586609,1599977503791850005,207034434825822826,3310725298115977456,3738024116696047463,12254893902409249843,4846785830637093985,9314591032122676019,5229488251766712473,689858890172323037,7569971543321812469,5821388163517583697,15346939181382750945,12729756398022272983,1519253550109220623,16139770186955875630,10583230094269873042,5917536094491037629,6896661527770628180,2264479729295119650,9875816751556599634,17294176478502655313,1230082881828813101,16208983884552015515,16126529979872464668,16086318084340446210,391766976096979344,206899629709632223,11736375479843229173,1052468278189823313,4192276355889942725,17710456052324110581,16079155648945840106,207000853448623522,2387490896432141238,17449682407986641698,2856090305495752497,2250563529396527397,206917221861750115,17597043765474825143,888651364029497523,2158861350585342875,5844424231045952906,8138410191806743122,17409260228501696529,1847284110957973549,3310631907579568863,15042320289781391674,2139951935953904150,147953442183372795,5860232061648514546,1203269401054948850,11180668570262704674,17294465980774163099,13380794904957033261,12258227947495879609,2387511525585726962,2458878883034514196,16281042555735112465,7066743273364139505,2860067332852761654,8579751506267024882,12151360899740383]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w0,w1,w2,w3,w6,w219,w263],[w137,w0,w1,w2,w3,w6,w263],[w86,w0,w1,w33,w3,w6,w263],[w249,w0,w1,w2,w3,w6,w263],[w0,w1,w3,w21,w6,w40,w263],[w41,w0,w1,w3,w21,w6,w263],[w88,w0,w1,w2,w21,w6,w263],[w0,w1,w2,w3,w260,w6,w263],[w312,w0,w1,w2,w3,w6,w263],[w349,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w3,w6,w409,w263],[w0,w1,w2,w3,w410,w6,w263],[w84,w0,w1,w3,w6,w40,w263],[w22,w0,w452,w1,w2,w3,w6,w263],[w22,w221,w0,w1,w2,w3,w6,w263],[w221,w0,w1,w2,w3,w6,w263],[w22,w0,w54,w1,w2,w3,w6,w263],[w411,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w3,w6,w12,w263],[w412,w0,w1,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 631 [144682204812130229,2608765275083703007,6206156422143611220,11036502060267868690,2406371581804677048,1008246525686998545,3310521188155265513,17946280477944320331,3869793138434515425,16078513703678450435,1971180317026387378,16094585107290761755,12190674038130700306,827305494138784523,1276404217318781663,13033789923915804145,1611759462657364407,18068742538176151830,1877422782559320877,12889109833907791377,13904206390241924442,11592038039256871647,16070444751658030418,8277408596146123794,13343593128967540219,13525118832986591967,795906896784200046,10637748106505332306,2547630188367372185,2456170860339471428,2466654478669023640,7000051304649736415,2715857518057440310,6595969810630913522,8601345279559885935,3101585864501523167,16069412685673062155,6063028388541740818,9683058130860271201,1006575265788573849,13069769449492661066,10981652356853536338,16074773230806496649,11592143592379208882,18329895679077793301,797333607788800525,3124343714064899164,4913727476575505258,16078513744045017859,3023525694157651890,17831969599018572571,16072271745882515245,5280813873840578,1737860310577202011,2167300227127056793,10240607591537516021,5971557400521482331,2608765275029561128,1203118756139770132,607589731754514,3685145313220097458,13080750855477662290,2383006452099808017,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w0,w1,w2,w8,w3,w6,w263],[w22,w0,w1,w2,w354,w3,w6],[w22,w0,w1,w85,w3,w6,w263],[w22,w86,w0,w1,w3,w6,w263],[w22,w0,w1,w2,w6,w87,w263],[w88,w22,w0,w1,w2,w6,w263],[w98,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w68,w6,w263],[w69,w0,w1,w2,w3,w6,w263],[w69,w0,w1,w2,w6,w263],[w0,w1,w85,w3,w6,w40,w263],[w0,w1,w85,w2,w26,w3,w6,w263],[w27,w0,w1,w85,w2,w3,w6,w263],[w142,w0,w1,w2,w3,w6,w40,w263],[w142,w0,w1,w2,w3,w6,w263],[w142,w1,w2,w3,w6,w40,w263],[w142,w1,w2,w3,w6,w263],[w222,w0,w1,w2,w3,w6,w40,w263],[w222,w1,w2,w3,w6,w40,w263],[w222,w1,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 692 [17378821285597941851,17407870461541851359,2405399002885462061,13487744981595762961,1351888135035753905,13960718207395044379,6637762356480512965,1234662064529781009,157060627876208427,3103273793143546079,13049638275207312049,14041971923297100064,1309975406529548629,1878215308044591420,8948073481585014078,7197220656388431633,3106944732037735089,1252306436007784726,17671585153876432321,7053123060515397387,122065676388222006,5718315436069030384,9430387734447765095,3311485889779740146,9582005937663585180,11664054384876237494,5921669528141296990,12252995762721517327,17677616859419900447,17364226432986963873,16093062462106724895,11579517889420159682,6849798078979509157,7377400192304525313,14931436012802937377,1007433098819985182,15063764593562161610,2241880978022915856,15195533456877739803,7420559660340415760,2157540476585161398,2261335702524333518,1245295854418354875,17355499730405030687,15063744031590061745,13268412791929042192,5931551608492334627,16078525913027587570,4682829965917119394,1630691326887445215,13083786014145129974,15194901168535707393,3310659057315098096,1946474446269143853,8757373041658957851,13063236210132367513,16078513777090318769,4283974528521698785,6098682483953745471,4268618531183189787,17448584187154194210,2675741885387895297,2485193094067261985,16069388962899050299,12788950897427962066,13390010227787428389,1520811452487955379,8659855091363721247,4268105514739572514,6031817595154010143,12842994086882451739,6710147232231136035,4310558310766141211,16075516524470451376,2498703893152604370,5844496797412630560,16085488019784749602,1584706824503962834,2472847491557925599,1418935292520643413,9582131039]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w0,w70,w1,w2,w3,w6,w40,w263],[w0,w70,w2,w3,w6,w40,w263],[w0,w70,w2,w3,w6,w263],[w13,w0,w2,w3,w6,w40,w263],[w86,w0,w1,w3,w6,w40,w263],[w0,w1,w2,w45,w3,w6,w263],[w0,w1,w2,w3,w6,w435,w40],[w223,w0,w1,w2,w3,w6,w263],[w0,w453,w2,w3,w6,w263],[w0,w1,w2,w71,w3,w6,w263],[w41,w86,w0,w1,w3,w6,w263],[w224,w0,w1,w2,w3,w6,w263],[w0,w1,w225,w2,w3,w6,w263],[w86,w0,w1,w2,w26,w3,w6,w263],[w0,w1,w2,w26,w3,w437,w6,w263],[w226,w0,w1,w2,w26,w3,w6,w263],[w226,w0,w1,w2,w3,w6,w263],[w72,w0,w1,w2,w26,w3,w6,w263],[w0,w1,w2,w26,w3,w31,w6,w263],[w0,w1,w2,w3,w31,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 531 [15194882304238736095,15194900857341301949,17447998438343049733,1306366212691804688,13020552954731803238,3694890137705112356,5428568277232247619,2382160516284031262,2797543659210218323,4319565552199609522,12835841821525550353,3287873173057965555,3665686289947104539,1711208627338879920,4893739274683221936,1274825368610935107,13052145956372423214,2485193088314364401,3301946817380217531,1005140604661715679,2455061190240702888,11628301059409482299,2454856013040459802,12118612339241907639,7939863598308238047,7089055823325049652,17489136177395131573,3687884934684016923,1592692157631738079,1306437590485179435,796557839729006872,1725478037933449042,13052059829793087765,12254335281783915825,6158424381334028385,8867722911949794805,1243911705561739999,1551938750321353302,143197446734259486,12745005586941203167,1282471396856888242,17573854085385413343,12805480053133228813,8757373376807305825,16275827708958980249,3312576608219297662,17717969157865267022,16347811435554500141,1947800116675699992,3310175437514202907,4526608958003080067,1952770995998553140,16941154198084456827,11063763235405734174,8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w0,w1,w26,w3,w31,w6,w263],[w0,w1,w3,w31,w6,w263],[w139,w0,w1,w2,w26,w3,w6,w263],[w139,w0,w1,w26,w3,w6,w263],[w139,w0,w1,w3,w6,w263],[w88,w0,w1,w2,w26,w6,w263],[w438,w0,w1,w2,w26,w3,w6],[w0,w1,w2,w26,w6,w87,w263],[w251,w0,w1,w2,w3,w6,w263],[w251,w1,w2,w3,w6,w263],[w426,w1,w2,w3,w6,w263],[w0,w1,w75,w3,w6,w263],[w76,w0,w1,w2,w3,w6,w263],[w76,w0,w1,w3,w6,w263],[w88,w0,w413,w1,w2,w3,w6,w263],[w88,w94,w0,w1,w2,w3,w6,w263],[w94,w0,w1,w2,w3,w6,w263],[w88,w0,w325,w2,w3,w6,w263],[w88,w0,w326,w1,w2,w3,w6,w263],[w88,w0,w326,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 698 [3665668287821065713,16081815383550271161,16941999433503939298,5701024839530910187,1709030086461546196,16131381431380009695,3665908098359431857,17162639269539475130,17883228227744111597,16050511015172893969,17437425320732990238,13487716499150974509,17792348499202480913,16347911676241219117,1360895289412676376,7939278928632034015,1093804960998086369,3128910349939204577,17489213917365363382,12402333792671113044,15056060294375535020,12448495958826888697,13974969341714968049,2026511813786182367,2459419605890870318,13633204480155656769,1234287212668998179,1566040535203050511,1517141203280727537,16122374231797133585,16347923783637473072,17388928383096582692,17500743103174278701,7039608028139495697,9914560810303097504,8897801625250836315,13195298359070534165,5408246695836528117,16072161993877020507,3399646176678885058,16078513789600249781,16085515636623913457,1918911364816286896,17883550205572240095,13409519821941103149,6031817596883300768,2572183902560067963,12254823357449584608,1234575315004891729,18041388162271656474,17413755283849170853,16112176262539270941,7610902010760769858,17321652422290094687,11527576749569366317,3104681803495224249,11606375659927393830,4914834684907764641,9914782492498444835,3310345158080442805,12255795538967215140,1968549904080249425,5919166565604872629,18248537308092675355,2157518525217968157,4818756991509799531,12257284617986618291,15272311698616626673,2107468278072914655,12691771724515643682,5705485976125639861,17722472820859785393,3613367801859895085,2450239767210320708,16094583179756214656,1958493623160632898,16081424684569768671,2455115260040783346,4818597742701650866,15416738595055215543,17500706869534085343,12835842032736755494,9524535495285257396,1306422067553051195,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w0,w326,w2,w3,w6,w263],[w0,w1,w2,w372,w3,w6,w263],[w88,w27,w0,w1,w2,w6,w263],[w454,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w77,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 557) (nx := stop_x_6) (decHints stop_P 143 [4842291965141582307,1289354552338420707,13816764038662893858,2473957526368169463,9914764903198040593,1518006773447057170,4905441587538177522,4539909578044180,788659311488833921,4844945408537942811,7066641660047397187,1205159430161]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)))) ++ (((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ stop_d_7_12)) ++ ((stop_d_7_13 ++ stop_d_7_14) ++ (stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17)))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 stop_l_7_12)) (LevelN_append (LevelN_append stop_l_7_13 stop_l_7_14) (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17)))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 345 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w150,w0,w1,w2,w3,w6,w263],[w164,w0,w1,w2,w3,w6,w263],[w99,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w18,w3,w6,w263],[w29,w0,w1,w2,w3,w6,w263],[w100,w0,w1,w2,w3,w6,w263],[w36,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w3,w378,w6,w263],[w295,w0,w1,w2,w3,w6,w263],[w43,w0,w1,w2,w3,w6,w263],[w91,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w3,w6,w109,w263],[w110,w0,w1,w2,w3,w6,w263],[w101,w0,w1,w2,w3,w6,w263],[w228,w0,w1,w2,w3,w6],[w0,w78,w1,w2,w3,w6,w263],[w79,w0,w1,w2,w3,w6,w263],[w0,w80,w1,w2,w3,w6,w263],[w0,w82,w1,w2,w3,w6,w263],[w0,w82,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 345) (nx := stop_x_7) (decHints stop_P 1617 [3112896841351705060,17524564927639827251,9481083488685994981,4818854851433739236,18018659053409813358,5428232074567229265,5473551745378299678,3688570360526136414,3681397868380500779,4148346406609028083,5457802977582285625,4914241046347383359,17879134335236529731,5432173683897741201,5432455227610967838,17578403326308592478,2039811775284267,7092935265998779062,17898553220112250155,63811121583843781,17316485658488538544,11172863735619345193,1098613597460709120,1098605973589743439,6225930399108525887,11469380033004135327,6612969114348156244,10367333887591707995,16170727380060487728,12804492071591939570,122355520935997874,14919845023523538847,10438360839152857088,8896570499115555072,13491725359619275707,13593076181241387,8866210027540902320,17510522884629529055,8025447511107518493,2164080320106561976,12716764237857303339,1005939795055106821,779312997497372811,15014168207483918703,13506043679468745402,12807676448310882738,1287884112840218066,15408423691722536880,12682985390884128181,18419474039183187458,5845091778330362086,13249832546189545952,49264709412531714,7112967589573342750,8133425245233196843,14343390574902971900,5337292314480009397,2022643152461956116,12790105232583249707,14119148706719662082,602235024179275761,3952744397298462,17705249928976129883,1508717629941280874,87802669618435312,12760087616968716623,17371931827644365552,12614964108011199370,1562943705480605465,15783144173158273103,2165016658053017664,14037476495305227,8920213037302013742,8869854823763656111,11581582176680607920,16168800003825016304,16121479948242312321,16071952593392103808,12515585037826722480,3101585581098863371,839976164537376768,13378264818489876235,49733638324084864,1058164517447076638,1083132206195274319,17330132493341231624,13262828288351526784,13704980383441488800,8873483588477852663,11581573918375328267,16166555910508618319,1449578538683351089,17294010645452337152,10511458833467974685,13763207035690682633,12731990622991678978,16121606963050364688,1203272245213787520,8644010051556719371,12899467401246847199,14552737605345997493,4746577359211807199,2180795157819580,12817393838139426940,2158825655996810229,6596629973799645250,612345083664009087,2090180933300838220,17424459582601494992,9204225688910217367,18212512897579687419,2734071436251266053,8970128449211200351,10367440256126176332,3476803230169581040,2472851537213276224,6031786778189376261,315778644852572383,16070955490891336494,993043871149264048,12745037367585902601,2613602773107602189,2158679080466038532,800584252077503110,2971111315706155186,6557528787274204089,14941791214770845104,16937457710907996929,213903462777090128,17391498440621338847,6580802844932564509,2572183599540408865,3238616104897098208,2162134499429581775,17542047343567822603,11033271190411036445,3315387295846629520,2160531614755325359,2950385628615794775,14946596630321493199,2157764968393444599,16989371201488539639,15892570375268112789,993286219353591240,16857069003686805551,612379533381757680,702733089069007311,13879158298777612444,14770627577132300537,14972249937135860063,230538030376511742,16443769230389949187,3571881435585000241,3715996578542116659,4849887646064392499,2182933372486202974,6794622448023409119,3688980481836254003,16083258694413693915,11033318336270382993,71498141492851603,12876269303916651572,2157757148345512625,3883430790639352729,4616154563658919987,3112897265144116443,16083265291482772548,15807151152727014801,2157517838727001156,5412783476175737321,3667113390284944222,729006116201041888,16086211198075450163,12914416705207550369,4918850273717472712,17600986824023686723,7646544336778792840,13376218152568332767,2160498428258152936,17510054624946675658,17364455436330659956,13308327083000721579,17580397028836242184,10030717153318210333,17560061798373700491,16098994234054363933,12330289048254805937,16126015857588379275,103955038076337]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w83,w0,w1,w2,w3,w6,w263],[w56,w0,w2,w3,w6,w263],[w0,w1,w33,w2,w3,w6,w263],[w0,w1,w2,w3,w21,w6,w263],[w84,w0,w1,w2,w3,w6,w263],[w22,w0,w1,w2,w3,w6,w263],[w0,w1,w85,w2,w3,w6,w263],[w0,w1,w2,w3,w6,w40,w263],[w41,w0,w1,w2,w3,w6,w263],[w86,w0,w1,w2,w3,w6,w263],[w0,w1,w2,w26,w3,w6,w263],[w0,w1,w2,w3,w6,w87,w263],[w88,w0,w1,w2,w3,w6,w263],[w27,w0,w1,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 345) (nx := stop_x_7) (decHints stop_P 1452 [3690898030115095347,4445953517781234143,4121695550839845851,4858891484908111929,2182928763624943982,2182200608969921057,17617812338023987279,5042201153428905914,17431661262078013583,16090268501454826525,2159407711683212737,12402334934994378636,13673456011442897375,3126412788454585833,16336252309517545515,1272250449488422128,17298045744139793039,7145890804241791757,10366454961464401252,3178975989795069432,795850499533373071,13969905142222156465,10380663057007324015,12757396690042366870,69274858778864482,10307333203214340790,17858973946935705854,12082888605024594801,12734502085235630266,5547979402815192832,17420168743799356431,9055062632741809088,17982670854752492299,4331890947567471389,11579511895485504527,17416176982191709707,15182114632327970077,17343566734491235026,838473002851654941,15122818218404732683,1119868920879844263,432539863195243228,5062643958334742283,13117591133024082699,12474395972254949200,9273115495806209926,13151058602426503132,17679864450247254706,16082621518260965212,11580490916707234496,2257810972512035322,17514271350046072306,6200096638445336097,3126359493519856095,6885901642789181963,75666051965211407,5624769354089222623,12876088251107106625,16073876893239205650,1004804179599758049,14433506797247305996,17490045679065584125,13785257580636609382,16073757316520603824,13897857885111962225,1089324772282774976,1085766761691680958,2165980853922700798,16275774905307237163,2025595560428417301,1792959420336902492,1279515862180677057,194418064087832095,17738319250422095659,14408352090046639959,17569625573648944981,7145893003039554573,16140312954459127140,6319077399040349376,15263773494976839637,2157418709275847535,16122356644250171054,12959219806810889441,12877722638414866834,16275775226201975650,2157987546229189485,4412703000596796910,1224186710818156831,5700179689109385487,9003308628949053787,17506018551305138655,356311972700110621,6412878956503364063,1950329058367585083,2159372525894700821,17428785550987305611,3621632001438768951,12952105460086817039,2158698795212280051,17666264411425952189,17670807307804341529,2356173282573689329,3395454295176569311,17428714107447225131,7505705210481925261,3958415525660338987,16083113707139412767,13117598913264316401,13289875295474736912,3599254908282050195,17396844468105864495,6885144204340740058,13111879430139796731,8939068150241767926,16082902017517428209,3126376905590569153,5958872953304437215,2455225113017245483,1955602632734227217,1954612768597367967,17433890812781982803,17657236499451731739,13660983111082913837,6210412196469733465,4746648302814305051,2161673334634644983,1107821465534578120,18234929553683206589,16127660035493829149,2158861376538266049,5959790756783004445,14248633868846059935,13672361650408140287,1112668587318181116,1944551983580934903,17726976295899708145,1251737572502237229,14757430633445137905,16100637575207778575,206962238461901201,11664073855666831672,12402340592942259706,3310903774906468623,207077819396841360,3314089533327289852,16073541344577843696,14756342422379241185,1783670648597483772,17949546082996390667,3310341286733733776,17423319410804650273,18027894953712619408,12227015133428465570,16072112258974421178,12732241575496692498,10346472540165049088,6980469531224269046,11664070840176750425,13555265533809204731,11744739403464694539,17730496882169299124,2474694868594303394,12829389825988307797,17690471323174887248,802224432798479712,1005043379904123057,9273952187136543628,4550933124964389596,16114211451070131708,2615486233688877842,1359873863274540532,3323078191244192559,12732398457312973493,2262205847592818720,80492425906176500,17367038982641856277,5619644411808784949,2158384605051281229,18204076431642662313,14829260607355804445,6183969002031631693,14795685224613027313,2512739283429830129,838317296531361041,11825812852507216385,838552297074776852,9984745017065542321,18311603096846965393,1918862159663964003,656955102635040191,16110214523341828623,17413764029752669585,16132440454353377821,2170489769431334337,17955705556557492650,797331795244879648,2373840081477771999,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 34 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[w0,w1,w2,w3,w6,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 34) (nx := stop_x_8) (decHints stop_P 54 [3401623305817705263,7058582767091520240,17508274569604300079,12972325113891713513,2590717624403980109,10518191503996569929,17431572637913641775,26623846546423666]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 13524783573654245120
def wit : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [14, 4]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [11, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 8) (p1 := 12) (p2 := 28) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127179__k12

theorem PEqualNP.Outside.V_meta_127179__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13524783573654245120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13524783573654245120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127179__k12.upper, PEqualNP.Outside.V_meta_127179__k12.lower⟩
