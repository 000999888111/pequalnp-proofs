import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127032__k12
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
def w3 : Nat := 3674993371882992384
def w4 : Nat := 18374966859414961920
def w5 : Nat := 18446462603027742720
def w6 : Nat := 12249977906276641280
def w7 : Nat := 13889313184910721216
def w8 : Nat := 18446742978492890880
def w9 : Nat := 6124988953138320640
def w10 : Nat := 5787213827046133840
def w11 : Nat := 14699973487531969536
def w12 : Nat := 3746767223218188528
def w13 : Nat := 4919131752989213764
def w14 : Nat := 9869789184413698296
def w15 : Nat := 18229723555195321596
def w16 : Nat := 9838263505978427528
def w17 : Nat := 18162168529976884236
def w18 : Nat := 868082074056920076
def w19 : Nat := 18446726485818470400
def w20 : Nat := 17312101129311547456
def w21 : Nat := 3526372316402430192
def w22 : Nat := 3746713415867891712
def w23 : Nat := 4968672104816067828
def w24 : Nat := 18446727516610621680
def w25 : Nat := 18085043209519168250
def w26 : Nat := 14703351238792891404
def w27 : Nat := 18158790778715962368
def w28 : Nat := 8102099357864587376
def w29 : Nat := 8574984534393648896
def w30 : Nat := 10127624197330734220
def w31 : Nat := 17940362863843014904
def w32 : Nat := 8391460049216894068
def w33 : Nat := 67555025218437360
def w34 : Nat := 264913582878960
def w35 : Nat := 278159262022908
def w36 : Nat := 18446475848706886668
def w37 : Nat := 17294086455919964160
def w38 : Nat := 18446686903399861248
def w39 : Nat := 18446687779573189836
def w40 : Nat := 922126094231669964
def w41 : Nat := 14757183328101338124
def w42 : Nat := 14757448241684217084
def w43 : Nat := 18446537661876225092
def w44 : Nat := 14719114078010526788
def w45 : Nat := 17316604797659443280
def w46 : Nat := 18394107449893519172
def w47 : Nat := 13474975696904305408
def w48 : Nat := 18226345803934399728
def w49 : Nat := 280375465148160
def w50 : Nat := 8594125124872206148
def w51 : Nat := 14757394382794312704
def w52 : Nat := 18014673391583296000
def w53 : Nat := 6076574518398440532
def w54 : Nat := 18446739679958006784
def w55 : Nat := 287948901242044416
def w56 : Nat := 278107722415344
def w57 : Nat := 18446516410378039536
def w58 : Nat := 18446740710750158064
def w59 : Nat := 53807350296816
def w60 : Nat := 6148895926524396612
def w61 : Nat := 14700027294882266352
def w62 : Nat := 13522827173100698538
def w63 : Nat := 18374950366740541440
def w64 : Nat := 9856278179370010824
def w65 : Nat := 4955161099772380356
def w66 : Nat := 9802234159195260936
def w67 : Nat := 4901117079597630468
def w68 : Nat := 12250065867206883840
def w69 : Nat := 4919149413894739028
def w70 : Nat := 14700026264090115072
def w71 : Nat := 18422818335611355050
def w72 : Nat := 18413248040372076424
def w73 : Nat := 57421771435671756
def w74 : Nat := 225176545447116
def w75 : Nat := 17216961135462248174
def w76 : Nat := 17149969068787297792
def w77 : Nat := 262705969688302
def w78 : Nat := 15924971278159633664
def w79 : Nat := 47851476196393130
def w80 : Nat := 187647121205930
def w81 : Nat := 70369817935872250
def w82 : Nat := 275951648832250
def w83 : Nat := 17654379923751630080
def w84 : Nat := 15914838024376868060
def w85 : Nat := 18446550907555369040
def w86 : Nat := 4957412933946328268
def w87 : Nat := 14738254668489084040
def w88 : Nat := 14766965554206919918
def w89 : Nat := 17364456273855836410
def w90 : Nat := 9857404096456984780
def w91 : Nat := 18446556061516125440
def w92 : Nat := 14757245141270676548
def w93 : Nat := 18374779942438196480
def w94 : Nat := 12153149036796881064
def w95 : Nat := 70932776479359228
def w96 : Nat := 17510262536618963712
def w97 : Nat := 13455272147882261178
def w98 : Nat := 9982943851654580874
def w99 : Nat := 18446515585744318512
def w100 : Nat := 224300372118528
def w101 : Nat := 12288259087233755784
def w102 : Nat := 6144129543616877892
def w103 : Nat := 17348130476094714048
def w104 : Nat := 1084258154755919628
def w105 : Nat := 9847833801217706154
def w106 : Nat := 18446518678120772352
def w107 : Nat := 12297791853048793224
def w108 : Nat := 18374910784321932288
def w109 : Nat := 18374742559042843392
def w110 : Nat := 12320347724212513530
def w111 : Nat := 12252792698994076170
def w112 : Nat := 14770906264011328764
def w113 : Nat := 71777149870080240
def w114 : Nat := 12297917687000660730
def w115 : Nat := 2459565876494606882
def w116 : Nat := 11574427654092267680
def w117 : Nat := 723401728380766730
def w118 : Nat := 18446650250148948650
def w119 : Nat := 3472328296227680304
def w120 : Nat := 18432388630850633676
def w121 : Nat := 18442521884633399280
def w122 : Nat := 1080880403494997760
def w123 : Nat := 17578393774649966592
def w124 : Nat := 13892690884632035520
def w125 : Nat := 14469151637069676736
def w126 : Nat := 18378344610675883788
def w127 : Nat := 18432387754677305088
def w128 : Nat := 12610271374108307200
def w129 : Nat := 18082228416801733360
def w130 : Nat := 5832250510525092080
def w131 : Nat := 18446649520004508160
def w132 : Nat := 6196671613727866880
def w133 : Nat := 6172840429334713770
def w134 : Nat := 18429010879589711808
def w135 : Nat := 4539697694678990592
def w136 : Nat := 14757170082422194176
def w137 : Nat := 6192543978356758000
def w138 : Nat := 12317532931495078640
def w139 : Nat := 13892690936171643084
def w140 : Nat := 18446479095702163200
def w141 : Nat := 17365598692207165440
def w142 : Nat := 18442520853841248000
def w143 : Nat := 1081144286285725440
def w144 : Nat := 14757382013288497344
def w145 : Nat := 6196765072216249600
def w146 : Nat := 14757170958595522764
def w147 : Nat := 17361657973812822000
def w148 : Nat := 17361377598347673840
def w149 : Nat := 12321754025354570240
def w150 : Nat := 17365863605790044400
def w151 : Nat := 17294087486712115440
def w152 : Nat := 18085032171453214960
def w153 : Nat := 5787390436101386480
def w154 : Nat := 18374873400926579200
def w155 : Nat := 12250071364765024000
def w156 : Nat := 14469160484702308556
def w157 : Nat := 18446468100585882880
def w158 : Nat := 18086174632754216960
def w159 : Nat := 14757320492176935116
def w160 : Nat := 17361646978696541680
def w161 : Nat := 17361553520208158960
def w162 : Nat := 18086439546337095920
def w163 : Nat := 5764872437959291120
def w164 : Nat := 3675217672255110912
def w165 : Nat := 6143003626529903936
def w166 : Nat := 6126114870225294596
def w167 : Nat := 12587190073825341102
def w168 : Nat := 6148914326164296960
def w169 : Nat := 868349255382531852
def w170 : Nat := 6144129251559101696
def w171 : Nat := 1148435428713435120
def w172 : Nat := 6147506951280416000
def w173 : Nat := 12321755099096394490
def w174 : Nat := 72056494543077120
def w175 : Nat := 71776119077928960
def w176 : Nat := 18420003542893920160
def w177 : Nat := 6845575888801652480
def w178 : Nat := 18377781652132396810
def w179 : Nat := 18397485201154441040
def w180 : Nat := 6148820867675914240
def w181 : Nat := 17207390840222969548
def w182 : Nat := 17361376567555522560
def w183 : Nat := 1085086035472220160
def w184 : Nat := 18374686483949813760
def w185 : Nat := 12297641735351828480
def w186 : Nat := 4899991162510656512
def w187 : Nat := 5764695485306654720
def w188 : Nat := 17721934948970067440
def w189 : Nat := 360293467831665920
def w190 : Nat := 11596945995831746800
def w191 : Nat := 6124895494649937920
def w192 : Nat := 93458488382720
def w193 : Nat := 12321567108377804800
def w194 : Nat := 18422817605466914560
def w195 : Nat := 6125175870115086080
def w196 : Nat := 71776849222369450
def w197 : Nat := 18374967589559402410
def w198 : Nat := 18398892232440938240
def w199 : Nat := 16927600444109941482
def w200 : Nat := 17197820544983690922
def w201 : Nat := 12316969972951591662
def w202 : Nat := 12259548201515919906
def w203 : Nat := 17216886076613765802
def w204 : Nat := 18062524867779689130
def w205 : Nat := 12295014589755599520
def w206 : Nat := 6147507294877799760
def w207 : Nat := 12658122850304700330
def w208 : Nat := 18084954904991541930
def w209 : Nat := 6148909172203540560
def w210 : Nat := 18422724877122972330
def w211 : Nat := 12297828652328593920
def w212 : Nat := 12297922840961417130
def w213 : Nat := 12321754755499010730
def w214 : Nat := 12249978636421081770
def w215 : Nat := 18375583685438287872
def w216 : Nat := 8358808453694649344
def w217 : Nat := 32651595522244724
def w218 : Nat := 13310591802206107832
def w219 : Nat := 14974187289516638208
def w220 : Nat := 18446665703441283256
def w221 : Nat := 5136073901235175424
def w222 : Nat := 18446612720724707464
def w223 : Nat := 8608349214746279936
def w224 : Nat := 13513256877861419912
def w225 : Nat := 8608424273594762308
def w226 : Nat := 13527556026583976072
def w227 : Nat := 18446463633819894000
def w228 : Nat := 18378908608601456640
def w229 : Nat := 18413117198488340616
def w230 : Nat := 18442505391958978800
def w231 : Nat := 67818908009165040
def w232 : Nat := 17361640450346250240
def w233 : Nat := 1085102528146640640
def w234 : Nat := 12731870419501494448
def w235 : Nat := 17651002172490708212
def w236 : Nat := 17582321230185296896
def w237 : Nat := 68680942305411316
def w238 : Nat := 18446656872988520624
def w239 : Nat := 5714786453487026176
def w240 : Nat := 3689292520605548544
def w241 : Nat := 3689345503322124336
def w242 : Nat := 18393901841219077188
def w243 : Nat := 3689348595698578176
def w244 : Nat := 18446463685359501564
def w245 : Nat := 18229722472863562752
def w246 : Nat := 71776325236359216
def w247 : Nat := 14974414888423640832
def w248 : Nat := 18229723349036891340
def w249 : Nat := 14974415764596969420
def w250 : Nat := 13527405908887011328
def w251 : Nat := 18446639212082995360
def w252 : Nat := 6872211557990727680
def w253 : Nat := 17365019232399323388
def w254 : Nat := 17307597460963651632
def w255 : Nat := 18446463479201071308
def w256 : Nat := 18389041707765399552
def w257 : Nat := 18229710309516177648
def w258 : Nat := 3472540227093983472
def w259 : Nat := 17361654726817545468
def w260 : Nat := 17361429550272098352
def w261 : Nat := 18374967735588290508
def w262 : Nat := 13527593556008217258
def w263 : Nat := 9838301035402668714
def w264 : Nat := 18216212550151634124
def w265 : Nat := 14973571339666640844
def w266 : Nat := 18229670572478745804
def w267 : Nat := 14974412466062085324
def w268 : Nat := 48038393173158570
def w269 : Nat := 18432332555757604044
def w270 : Nat := 6149046044221361356
def w271 : Nat := 6149101243141062400
def w272 : Nat := 16927607066949513456
def w273 : Nat := 6149085781258793200
def w274 : Nat := 12297922110816976640
def w275 : Nat := 16927567329912081612
def w276 : Nat := 3689572896070696704
def w277 : Nat := 13889366167627297008
def w278 : Nat := 17361656943020670720
def w279 : Nat := 13889326430589865164
def w280 : Nat := 17216698429492559872
def w281 : Nat := 18084767257870336000
def w282 : Nat := 12659337080509235200
def w283 : Nat := 17216923606038006988
def w284 : Nat := 4919281870686178508
def w285 : Nat := 6149008514797120170
def w286 : Nat := 16927554084232937664
def w287 : Nat := 18446674533894045888
def w288 : Nat := 4557361348983324672
def w289 : Nat := 12297866911897275596
def w290 : Nat := 17578658688232845552
def w291 : Nat := 12297906648934707440
def w292 : Nat := 17433980550169882864
def w293 : Nat := 16204216376634700016
def w294 : Nat := 14829734327999122636
def w295 : Nat := 14468038982841715916
def w296 : Nat := 15408433634571829440
def w297 : Nat := 1519120449661108224
def w298 : Nat := 18229445395933298688
def w299 : Nat := 16927342153366634496
def w300 : Nat := 15408221703705526272
def w301 : Nat := 6148891511298015296
def w302 : Nat := 12297783022596030592
def w303 : Nat := 3038240899322216448
def w304 : Nat := 12297922102227042046
def w305 : Nat := 18229446478265057532
def w306 : Nat := 3689517697150995660
def w307 : Nat := 12297904441321516782
def w308 : Nat := 1085350949055099120
def w309 : Nat := 18446500132451983906
def w310 : Nat := 15986934255957377024
def w311 : Nat := 18446473641093696010
def w312 : Nat := 17723071912712929280
def w313 : Nat := 4919056694140731392
def w314 : Nat := 15987159432502824140
def w315 : Nat := 1229764173535182848
def w316 : Nat := 9838338564826909900
def w317 : Nat := 5787125522518507520
def w318 : Nat := 17723336826295808240
def w319 : Nat := 361695345157406720
def w320 : Nat := 11574515958619894000
def w321 : Nat := 3038287259199220266
def w322 : Nat := 12297679264776069666
def w323 : Nat := 12297818344407081120
def w324 : Nat := 12297652773417781770
def w325 : Nat := 12659524727630441130
def w326 : Nat := 206411833313416
def w327 : Nat := 18374966855136706560
def w328 : Nat := 281470681795788
def w329 : Nat := 18394107446756131908
def w330 : Nat := 71777214277877760
def w331 : Nat := 6148895929387699404
def w332 : Nat := 1085273682593426090
def w333 : Nat := 12297829379609722880
def w334 : Nat := 6148821162596993160
def w335 : Nat := 18446744069414584320
def w336 : Nat := 3689348813882916864
def w337 : Nat := 13527612319861344392
def w338 : Nat := 18446744072850558156
def w339 : Nat := 13527612317570695168
def w340 : Nat := 4971768376792990788
def w341 : Nat := 17361564214676728490
def w342 : Nat := 4919131755279862988
def w343 : Nat := 6148820870539182080
def w344 : Nat := 6196672711796654080
def w345 : Nat := 1085348741441899724
def w346 : Nat := 18446650250148904960
def w347 : Nat := 17361451626404039884
def w348 : Nat := 17361601744100969676
def w349 : Nat := 1085311212017667276
def w350 : Nat := 4991470824345029836
def w351 : Nat := 9857404096452528264
def w352 : Nat := 188012193426090
def w353 : Nat := 18446613012782483592
def w354 : Nat := 1085236153169184904
def w355 : Nat := 71777217713851596
def w356 : Nat := 18374967731310087372
def w357 : Nat := 281470681743360
def w358 : Nat := 12297829379609757832
def w359 : Nat := 71777214277930188
def w360 : Nat := 18446518892869189632
def w361 : Nat := 1085367506153963520
def w362 : Nat := 18446742978492825600
def w363 : Nat := 57421774858276044
def w364 : Nat := 1095216712908
def w365 : Nat := 18374967950353419468
def w366 : Nat := 71776123356119040
def w367 : Nat := 1085102528146636800
def w368 : Nat := 71777218572779520
def w369 : Nat := 18446463479201123532
def w370 : Nat := 281251638476748
def w371 : Nat := 8608480565726806016
def w372 : Nat := 9838394858963241096
def w373 : Nat := 13474975693766918144
def w374 : Nat := 52636623803777024
def w375 : Nat := 4919338164822492228
def w376 : Nat := 18446744073709486080
def w377 : Nat := 18446650245854003200
def w378 : Nat := 17361652519204354810
def w379 : Nat := 12297848144321839104
def w380 : Nat := 17216961134889585868
def w381 : Nat := 1085097073538170880
def w382 : Nat := 262705969679564
def w383 : Nat := 16204214168482532556
def w384 : Nat := 18446537661876260044
def w385 : Nat := 18085043209350738160
def w386 : Nat := 12297641735351863432
def w387 : Nat := 17361447211177656512
def w388 : Nat := 1085090450698603532
def w389 : Nat := 5714861514491415756
def w390 : Nat := 18446725308997422284
def w391 : Nat := 75058848517324
def w392 : Nat := 12297904438458240204
def w393 : Nat := 71777214294589440
def w394 : Nat := 71777214291247308
def w395 : Nat := 11574438692158220970
def w396 : Nat := 16927604858628918476
def w397 : Nat := 71777214278860800
def w398 : Nat := 12321755120565660330
def w399 : Nat := 12249977906287782570
def w400 : Nat := 1085086099896729600
def w401 : Nat := 18374966856562791680
def w402 : Nat := 18446462603027786410
def w403 : Nat := 2863311530
def w404 : Nat := 71777217141189290
def w405 : Nat := 18374966859426103210
def w406 : Nat := 150117696964744
def w407 : Nat := 12249996597974317824
def w408 : Nat := 71776999529499852
def w409 : Nat := 12297829381900372104
def w410 : Nat := 18446744069414636748
def w411 : Nat := 71777214277877964
def w412 : Nat := 18374966855136758784
def w413 : Nat := 723540808011778184
def w414 : Nat := 281470681808640
def w415 : Nat := 72001514649996492
def w416 : Nat := 18446463698244403200
def w417 : Nat := 47851479048563370
def w418 : Nat := 71776338104549376
def w419 : Nat := 876173380812
def w420 : Nat := 18446650250148939912
def w421 : Nat := 1085097073538172936
def w422 : Nat := 6148820868248567808
def w423 : Nat := 17361658037428866252
def w424 : Nat := 18442521884381737200
def w425 : Nat := 17361658038237330684
def w426 : Nat := 17361376567555534896
def w427 : Nat := 18446518897164091392
def w428 : Nat := 71776342399451136
def w429 : Nat := 4557417642311221248
def w430 : Nat := 12249978633568955050
def w431 : Nat := 12659524724682915840
def w432 : Nat := 4557417642058579968
def w433 : Nat := 12286007287419546248
def w434 : Nat := 12297829381765630088
def w435 : Nat := 18446744072648445132
def w436 : Nat := 71777214290460876
def w437 : Nat := 18432388629994982604
def w438 : Nat := 18389322297992282112
def w439 : Nat := 281251638463692
def w440 : Nat := 17361658025352428796
def w441 : Nat := 17361376773713965104
def w442 : Nat := 18446462817776173056
def w443 : Nat := 1095216660480
def w444 : Nat := 1085094865924982792
def w445 : Nat := 10344636989198796936
def w446 : Nat := 18446612718720419976
def w447 : Nat := 17361658038237327600
def w448 : Nat := 18446744070559908932
def w449 : Nat := 6149102336926023680
def w450 : Nat := 18446537658726630468
def w451 : Nat := 6196766165990113280
def w452 : Nat := 18422818331321958400
def w453 : Nat := 18446743708637265920
def w454 : Nat := 6144317044709195724
def w455 : Nat := 6148820870539225770
def w456 : Nat := 1085097073538173450
def w457 : Nat := 12297829382472990720
def w458 : Nat := 12297641735351872170
def w459 : Nat := 187647121162240
def w460 : Nat := 18446556422293422080
def w461 : Nat := 6148914689804861440
def w462 : Nat := 18432201129758315844
def w463 : Nat := 12297923203170304000
def w464 : Nat := 12250071361912832000
def w465 : Nat := 47851841257472000
def w466 : Nat := 18398892229588746240
def w467 : Nat := 6196672708933386240
def w468 : Nat := 18446744073692839680
def w469 : Nat := 12659524724935557120
def w470 : Nat := 11574438689463336960
def w471 : Nat := 18446744069667225600
def w472 : Nat := 17361658034195005440
def w473 : Nat := 18374686483966525440
def w474 : Nat := 14757395257822316680
def w475 : Nat := 3689348814455579170
def w476 : Nat := 71777214289019050
def w477 : Nat := 281470681787050
def w478 : Nat := 1085086035472222730
def w479 : Nat := 1085086038167104170
def w480 : Nat := 18446742975629579520
def w481 : Nat := 281473545054890
def w482 : Nat := 18446556426588323840
def w483 : Nat := 17348147020308742092
def w484 : Nat := 17361658025352429564
def w485 : Nat := 3689573990428311552
def w486 : Nat := 18432387753821601792
def w487 : Nat := 18422818334185269930
def w488 : Nat := 18374967731310034944
def w489 : Nat := 72001514649944064
def w490 : Nat := 18446742974197923840
def w491 : Nat := 4278255360
def w492 : Nat := 6148914690950186052
def w493 : Nat := 18374966855992357632
def w494 : Nat := 18446462603027795148
def w495 : Nat := 1085086035472223244
def w496 : Nat := 1085086038706080972
def w497 : Nat := 18446612720724716202
def w498 : Nat := 9838263506551089834
def w499 : Nat := 9982941644041390216
def w500 : Nat := 4991470822020695108
def w501 : Nat := 18429010931129319372
def w502 : Nat := 768427416743444650
def w503 : Nat := 17294102948594384640
def w504 : Nat := 1152641124846796800
def w505 : Nat := 12297829379778150400
def w506 : Nat := 18374966855388364800
def w507 : Nat := 723390693009697450
def w508 : Nat := 17361658038221602560
def w509 : Nat := 12297829379620864170
def w510 : Nat := 1152641125099438080
def w511 : Nat := 57646071807790284
def w512 : Nat := 18446743854666206412
def w513 : Nat := 12321754756925074090
def w514 : Nat := 14699974360282746060
def w515 : Nat := 225179981368524
def w516 : Nat := 57646071794420940
def w517 : Nat := 9838338564826892424
def w518 : Nat := 14757170082422246604
def w519 : Nat := 18446462598732840960
def w520 : Nat := 281105609588650
def w521 : Nat := 4294901760
def w522 : Nat := 18446744070846218240
def w523 : Nat := 18446744072277895850
def w524 : Nat := 1085099281151364108
def w525 : Nat := 14757395255531667456
def w526 : Nat := 3435973836
def w527 : Nat := 18379188984066604800
def w528 : Nat := 72057589742960640
def w529 : Nat := 187649984473770
def w530 : Nat := 18446687778714209484
def w531 : Nat := 1085102592571146240
def w532 : Nat := 12297829383904668330
def w533 : Nat := 12297829379609766570
def w534 : Nat := 14757395259826621644
def w535 : Nat := 14757395255531719884
def w536 : Nat := 18374966855136771840
def w537 : Nat := 12297923206033615530

def s0_T : Nat := 8391460049216894068
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 4 2 4 85 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 1391633519499809616
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false),(3689348814741910323,3,[0,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_1
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0,2]],[4,6,8,9,12],[0,1,2,5,7,10,11,13,14])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [16,64,256,512,4096]
def s1_QM : List Nat := [1,2,4,32,128,1024,2048,8192,16384]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 2 2 511 5 9 512 68853957121 35184372088831 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,1,2]]
def s1_d_3 : List (List Nat) := [[w3,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 1 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 1) (nx := s1_x_3) (decHints s1_P 4 [12816]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 18140776105324379072
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[6,7,8,11,12],[2,3,4,5,10])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [64,128,256,2048,4096]
def s2_QM : List Nat := [4,8,16,32,1024]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 5 5 32 1082401 33554431 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 1537190923267814144
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,26,30),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (17361641481138401520,5,[0,1,4,3],false) := mkSlice (w := 4) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceD := [(17361641481138401520,5,[0,1,4,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[8,9,16,22,26,28],[0,1,6,10,11,17,23,25,27,30])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [256,512,65536,4194304,67108864,268435456]
def s3_QM : List Nat := [1,2,64,1024,2048,131072,8388608,33554432,134217728,1073741824]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_5 : List (List Nat) := [[w0,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [2528]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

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

def s5_T : Nat := 18326552424675081812
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[2,4,9],[0,1,3,8])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,16,512]
def s5_QM : List Nat := [1,2,8,256]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 15 3 4 16 273 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 1531036063332521264
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (17361641481138401520,4,[4,3,0,1],true) := mkSlice (w := 4) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (56294136361779,3,[0,3,2],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(23925738098196565,3,[1,2,4],false),(14757395258967641292,5,[0,2,3,4],false),(17361641481138401520,4,[4,3,0,1],true),(868082074056920076,3,[0,3,4],false),(47851476196393130,3,[1,2,4],false),(56294136361779,3,[0,3,2],false)]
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
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,2)]),(1,[(3,0,2)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[4,5,8,14,16,19,21,26,28],[0,3,6,13,15,23,27,29,30])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [16,32,256,16384,65536,524288,2097152,67108864,268435456]
def s6_QM : List Nat := [1,8,64,8192,32768,8388608,134217728,536870912,1073741824]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 8 8 511 9 9 512 (ofL [18049651735527937,4104]) (ofL [1152921504606846975,2097151]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,3,4,5,6,8,9,10,1,2,11,7]]
def s6_d_4 : List (List Nat) := [[w6,w7,w2,w4,w5],[w6,w1,w2,w5,w8],[w9,w7,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 3 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w6,w1,w2,w4,w5],[w9,w1,w2,w4,w5],[w0,w7,w2,w4,w5],[w0,w1,w2,w4,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 3) (nx := s6_x_4) (decHints s6_P 21 [2384472865294013920,4219683]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 4 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[w0,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 4) (nx := s6_x_5) (decHints s6_P 32 [289919247554183649,11539105166592448276,176]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 6138499958182008112
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[4,5,8,12],[0,6,9,13])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,256,4096]
def s7_QM : List Nat := [1,64,512,8192]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 9173972424663793488
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[4,6,8,10,12,13],[0,5,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [16,64,256,1024,4096,8192]
def s8_QM : List Nat := [1,32,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 6 3 8 37449 262143 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 9182979761359585136
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[4,5,6,8,11,13,14],[0,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,32,64,256,2048,8192,16384]
def s9_QM : List Nat := [1,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 3 7 2 4 5461 16383 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 6633903476450548752
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (18374966859414961920,3,[0,2,1],false) := mkSlice (w := 8) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false),(18374966859414961920,3,[0,2,1],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[4,11,14],[0,3,5,6,9,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,2048,16384]
def s10_QM : List Nat := [1,8,32,64,512,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 63 3 6 64 4161 262143 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,3,1]]
def s10_d_3 : List (List Nat) := [[w10,w1,w2,w4],[w0,w11,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 4 [12816]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 18435766382111555544
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[3,4,8,9],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [8,16,256,512]
def s11_QM : List Nat := [1,2,4,32]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 8646757372116562948
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (93823560602965,3,[2,3,1],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (6148914691236517205,4,[2,3,1,4],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (281470681808895,5,[0,2,1,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (280375465148160,3,[0,1,2],false) := mkSlice (w := 8) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(13889313184910721216,3,[0,3,4],false),(11574427654092267680,3,[1,3,4],false),(93823560602965,3,[2,3,1],false),(1080880403494997760,3,[0,1,4],false),(6148914691236517205,4,[2,3,1,4],false),(281470681808895,5,[0,2,1,3],false),(280375465148160,3,[0,1,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_6
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(3,0,2)]),(5,[]),(5,[(0,1,3)]),(6,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,10,12,13,14,16,19,20,21,22,23,24,25,26,29,30],[0,3,4,5,6,7,8,9,11,15,27,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,1024,4096,8192,16384,65536,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,536870912,1073741824]
def s12_QM : List Nat := [1,8,16,32,64,128,256,512,2048,32768,134217728,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 9 9 4095 16 12 4096 (ofL [281543712968705,281543712968705,281543712968705,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,4,3,6,1,2,8,5,12,9,11,13,14,10,17,18],[36,15,19,20,86,16,21,23,26,31,7,94,22,24,25,27],[28,30,32,33,34,35,37,40,41,48,49,50,55,59,61,67],[29,38,42,43,44,45,46,47,51,52,53,56,58,60,62,63],[64,65,66,68,69,74,79,80,88,89,91,95,151,39,54,57],[70,75,76,77,82,83,87,90,93,96,97,100,104,117,71,72],[73,78,81,84,85,92,98,99,101,102,103,105,106,119,120,121],[122,123,124,125,126,131,135,136,139,145,155,107,108,109,110,111],[112,113,114,115,116,118,127,128,129,130,132,133,134,137,138,140],[141,142,143,144,146,147,148,149,150,152,153,154,156,157,158,159],[160,161,162,163]]
def s12_d_2 : List (List Nat) := [[w12,w13,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 1 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w14,w15,w4,w5],[w16,w17,w4,w5],[w18,w16,w4,w19],[w13,w11,w20,w5],[w21,w22,w13,w4],[w13,w11,w2,w19],[w23,w11,w2,w5],[w12,w13,w4,w5],[w13,w11,w24,w8],[w6,w1,w25,w19],[w0,w26,w27,w5],[w18,w0,w11,w19],[w12,w0,w1,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 1) (nx := s12_x_2) (decHints s12_P 3 [2457]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 13 = s12_d_3.length := rfl
def s12_d_4_0 : List (List Nat) := [[w13,w28,w1,w4,w5],[w13,w29,w2,w4,w5],[w16,w30,w2,w4,w5],[w13,w11,w2,w4,w5],[w29,w1,w31,w4,w5],[w28,w16,w15,w4,w5],[w18,w28,w16,w4,w5],[w28,w16,w30,w4,w5],[w32,w16,w2,w4,w5],[w33,w16,w15,w4,w5],[w34,w16,w15,w4,w5],[w35,w16,w2,w4,w5],[w16,w2,w4,w5,w36],[w18,w16,w37,w4,w5],[w34,w18,w16,w4,w5],[w21,w16,w1,w4,w5],[w16,w1,w2,w4,w38],[w16,w2,w4,w39,w8],[w40,w16,w2,w4,w5],[w16,w1,w2,w4,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_0 : LevelN true s12_T 4 s12_d_4_0 := levelStep_fast (nl := 13) (nx := s12_x_3) (decHints s12_P 11 [2896298314010624]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_1 : List (List Nat) := [[w14,w1,w2,w4,w5],[w16,w26,w2,w4,w5],[w16,w1,w4,w24,w8],[w16,w41,w2,w4,w5],[w34,w16,w42,w4,w5],[w34,w16,w41,w4,w5],[w34,w0,w1,w4,w43],[w13,w44,w2,w4,w5],[w13,w1,w45,w4,w5],[w13,w11,w2,w46,w5],[w13,w1,w20,w4,w5],[w13,w47,w11,w2,w5],[w34,w13,w1,w4,w43],[w21,w13,w1,w4,w5],[w13,w1,w2,w4,w38],[w13,w11,w48,w4,w5],[w21,w13,w11,w4,w5],[w13,w11,w2,w4,w38],[w22,w13,w11,w2,w4],[w13,w11,w37,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_1 : LevelN true s12_T 4 s12_d_4_1 := levelStep_fast (nl := 13) (nx := s12_x_3) (decHints s12_P 8 [1858390558809]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_2 : List (List Nat) := [[w33,w13,w11,w2,w5],[w13,w11,w4,w5,w24],[w34,w13,w11,w4,w5],[w13,w11,w2,w5,w8],[w49,w13,w11,w2,w5],[w13,w50,w2,w4,w5],[w34,w3,w13,w4,w5],[w13,w1,w2,w4,w19],[w23,w1,w2,w4,w5],[w13,w26,w2,w4,w5],[w13,w1,w4,w24,w8],[w13,w51,w2,w4,w5],[w6,w1,w37,w25,w5],[w0,w1,w25,w4,w19],[w34,w0,w1,w52,w5],[w6,w0,w1,w2,w19],[w53,w11,w2,w4,w5],[w34,w53,w1,w4,w5],[w0,w26,w15,w4,w5],[w0,w1,w17,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_2 : LevelN true s12_T 4 s12_d_4_2 := levelStep_fast (nl := 13) (nx := s12_x_3) (decHints s12_P 13 [5421044341172579179,11672007243]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_3 : List (List Nat) := [[w33,w0,w1,w27,w5],[w34,w0,w1,w27,w5],[w0,w1,w2,w4,w54],[w0,w1,w2,w27,w54],[w55,w0,w1,w2,w27],[w18,w0,w11,w37,w5],[w18,w0,w1,w4,w19],[w0,w1,w48,w4,w38],[w22,w0,w1,w48,w4],[w56,w0,w1,w4,w5],[w21,w0,w1,w4,w38],[w21,w22,w0,w1,w4],[w0,w1,w4,w5,w57],[w0,w1,w4,w38,w24],[w34,w0,w1,w4,w38],[w0,w1,w4,w38,w58],[w59,w0,w1,w4,w38],[w0,w1,w2,w4,w38],[w60,w11,w2,w4,w5],[w0,w11,w2,w39,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_3 : LevelN true s12_T 4 s12_d_4_3 := levelStep_fast (nl := 13) (nx := s12_x_3) (decHints s12_P 6 [49587730356]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_4 : List (List Nat) := [[w0,w11,w1,w2,w19],[w12,w0,w1,w4,w5],[w0,w11,w1,w24,w8],[w0,w61,w1,w4,w5],[w34,w62,w1,w4,w5],[w0,w1,w4,w19,w24],[w0,w1,w2,w63,w19],[w64,w1,w2,w4,w5],[w65,w1,w2,w4,w5],[w66,w26,w2,w4,w5],[w67,w26,w2,w4,w5],[w0,w1,w63,w24,w8],[w0,w1,w63,w19,w24],[w34,w68,w0,w1,w5],[w34,w69,w1,w4,w5],[w34,w0,w70,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_4 : LevelN true s12_T 4 s12_d_4_4 := levelStep_fast (nl := 13) (nx := s12_x_3) (decHints s12_P 8 [9776014434208539]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4 : List (List Nat) := ((s12_d_4_0 ++ s12_d_4_1) ++ (s12_d_4_2 ++ (s12_d_4_3 ++ s12_d_4_4)))
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := (LevelN_append (LevelN_append s12_l_4_0 s12_l_4_1) (LevelN_append s12_l_4_2 (LevelN_append s12_l_4_3 s12_l_4_4)))
def s12_x_4 := toC16 s12_d_4
set_option maxHeartbeats 0 in
theorem s12_n_4 : 96 = s12_d_4.length := by decide +kernel
def s12_d_5_0 : List (List Nat) := [[w0,w1,w31,w4,w5],[w28,w0,w1,w4,w5],[w29,w0,w1,w2,w4,w5],[w13,w16,w1,w2,w4,w5],[w13,w16,w2,w4,w5],[w10,w16,w1,w2,w4,w5],[w16,w1,w2,w4,w71,w5],[w9,w16,w1,w2,w4,w5],[w13,w1,w2,w4,w5],[w16,w1,w31,w4,w5],[w28,w16,w1,w2,w4,w5],[w28,w16,w1,w4,w5],[w16,w1,w2,w4,w72,w5],[w29,w16,w1,w2,w4,w5],[w16,w2,w15,w4,w5],[w18,w16,w2,w4,w5],[w16,w11,w1,w2,w4,w5],[w73,w16,w1,w2,w4,w5],[w16,w2,w4,w5,w39],[w74,w16,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_0 : LevelN true s12_T 5 s12_d_5_0 := levelStep_fast (nl := 96) (nx := s12_x_4) (decHints s12_P 117 [6135046528173146369,1230978038532059537,103591661621237035,721983336737714433,6165803558228749083,12703280175143455531,7710368170909564935,6126369027931176988,23046653184]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_1 : List (List Nat) := [[w74,w16,w2,w4,w5],[w16,w1,w37,w2,w4,w5],[w33,w16,w1,w2,w4,w5],[w16,w1,w4,w5,w24],[w34,w16,w1,w2,w4,w5],[w34,w16,w1,w4,w5],[w16,w1,w2,w4,w5,w8],[w49,w16,w1,w2,w4,w5],[w0,w11,w75,w2,w4,w5],[w0,w1,w76,w2,w4,w5],[w77,w0,w1,w2,w4,w5],[w34,w0,w1,w75,w4,w5],[w16,w1,w2,w4,w5],[w0,w1,w78,w2,w4,w5],[w0,w47,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w43],[w13,w6,w1,w2,w4,w5],[w79,w13,w1,w2,w4,w5],[w80,w13,w1,w2,w4,w5],[w13,w0,w11,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_1 : LevelN true s12_T 5 s12_d_5_1 := levelStep_fast (nl := 96) (nx := s12_x_4) (decHints s12_P 70 [6179436493687349333,22605981807280477,5821882715817903595,10285576510593681605,12395319068440203287,4760558337]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_2 : List (List Nat) := [[w3,w13,w0,w2,w4,w5],[w34,w13,w0,w1,w4,w5],[w13,w1,w2,w4,w46,w5],[w13,w47,w1,w2,w4,w5],[w13,w1,w2,w4,w5,w43],[w13,w11,w1,w2,w4,w5],[w13,w11,w2,w4,w5],[w73,w13,w1,w2,w4,w5],[w3,w13,w2,w4,w5],[w74,w13,w1,w2,w4,w5],[w13,w1,w37,w2,w4,w5],[w33,w13,w1,w2,w4,w5],[w13,w1,w4,w5,w24],[w34,w13,w1,w2,w4,w5],[w34,w13,w1,w4,w5],[w13,w1,w2,w4,w5,w8],[w49,w13,w1,w2,w4,w5],[w6,w1,w2,w25,w4,w5],[w0,w1,w37,w25,w4,w5],[w34,w0,w1,w25,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_2 : LevelN true s12_T 5 s12_d_5_2 := levelStep_fast (nl := 96) (nx := s12_x_4) (decHints s12_P 82 [72654653394074305,15085659681077446092,14901526953643859142,9237428811423666399,17312997433682973136,32316845982088208,18361701074950495751,2526305140266422304,9231]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_3 : List (List Nat) := [[w0,w1,w2,w52,w4,w5],[w0,w1,w2,w52,w5],[w81,w0,w1,w2,w5],[w82,w0,w1,w2,w4,w5],[w0,w1,w2,w83,w4,w5],[w0,w84,w2,w4,w5],[w30,w0,w1,w2,w4,w5],[w30,w0,w2,w4,w5],[w0,w1,w2,w4,w5,w85],[w86,w0,w1,w2,w4,w5],[w6,w0,w1,w37,w2,w5],[w33,w6,w0,w1,w2,w5],[w0,w87,w1,w2,w4,w5],[w0,w88,w2,w4,w5],[w0,w44,w1,w2,w4,w5],[w0,w44,w2,w4,w5],[w0,w1,w89,w4,w5],[w0,w1,w45,w4,w5],[w90,w0,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_3 : LevelN true s12_T 5 s12_d_5_3 := levelStep_fast (nl := 96) (nx := s12_x_4) (decHints s12_P 74 [2513043914492014592,10144389037956611,1463937953845879874,2403538676169576964,13552738671090853154,278869]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_4 : List (List Nat) := [[w80,w9,w1,w2,w4,w5],[w34,w9,w0,w1,w4,w5],[w0,w92,w1,w2,w4,w5],[w0,w1,w2,w93,w4,w5],[w94,w1,w2,w4,w5],[w53,w1,w2,w4,w5],[w0,w11,w2,w15,w4,w5],[w33,w0,w1,w15,w4,w5],[w34,w0,w1,w15,w4,w5],[w0,w1,w2,w27,w4,w5],[w0,w1,w2,w27,w5],[w95,w0,w1,w2,w5],[w35,w0,w1,w2,w4,w5],[w0,w1,w2,w96,w4,w5],[w0,w1,w2,w4,w5,w36],[w18,w0,w11,w2,w4,w5],[w18,w0,w1,w37,w4,w5],[w34,w18,w0,w1,w4,w5],[w97,w1,w2,w4,w5],[w98,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_4 : LevelN true s12_T 5 s12_d_5_4 := levelStep_fast (nl := 96) (nx := s12_x_4) (decHints s12_P 77 [436589680454074640,13262904374131126512,10449144153608436,1080868308669102351,568650498383625,9293757424226831154,81066766326435612,5242897]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_5 : List (List Nat) := [[w0,w1,w2,w4,w5,w99],[w0,w11,w1,w48,w4,w5],[w0,w1,w48,w4,w5],[w21,w0,w11,w1,w4,w5],[w21,w0,w1,w4,w5],[w0,w11,w1,w2,w4,w38],[w0,w1,w2,w4,w5,w38],[w0,w1,w2,w4,w38],[w100,w0,w1,w2,w4,w5],[w22,w0,w11,w1,w2,w4],[w0,w11,w2,w4,w5,w39],[w74,w0,w11,w2,w4,w5],[w0,w11,w1,w37,w2,w5],[w33,w0,w11,w1,w2,w5],[w0,w11,w1,w4,w5,w24],[w34,w0,w11,w1,w4,w5],[w0,w11,w1,w2,w5,w8],[w49,w0,w11,w1,w2,w5],[w101,w1,w2,w4,w5],[w102,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_5 : LevelN true s12_T 5 s12_d_5_5 := levelStep_fast (nl := 96) (nx := s12_x_4) (decHints s12_P 78 [3399663699860036914,8282650508184759558,2250409421032641218,10590266807407387129,2288101426181413664,1126181042185375547,13974732449261878286,4527140161970175759,2379308114834947343,512]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_6 : List (List Nat) := [[w0,w1,w103,w4,w5],[w104,w0,w1,w4,w5],[w0,w11,w1,w2,w4,w5],[w62,w1,w2,w4,w5],[w105,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w106],[w74,w3,w0,w2,w4,w5],[w34,w3,w0,w1,w4,w5],[w107,w1,w2,w4,w5],[w60,w1,w2,w4,w5],[w0,w1,w2,w4,w39,w8],[w0,w1,w2,w108,w4,w5],[w0,w1,w2,w109,w4,w5],[w40,w0,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w19],[w0,w1,w2,w4,w19],[w0,w1,w37,w4,w5,w24],[w110,w1,w2,w4,w5],[w111,w1,w2,w4,w5],[w0,w112,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_6 : LevelN true s12_T 5 s12_d_5_6 := levelStep_fast (nl := 96) (nx := s12_x_4) (decHints s12_P 95 [4157394210699485920,5764626219325845505,5769393823266328656,13623348672088446208,17708192358468268553,1108433224291520256,17451661869672309294,6192996100641776865,8928]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_7 : List (List Nat) := [[w0,w26,w1,w2,w4,w5],[w0,w26,w2,w4,w5],[w34,w0,w1,w4,w24],[w0,w1,w2,w63,w4,w5],[w0,w1,w2,w63,w5],[w113,w0,w1,w2,w5],[w0,w1,w4,w24,w8],[w0,w1,w63,w4,w5,w24],[w0,w1,w63,w5,w24],[w113,w0,w1,w5,w24],[w0,w41,w1,w2,w4,w5],[w34,w0,w114,w1,w4,w5],[w34,w0,w1,w42,w4,w5],[w34,w0,w41,w1,w4,w5],[w0,w51,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_7 : LevelN true s12_T 5 s12_d_5_7 := levelStep_fast (nl := 96) (nx := s12_x_4) (decHints s12_P 100 [3437075878718172225,3593928724403332316,2304442231467016742,3308776697240757280,13982607156402130773,3386777290400608048,442021696311947197,3411690997736538670,43663947391439615]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5 : List (List Nat) := (((s12_d_5_0 ++ s12_d_5_1) ++ (s12_d_5_2 ++ s12_d_5_3)) ++ ((s12_d_5_4 ++ s12_d_5_5) ++ (s12_d_5_6 ++ s12_d_5_7)))
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := (LevelN_append (LevelN_append (LevelN_append s12_l_5_0 s12_l_5_1) (LevelN_append s12_l_5_2 s12_l_5_3)) (LevelN_append (LevelN_append s12_l_5_4 s12_l_5_5) (LevelN_append s12_l_5_6 s12_l_5_7)))
def s12_x_5 := toC16 s12_d_5
set_option maxHeartbeats 0 in
theorem s12_n_5 : 155 = s12_d_5.length := by decide +kernel
def s12_d_6_0 : List (List Nat) := [[w16,w0,w1,w2,w4,w5],[w16,w1,w2,w4,w5],[w0,w1,w75,w2,w4,w5],[w115,w0,w1,w2,w4,w5],[w13,w0,w1,w2,w4,w5],[w13,w1,w2,w4,w5],[w116,w0,w1,w2,w4,w5],[w0,w1,w2,w25,w4,w5],[w117,w0,w1,w2,w4,w5],[w10,w0,w1,w2,w4,w5],[w6,w0,w1,w2,w4,w5],[w0,w1,w2,w4,w71,w5],[w79,w0,w1,w2,w4,w5],[w9,w0,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w118],[w80,w0,w1,w2,w4,w5],[w0,w7,w1,w2,w4,w5],[w0,w1,w2,w15,w4,w5],[w18,w0,w1,w2,w4,w5],[w119,w0,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_0 : LevelN true s12_T 6 s12_d_6_0 := levelStep_fast (nl := 155) (nx := s12_x_5) (decHints s12_P 596 [1302299030764732689,12754488268638328122,2185447676125997841,12793454495259668664,198381585829010459,13861336709688307772,14198100060512774918,13551677642117305786,13849165901897061088,9012283465497690396,1154334505915461971,1389874563676110913,5464182738363941048,13886864087419702599,8430033530217824333,4751298638157836768,15019540973199888135,8507107242981404915,3554256279448912145,288512952067227969,9290931327293474575,217069021615329520,17375169941196583983,5782904569066509138,8211785332995146752,1448809437864403985,3391229289560162320,1129580063328702486,16555508272410468631,290252671185667761,135449125476107268,3387014987618785567,2004437542809313561,12821752829736788497,4948106687632457732,6078768017167225876,4635101494326268724,2238025214442423376,17423603536546107920,161571103697998816,12700714044633514754,865835522224029708,17433682586512782304,216224596803695344,16352608592723000623,1365681591676891891,22306965975729136,166406696179158800,2208385073155]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_1 : List (List Nat) := [[w0,w11,w1,w2,w4,w5],[w0,w1,w2,w4,w120,w5],[w73,w0,w1,w2,w4,w5],[w3,w0,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w39],[w74,w0,w1,w2,w4,w5],[w0,w1,w37,w2,w4,w5],[w0,w1,w2,w4,w121,w5],[w33,w0,w1,w2,w4,w5],[w122,w0,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w24],[w0,w1,w4,w5,w24],[w34,w0,w1,w2,w4,w5],[w34,w0,w1,w4,w5],[w0,w1,w2,w4,w5,w8],[w49,w0,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_1 : LevelN true s12_T 6 s12_d_6_1 := levelStep_fast (nl := 155) (nx := s12_x_5) (decHints s12_P 493 [2437326924968378689,5703051383058681634,2520132898993942534,17303394019718675023,4567764099155574563,1203850952080065527,2165474123576004356,2397062205513272911,18280997300060826175,17582442336151929344,17556145015429857524,2513081095348563989,72141181683807216,3675569746784354911,19689865014685232,2518075292803928114,1221985525012193058,1357485518462645055,459088070976001044,6855323204425024498,3332384586597565943,3315298055054426875,1317689103380131874,6901188134667692639,1090151155216941613,2747198131693035308,13549440167067942,90077490644705344,17510892968846155841,69226239711458065,6040453534131973890,434103958284153940,8012817702695338467,1233761134071260913,3467247471229411652,18383449965559222156,8021809371299373587,17518482958857479461,2684410178964312849,4341226447183266293,9508246795139918942,17578429094632346610,4905016145112859187,12908215933192905457,3684845447246340341]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6 : List (List Nat) := (s12_d_6_0 ++ s12_d_6_1)
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := (LevelN_append s12_l_6_0 s12_l_6_1)
def s12_x_6 := toC16 s12_d_6
theorem s12_n_6 : 36 = s12_d_6.length := rfl
def s12_d_7 : List (List Nat) := [[w0,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 36) (nx := s12_x_6) (decHints s12_P 44 [12950864552747639481,14063839151102932916,4021352478099688883,2249226706206563468,16282475359489218]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 1527658982086497728
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (14757395258967641292,5,[0,4,3,2],false) := mkSlice (w := 2) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (4919131752989213764,3,[4,2,3],false) := mkSlice (w := 2) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (1085086035472220160,3,[3,0,1],true) := mkSlice (w := 16) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (264913582878960,3,[0,3,1],false) := mkSlice (w := 4) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (225176545447116,3,[0,3,2],false) := mkSlice (w := 2) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(14757395258967641292,5,[0,4,3,2],false),(4919131752989213764,3,[4,2,3],false),(3472328296227680304,3,[0,3,4],false),(1085086035472220160,3,[3,0,1],true),(264913582878960,3,[0,3,1],false),(225176545447116,3,[0,3,2],false),(217020518514230019,3,[0,3,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2)]),(1,[]),(0,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[6,7,8,10,12,14,16,17,21,26,28],[0,1,2,3,4,5,9,11,13,15,18,19,23,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [64,128,256,1024,4096,16384,65536,131072,2097152,67108864,268435456]
def s13_QM : List Nat := [1,2,4,8,16,32,512,2048,8192,32768,262144,524288,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 8 8 262143 11 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,262143]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[3,1,2,4,5,0,6,11,7,8,12,14,16,13,15,9],[10,17,20,35,36,57,70,22,23,24,25,26,27,31,34,37],[38,58,59,18,19,21,28,29,30,32,33,39,40,41,42,43],[45,46,47,60,61,62,63,64,65,66,67,68,69,71,72,73],[74,75,76,77,78,79,80,82,83,94,95,98,99,100,128,44],[48,50,51,52,53,54,55,56,81,85,87,88,90,91,92,93],[96,97,101,49,84,86,89,102,103,104,105,106,107,108,109,110],[111,116,117,124,132,133,144,145,153,155,162,175,183,112,113,114],[115,118,119,120,121,122,123,125,126,127,129,130,131,134,135,136],[137,138,139,140,141,142,143,146,147,148,149,150,151,152,154,156],[157,158,159,160,161,163,164,165,166,167,168,169,170,171,172,173],[174,176,177,178,179,180,181,182,184,185,186,187,188]]
def s13_d_3 : List (List Nat) := [[w6,w7,w123,w4],[w6,w124,w4,w5],[w9,w125,w4,w5],[w9,w7,w126,w5],[w9,w7,w123,w4],[w9,w7,w127,w5],[w9,w1,w123,w126],[w9,w1,w96,w36],[w9,w124,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 9 = s13_d_3.length := rfl
def s13_d_4_0 : List (List Nat) := [[w9,w1,w2,w52,w5],[w9,w128,w1,w2,w5],[w86,w9,w2,w4,w5],[w9,w1,w129,w4,w5],[w130,w9,w1,w4,w5],[w9,w1,w2,w4,w131],[w9,w132,w1,w2,w4],[w133,w1,w2,w4,w5],[w130,w1,w129,w4,w5],[w132,w1,w2,w4,w131],[w6,w1,w2,w134,w5],[w135,w6,w1,w2,w5],[w18,w6,w7,w4,w5],[w6,w7,w1,w134,w5],[w135,w6,w7,w1,w5],[w73,w6,w7,w4,w5],[w6,w7,w136,w4,w5],[w6,w1,w2,w4,w36],[w6,w1,w2,w123,w4],[w18,w6,w1,w4,w36]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 9) (nx := s13_x_3) (decHints s13_P 3 [2393]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_1 : List (List Nat) := [[w18,w6,w1,w123,w4],[w137,w1,w2,w4,w5],[w138,w1,w2,w4,w5],[w6,w139,w2,w4,w5],[w6,w1,w2,w4,w140],[w6,w1,w2,w141,w4],[w6,w1,w2,w142,w5],[w143,w6,w1,w2,w5],[w6,w144,w2,w4,w5],[w145,w1,w2,w4,w5],[w6,w146,w2,w4,w5],[w6,w1,w147,w4,w5],[w6,w1,w148,w4,w5],[w149,w1,w2,w4,w5],[w6,w1,w150,w4,w5],[w6,w1,w151,w4,w5],[w9,w1,w152,w4,w5],[w153,w9,w1,w4,w5],[w9,w1,w2,w154,w5],[w9,w155,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 9) (nx := s13_x_3) (decHints s13_P 2 [1209]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_2 : List (List Nat) := [[w9,w90,w7,w4,w5],[w9,w156,w2,w4,w5],[w9,w1,w2,w4,w157],[w9,w1,w2,w158,w4],[w9,w159,w2,w4,w5],[w9,w1,w160,w4,w5],[w9,w1,w161,w4,w5],[w9,w1,w162,w4,w5],[w163,w9,w1,w4,w5],[w18,w9,w7,w4,w5],[w73,w9,w7,w4,w5],[w9,w7,w136,w4,w5],[w9,w1,w2,w126,w5],[w9,w1,w2,w96,w5],[w9,w1,w2,w4,w36],[w9,w1,w2,w123,w4],[w18,w9,w1,w126,w5],[w18,w9,w1,w96,w5],[w18,w9,w1,w4,w36],[w18,w9,w1,w123,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4_2 : LevelN true s13_T 4 s13_d_4_2 := levelStep_fast (nl := 9) (nx := s13_x_3) (decHints s13_P 13 [4268017692401837915,186]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_3 : List (List Nat) := [[w9,w1,w2,w127,w5],[w164,w9,w1,w2,w5],[w9,w139,w2,w4,w5],[w9,w1,w2,w4,w140],[w9,w1,w2,w141,w4],[w9,w144,w2,w4,w5],[w9,w1,w2,w63,w5],[w113,w9,w1,w2,w5],[w9,w146,w2,w4,w5],[w9,w1,w147,w4,w5],[w9,w1,w148,w4,w5],[w9,w1,w150,w4,w5],[w9,w1,w151,w4,w5],[w165,w1,w2,w4,w5],[w0,w7,w4,w126,w5],[w0,w7,w123,w4],[w165,w7,w1,w4,w5],[w0,w7,w4,w127,w5],[w166,w1,w2,w4,w5],[w0,w167,w1,w4,w36]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4_3 : LevelN true s13_T 4 s13_d_4_3 := levelStep_fast (nl := 9) (nx := s13_x_3) (decHints s13_P 6 [11720399659]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_4 : List (List Nat) := [[w0,w1,w123,w4,w126],[w18,w166,w1,w4,w5],[w0,w1,w96,w4,w36],[w18,w168,w1,w4,w5],[w169,w0,w1,w4,w5],[w170,w1,w2,w4,w5],[w171,w0,w1,w4,w5],[w33,w0,w1,w141,w4],[w172,w1,w2,w4,w5],[w173,w1,w2,w4,w5],[w174,w0,w1,w2,w4],[w175,w0,w146,w2,w4],[w175,w0,w1,w148,w4],[w0,w124,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4_4 : LevelN true s13_T 4 s13_d_4_4 := levelStep_fast (nl := 9) (nx := s13_x_3) (decHints s13_P 4 [457915147]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4 : List (List Nat) := ((s13_d_4_0 ++ s13_d_4_1) ++ (s13_d_4_2 ++ (s13_d_4_3 ++ s13_d_4_4)))
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append (LevelN_append s13_l_4_0 s13_l_4_1) (LevelN_append s13_l_4_2 (LevelN_append s13_l_4_3 s13_l_4_4)))
def s13_x_4 := toC16 s13_d_4
set_option maxHeartbeats 0 in
theorem s13_n_4 : 94 = s13_d_4.length := by decide +kernel
def s13_d_5_0 : List (List Nat) := [[w0,w1,w2,w4,w72,w5],[w29,w0,w1,w2,w4,w5],[w9,w16,w1,w2,w4,w5],[w13,w9,w1,w2,w4,w5],[w0,w1,w2,w4,w176,w5],[w177,w0,w1,w2,w4,w5],[w9,w116,w1,w2,w4,w5],[w6,w1,w2,w25,w4,w5],[w9,w1,w2,w25,w4,w5],[w33,w0,w1,w25,w4,w5],[w0,w1,w2,w52,w4,w5],[w81,w0,w1,w2,w4,w5],[w0,w1,w2,w4,w178,w5],[w0,w1,w2,w83,w4,w5],[w117,w9,w1,w2,w4,w5],[w0,w1,w2,w4,w179,w5],[w0,w128,w1,w2,w4,w5],[w10,w6,w1,w2,w4,w5],[w10,w9,w1,w2,w4,w5],[w10,w0,w1,w4,w121,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 94) (nx := s13_x_4) (decHints s13_P 36 [10455444176548009298,3531467590194237744,1355780]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := [[w86,w0,w2,w4,w5],[w0,w1,w129,w4,w5],[w130,w0,w1,w4,w5],[w9,w0,w1,w2,w4,w5],[w0,w1,w2,w4,w131],[w132,w0,w1,w2,w4],[w6,w1,w2,w4,w71,w5],[w9,w6,w1,w2,w4,w5],[w9,w6,w1,w2,w5],[w6,w1,w2,w4,w5,w118],[w180,w6,w1,w2,w4,w5],[w6,w181,w2,w4,w5],[w86,w6,w2,w4,w5],[w6,w1,w2,w129,w4,w5],[w6,w1,w129,w4,w5],[w130,w6,w1,w2,w4,w5],[w130,w6,w1,w4,w5],[w9,w1,w2,w4,w5],[w6,w1,w2,w4,w5,w131],[w6,w1,w2,w4,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 94) (nx := s13_x_4) (decHints s13_P 75 [5348509894775264,1202764639556538785,7932258600802276273,1274824053321031988,4472551282505227025,7715425792877207066,17]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_2 : List (List Nat) := [[w132,w6,w1,w2,w4,w5],[w132,w6,w1,w2,w4],[w6,w7,w1,w2,w4,w5],[w6,w7,w1,w4,w5],[w18,w6,w1,w2,w4,w5],[w18,w6,w1,w4,w5],[w6,w11,w1,w2,w4,w5],[w73,w6,w1,w2,w4,w5],[w6,w136,w1,w2,w4,w5],[w74,w6,w1,w2,w4,w5],[w6,w1,w37,w2,w4,w5],[w6,w1,w2,w4,w121,w5],[w33,w6,w1,w2,w4,w5],[w122,w6,w1,w2,w4,w5],[w6,w1,w182,w2,w4,w5],[w6,w1,w2,w4,w5,w24],[w34,w6,w1,w2,w4,w5],[w183,w6,w1,w2,w4,w5],[w6,w1,w2,w184,w4,w5],[w6,w1,w2,w4,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_2 : LevelN true s13_T 5 s13_d_5_2 := levelStep_fast (nl := 94) (nx := s13_x_4) (decHints s13_P 52 [13387162169840331627,12811522782740688407,13941756291651935933,14766136944556579777,1853428951771431388,76]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_3 : List (List Nat) := [[w49,w6,w1,w2,w4,w5],[w175,w6,w1,w2,w4,w5],[w9,w1,w2,w4,w71,w5],[w0,w7,w1,w4,w71,w5],[w18,w0,w1,w4,w71,w5],[w6,w1,w2,w4,w5],[w0,w1,w2,w4,w71,w5],[w79,w9,w1,w2,w4,w5],[w9,w185,w1,w2,w4,w5],[w9,w1,w2,w4,w5,w118],[w80,w9,w1,w2,w4,w5],[w9,w180,w1,w2,w4,w5],[w9,w0,w7,w1,w4,w5],[w18,w9,w0,w1,w4,w5],[w186,w9,w1,w2,w4,w5],[w9,w90,w1,w2,w4,w5],[w187,w9,w1,w2,w4,w5],[w9,w1,w2,w188,w4,w5],[w189,w9,w1,w2,w4,w5],[w9,w190,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_3 : LevelN true s13_T 5 s13_d_5_3 := levelStep_fast (nl := 94) (nx := s13_x_4) (decHints s13_P 35 [6135261494802175425,5031681023316939489,6103819028116525933,489460570159]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_4 : List (List Nat) := [[w191,w9,w1,w2,w4,w5],[w9,w1,w2,w4,w5,w91],[w192,w9,w1,w2,w4,w5],[w9,w193,w1,w2,w4,w5],[w9,w7,w1,w2,w4,w5],[w9,w7,w1,w4,w5],[w18,w9,w1,w2,w4,w5],[w18,w9,w1,w4,w5],[w9,w11,w1,w2,w4,w5],[w73,w9,w1,w2,w4,w5],[w9,w136,w1,w2,w4,w5],[w74,w9,w1,w2,w4,w5],[w9,w1,w37,w2,w4,w5],[w9,w1,w2,w4,w121,w5],[w33,w9,w1,w2,w4,w5],[w122,w9,w1,w2,w4,w5],[w9,w1,w182,w2,w4,w5],[w9,w1,w2,w4,w5,w24],[w34,w9,w1,w2,w4,w5],[w183,w9,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_4 : LevelN true s13_T 5 s13_d_5_4 := levelStep_fast (nl := 94) (nx := s13_x_4) (decHints s13_P 47 [2264644278984766845,6173046757953094139,13455588940880116844,17780512586150563162,1133601770103181056,27291043947819250]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_5 : List (List Nat) := [[w9,w1,w2,w184,w4,w5],[w9,w1,w2,w4,w5,w8],[w49,w9,w1,w2,w4,w5],[w175,w9,w1,w2,w4,w5],[w0,w1,w152,w4,w5],[w153,w0,w1,w4,w5],[w0,w1,w2,w4,w194,w5],[w195,w0,w1,w2,w4,w5],[w18,w0,w1,w4,w5,w118],[w175,w0,w1,w2,w4,w118],[w0,w1,w2,w154,w4,w5],[w196,w0,w1,w2,w4,w5],[w0,w1,w2,w4,w197,w5],[w0,w1,w2,w93,w4,w5],[w0,w1,w2,w4,w198,w5],[w155,w0,w1,w2,w4,w5],[w180,w0,w1,w2,w4,w8],[w0,w1,w199,w2,w4,w5],[w0,w1,w2,w4,w134,w5],[w135,w0,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_5 : LevelN true s13_T 5 s13_d_5_5 := levelStep_fast (nl := 94) (nx := s13_x_4) (decHints s13_P 48 [1102415403884279085,5862861944782958842,1373972893925183765,3251344677887094786,10240800]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_6 : List (List Nat) := [[w18,w0,w7,w4,w5],[w0,w7,w1,w199,w4,w5],[w0,w7,w1,w4,w134,w5],[w135,w0,w7,w1,w4,w5],[w73,w0,w7,w4,w5],[w0,w7,w136,w4,w5],[w0,w167,w1,w2,w4,w5],[w0,w1,w2,w4,w126,w5],[w0,w1,w2,w96,w4,w5],[w0,w1,w2,w4,w36],[w0,w1,w2,w123,w4],[w18,w0,w167,w1,w4,w5],[w18,w0,w1,w4,w126,w5],[w18,w0,w1,w96,w4,w5],[w18,w0,w1,w4,w36],[w18,w0,w1,w123,w4],[w18,w0,w1,w4,w5,w8],[w49,w18,w0,w1,w4,w5],[w0,w1,w200,w2,w4,w5],[w0,w201,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_6 : LevelN true s13_T 5 s13_d_5_6 := levelStep_fast (nl := 94) (nx := s13_x_4) (decHints s13_P 100 [12356699749515792162,915972488760062380,9001288747764949550,17405607932575478240,783541683993972642,58810728693383216,2076211934178279488,3395167798611344175,3404951047751451649,145011440141319168]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_7 : List (List Nat) := [[w201,w1,w2,w4,w5],[w202,w1,w2,w4,w5],[w0,w1,w203,w2,w4,w5],[w0,w1,w2,w4,w127,w5],[w164,w0,w1,w2,w4,w5],[w0,w136,w1,w2,w4,w8],[w0,w1,w2,w204,w4,w5],[w0,w1,w37,w4,w121,w5],[w205,w1,w2,w4,w5],[w206,w0,w1,w2,w4,w5],[w206,w1,w2,w4,w5],[w0,w110,w1,w2,w4,w5],[w110,w1,w2,w4,w5],[w111,w1,w2,w4,w5],[w33,w122,w0,w1,w4,w5],[w0,w207,w1,w2,w4,w5],[w0,w139,w2,w4,w5],[w0,w1,w2,w4,w140],[w0,w1,w2,w141,w4],[w0,w1,w2,w208,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_7 : LevelN true s13_T 5 s13_d_5_7 := levelStep_fast (nl := 94) (nx := s13_x_4) (decHints s13_P 66 [1157143977418358865,1094672827440821295,1744318028499456270,13487419935784244497,18428731942611484672,1034822877232]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_8 : List (List Nat) := [[w0,w1,w2,w4,w142,w5],[w143,w0,w1,w2,w4,w5],[w209,w0,w1,w2,w4,w5],[w0,w144,w2,w4,w5],[w0,w1,w2,w63,w4,w5],[w113,w0,w1,w2,w4,w5],[w0,w1,w2,w4,w210,w5],[w0,w1,w2,w184,w4,w8],[w211,w1,w2,w4,w5],[w168,w0,w1,w2,w4,w5],[w168,w1,w2,w4,w5],[w0,w212,w1,w2,w4,w5],[w0,w146,w2,w4,w5],[w0,w1,w147,w4,w5],[w0,w1,w148,w4,w5],[w49,w175,w0,w1,w2,w4],[w0,w213,w1,w2,w4,w5],[w213,w1,w2,w4,w5],[w214,w1,w2,w4,w5],[w0,w1,w150,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_8 : LevelN true s13_T 5 s13_d_5_8 := levelStep_fast (nl := 94) (nx := s13_x_4) (decHints s13_P 68 [11182590719801094460,1598585385539077135,1521676887126925552,15068815685085569779,2247306174573609200,5856457571663020530,2163749825721651681]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_9 : List (List Nat) := [[w0,w1,w151,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_9 : LevelN true s13_T 5 s13_d_5_9 := levelStep_fast (nl := 94) (nx := s13_x_4) (decHints s13_P 4 [724813]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5 : List (List Nat) := (((s13_d_5_0 ++ s13_d_5_1) ++ (s13_d_5_2 ++ (s13_d_5_3 ++ s13_d_5_4))) ++ ((s13_d_5_5 ++ s13_d_5_6) ++ (s13_d_5_7 ++ (s13_d_5_8 ++ s13_d_5_9))))
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append (LevelN_append (LevelN_append s13_l_5_0 s13_l_5_1) (LevelN_append s13_l_5_2 (LevelN_append s13_l_5_3 s13_l_5_4))) (LevelN_append (LevelN_append s13_l_5_5 s13_l_5_6) (LevelN_append s13_l_5_7 (LevelN_append s13_l_5_8 s13_l_5_9))))
def s13_x_5 := toC16 s13_d_5
set_option maxHeartbeats 0 in
theorem s13_n_5 : 181 = s13_d_5.length := by decide +kernel
def s13_d_6_0 : List (List Nat) := [[w16,w0,w1,w2,w4,w5],[w13,w0,w1,w2,w4,w5],[w116,w0,w1,w2,w4,w5],[w0,w1,w2,w25,w4,w5],[w117,w0,w1,w2,w4,w5],[w10,w0,w1,w2,w4,w5],[w6,w0,w1,w2,w4,w5],[w6,w1,w2,w4,w5],[w0,w1,w2,w4,w71,w5],[w79,w0,w1,w2,w4,w5],[w9,w0,w1,w2,w4,w5],[w9,w1,w2,w4,w5],[w185,w0,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w118],[w80,w0,w1,w2,w4,w5],[w180,w0,w1,w2,w4,w5],[w0,w7,w1,w2,w4,w5],[w0,w7,w1,w4,w5],[w18,w0,w1,w2,w4,w5],[w18,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelN true s13_T 6 s13_d_6_0 := levelStep_fast (nl := 181) (nx := s13_x_5) (decHints s13_P 606 [2594922966720454690,85007650082459682,16150514172537405697,1446520459438916129,4252242477748785408,14125170795879596059,16150472314293623816,12754475895652878257,5671117359560142348,3587170771770807347,79868602522538291,2216634322771972300,1423695019249892417,945216891744008369,12979177398641696017,3409771913899530680,17406966847179284984,7789733952032469409,17140081971387272572,3223191678247505917,225215375960137147,2451100664012738819,1230629579347132432,216771264259364367,12733740321871237424,6985570773755808945,18090855219737982735,16283098502250893265,212812243135494703,6066123238844594991,17681964823672323599,14048749385497572609,17383617481228352815,2450263033733398307,5697985094184010000,2167382674200940308,450135954759880524,3703356644368855554,17379392070663149391,4688688052662759812,11886195702497293329,7211417556598502644,17510013064987313140,5696295974272708449,9625056642859790,2314655595718783026,4826467995900571934,6845575896635695409,11813550123611521793,2450242279415439842,387098480495255298,3319014352548683584,18085319192752624,17331522774642001759,1288792503132045461,4548371543036590367,21462140361516054]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := [[w0,w11,w1,w2,w4,w5],[w73,w0,w1,w2,w4,w5],[w0,w136,w1,w2,w4,w5],[w74,w0,w1,w2,w4,w5],[w0,w1,w37,w2,w4,w5],[w0,w1,w2,w4,w121,w5],[w33,w0,w1,w2,w4,w5],[w122,w0,w1,w2,w4,w5],[w0,w1,w182,w2,w4,w5],[w0,w1,w2,w4,w5,w24],[w34,w0,w1,w2,w4,w5],[w183,w0,w1,w2,w4,w5],[w0,w1,w2,w184,w4,w5],[w0,w1,w2,w4,w5,w8],[w49,w0,w1,w2,w4,w5],[w175,w0,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelN true s13_T 6 s13_d_6_1 := levelStep_fast (nl := 181) (nx := s13_x_5) (decHints s13_P 461 [16149999497966110192,6845506747428438561,2440987238717253117,17304571059502318338,74010464700342931,17300282063013936159,153159952171672102,445295616575460338,7143307289665647142,3603444985832224497,3476285249648853816,19967230741322755,4540193573474076015,8012189627345804814,3675536078551615223,9494424551371781120,4687150221357059,17582105724881732130,3318360855404609734,16355618223927070527,9173673141745164320,18145851928951865344,155358656944144882,17294806760925704706,4847001435742733383,3761684639345016899,16150472326171066436,216174155920322609,5054163393687000064,4633997531783897120,7490357264969104708,15274872073042231059,3748384879687107075,2459811167931151428,9165682306772008707,5494167515618817100,1463247494431642867,4900073642997714815,8355654025705898383,71808066143332]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6 : List (List Nat) := (s13_d_6_0 ++ s13_d_6_1)
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := (LevelN_append s13_l_6_0 s13_l_6_1)
def s13_x_6 := toC16 s13_d_6
theorem s13_n_6 : 36 = s13_d_6.length := rfl
def s13_d_7 : List (List Nat) := [[w0,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 36) (nx := s13_x_6) (decHints s13_P 44 [12948045442598613545,13672007935768184497,14036642251301203902,14535565502446709805,1358802323559876]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 5854768852264571200
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[6,8,12],[0,2,4,7,10,13])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [64,256,4096]
def s14_QM : List Nat := [1,4,16,128,1024,8192]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 63 3 6 64 4161 262143 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 8607636129915893620
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[2,4,5,8,9],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,16,32,256,512]
def s15_QM : List Nat := [1,2,8,128]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 15 5 4 16 69905 1048575 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 6179032973313070528
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (14757395258967641292,3,[0,3,2],false) := mkSlice (w := 2) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(14757395258967641292,3,[0,3,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[6,7,10,14],[2,4,11,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,128,1024,16384]
def s16_QM : List Nat := [4,16,2048,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 15 4 4 16 4369 65535 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 6868935356936576080
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,3,4,2],false) := mkSlice (w := 0) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (12297829382473034410,4,[2,1,3,4],false) := mkSlice (w := 1) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (71776119077928960,3,[2,0,1],true) := mkSlice (w := 16) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,2,1,4],false) := mkSlice (w := 8) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (281470681808895,4,[0,1,3,2],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[1,3,4,2],false),(12297829382473034410,4,[2,1,3,4],false),(723401728380766730,3,[1,3,4],false),(71776119077928960,3,[2,0,1],true),(18374966859414961920,4,[0,2,1,4],false),(281470681808895,4,[0,1,3,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[4,10,11,12,16,22,24,25,26],[0,2,3,5,8,9,13,15,18,23])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [16,1024,2048,4096,65536,4194304,16777216,33554432,67108864]
def s17_QM : List Nat := [1,4,8,32,256,512,8192,32768,262144,8388608]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 6 6 1023 9 10 1024 (ofL [1127000493261825,1049601]) (ofL [1152921504606846975,1073741823]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[2,3,0,1,4,5]]
def s17_d_5 : List (List Nat) := [[w0,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 10 [2062947516466]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 3695049855547700292
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (2459565876494606882,3,[2,3,4],false) := mkSlice (w := 1) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (280375465148160,3,[0,1,2],false) := mkSlice (w := 8) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (71776119077928960,3,[1,0,2],true) := mkSlice (w := 16) s18_B s4_B s4_L (by decide +kernel)
def s18_Z : List SliceD := [(2459565876494606882,3,[2,3,4],false),(264913582878960,3,[0,1,3],false),(4222189076152335,3,[0,1,4],false),(1229782938247303441,3,[2,3,4],false),(280375465148160,3,[0,1,2],false),(71776119077928960,3,[1,0,2],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,6,10,12,13,14,16,17,18,22,25,28,29],[0,1,3,4,5,8,9,11,15,19,20,21,23,26,27,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,64,1024,4096,8192,16384,65536,131072,262144,4194304,33554432,268435456,536870912]
def s18_QM : List Nat := [1,2,8,16,32,256,512,2048,32768,524288,1048576,2097152,8388608,67108864,134217728,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 6 6 131071 13 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,16777344]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2199023255551]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,2,3,1,5,4,6,13,7,11,12,40,49,10,14,15],[17,18,82,8,9,16,26,27,28,29,30,31,32,33,34,36],[37,38,39,61,74,75,77,86,87,19,20,21,22,24,25,35],[41,42,43,44,45,46,53,57,59,60,62,63,64,65,66,67],[69,70,71,72,73,76,81,23,47,48,50,51,54,55,56,58],[68,83,52,78,79,80,84,85,88,89,94,95,96,101,102,103],[108,109,116,117,118,119,120,129,140,90,91,92,93,97,98,99],[100,104,105,106,107,110,111,112,113,114,115,121,122,123,124,125],[126,127,128,130,131,132,133,134,135,136,137,138,139,141,142,143],[144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159],[160]]
def s18_d_2 : List (List Nat) := [[w0,w1,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 1 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w32,w1,w27,w5],[w95,w32,w1,w5],[w216,w32,w1,w5],[w217,w32,w1,w5],[w218,w1,w4,w99],[w218,w1,w219,w4],[w218,w1,w4,w220],[w221,w218,w1,w4],[w218,w1,w27,w5],[w95,w218,w1,w5],[w32,w1,w4,w99],[w32,w1,w219,w4],[w95,w0,w1,w99]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 1) (nx := s18_x_2) (decHints s18_P 1 [6]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 13 = s18_d_3.length := rfl
def s18_d_4_0 : List (List Nat) := [[w28,w1,w31,w4,w5],[w29,w1,w2,w72,w5],[w1,w2,w4,w72,w222],[w1,w2,w72,w5,w222],[w1,w2,w72,w222],[w223,w1,w2,w4,w222],[w32,w1,w2,w4,w5],[w119,w16,w15,w4,w5],[w16,w1,w2,w27,w5],[w95,w16,w1,w2,w5],[w32,w1,w15,w4,w5],[w32,w1,w4,w5],[w16,w1,w27,w15,w5],[w95,w16,w1,w15,w5],[w218,w1,w2,w4,w5],[w16,w1,w2,w4,w99],[w16,w1,w219,w2,w4],[w119,w218,w1,w4,w5],[w218,w1,w4,w5],[w119,w16,w1,w4,w99]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_0 : LevelN true s18_T 4 s18_d_4_0 := levelStep_fast (nl := 13) (nx := s18_x_3) (decHints s18_P 13 [13234156837140137472,2]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_1 : List (List Nat) := [[w119,w16,w1,w219,w4],[w50,w1,w2,w4,w5],[w224,w1,w2,w4,w5],[w225,w1,w2,w4,w5],[w226,w1,w2,w4,w5],[w16,w1,w2,w4,w227],[w16,w1,w2,w4,w228],[w16,w1,w2,w63,w5],[w113,w16,w1,w2,w5],[w1,w2,w4,w229,w5],[w16,w1,w4,w230,w5],[w231,w16,w1,w4,w5],[w16,w1,w232,w4,w5],[w233,w16,w1,w4,w5],[w234,w1,w235,w4,w5],[w13,w1,w2,w236,w5],[w237,w13,w1,w2,w5],[w13,w1,w236,w235,w5],[w237,w13,w1,w235,w5],[w13,w1,w2,w4,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_1 : LevelN true s18_T 4 s18_d_4_1 := levelStep_fast (nl := 13) (nx := s18_x_3) (decHints s18_P 1 [9]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_2 : List (List Nat) := [[w13,w239,w1,w2,w4],[w13,w234,w1,w4,w238],[w13,w239,w234,w1,w4],[w119,w13,w15,w4,w5],[w13,w1,w2,w27,w5],[w95,w13,w1,w2,w5],[w218,w1,w15,w4,w5],[w3,w13,w15,w4,w5],[w13,w1,w27,w15,w5],[w95,w13,w1,w15,w5],[w13,w1,w2,w4,w99],[w13,w1,w219,w2,w4],[w119,w32,w1,w4,w5],[w119,w13,w1,w4,w99],[w119,w13,w1,w219,w4],[w119,w240,w13,w4,w5],[w13,w112,w2,w4,w5],[w13,w1,w2,w4,w227],[w13,w1,w2,w4,w228],[w241,w13,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_2 : LevelN true s18_T 4 s18_d_4_2 := levelStep_fast (nl := 13) (nx := s18_x_3) (decHints s18_P 8 [6605474069728676667]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_3 : List (List Nat) := [[w13,w1,w2,w63,w5],[w113,w13,w1,w2,w5],[w1,w2,w4,w242,w5],[w13,w1,w4,w230,w5],[w231,w13,w1,w4,w5],[w243,w13,w2,w4,w5],[w13,w1,w232,w4,w5],[w233,w13,w1,w4,w5],[w0,w1,w15,w4,w99],[w95,w119,w0,w1,w5],[w0,w1,w15,w4,w227],[w95,w0,w1,w27,w5],[w0,w1,w15,w4,w244],[w95,w0,w1,w15,w244],[w0,w1,w245,w4,w5],[w113,w119,w0,w1,w5],[w0,w1,w219,w4,w99],[w246,w119,w0,w1,w5],[w246,w119,w0,w1,w99],[w0,w1,w247,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_3 : LevelN true s18_T 4 s18_d_4_3 := levelStep_fast (nl := 13) (nx := s18_x_3) (decHints s18_P 4 [1272683]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_4 : List (List Nat) := [[w0,w1,w248,w4,w5],[w0,w1,w249,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_4 : LevelN true s18_T 4 s18_d_4_4 := levelStep_fast (nl := 13) (nx := s18_x_3) (decHints s18_P 0 []) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4 : List (List Nat) := ((s18_d_4_0 ++ s18_d_4_1) ++ (s18_d_4_2 ++ (s18_d_4_3 ++ s18_d_4_4)))
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := (LevelN_append (LevelN_append s18_l_4_0 s18_l_4_1) (LevelN_append s18_l_4_2 (LevelN_append s18_l_4_3 s18_l_4_4)))
def s18_x_4 := toC16 s18_d_4
set_option maxHeartbeats 0 in
theorem s18_n_4 : 82 = s18_d_4.length := by decide +kernel
def s18_d_5_0 : List (List Nat) := [[w0,w1,w31,w4,w5],[w28,w0,w1,w4,w5],[w0,w1,w2,w72,w5],[w29,w0,w1,w2,w5],[w0,w1,w2,w4,w222],[w223,w0,w1,w2,w4],[w13,w16,w2,w4,w5],[w13,w1,w2,w4,w5],[w16,w1,w2,w31,w4,w5],[w16,w1,w31,w4,w5],[w28,w16,w1,w2,w4,w5],[w28,w16,w1,w4,w5],[w16,w1,w2,w4,w72,w5],[w16,w1,w2,w72,w5],[w29,w16,w1,w2,w4,w5],[w29,w16,w1,w2,w5],[w16,w1,w2,w4,w5,w222],[w16,w1,w2,w4,w222],[w223,w16,w1,w2,w4,w5],[w223,w16,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_0 : LevelN true s18_T 5 s18_d_5_0 := levelStep_fast (nl := 82) (nx := s18_x_4) (decHints s18_P 66 [9009664601489920,215612160068608032,10053969947883077638,16179214658382627552,648521338639653302,7211408]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_1 : List (List Nat) := [[w16,w1,w2,w15,w4,w5],[w16,w1,w15,w4,w5],[w119,w16,w1,w2,w4,w5],[w119,w16,w1,w4,w5],[w16,w1,w2,w4,w120,w5],[w3,w16,w1,w2,w4,w5],[w16,w1,w2,w4,w5,w39],[w240,w16,w1,w2,w4,w5],[w16,w1,w37,w2,w4,w5],[w16,w1,w2,w4,w121,w5],[w33,w16,w1,w2,w4,w5],[w122,w16,w1,w2,w4,w5],[w16,w1,w182,w2,w4,w5],[w16,w1,w2,w4,w5,w24],[w34,w16,w1,w2,w4,w5],[w183,w16,w1,w2,w4,w5],[w16,w1,w2,w184,w4,w5],[w16,w1,w2,w4,w5,w8],[w49,w16,w1,w2,w4,w5],[w175,w16,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_1 : LevelN true s18_T 5 s18_d_5_1 := levelStep_fast (nl := 82) (nx := s18_x_4) (decHints s18_P 41 [3316261965710179194,869038395027801783,13672000346585368365,5477735880217120702,8154204]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_2 : List (List Nat) := [[w16,w1,w2,w4,w5],[w0,w1,w235,w4,w5],[w0,w234,w1,w4,w5],[w13,w1,w2,w235,w4,w5],[w13,w1,w235,w4,w5],[w13,w234,w1,w2,w4,w5],[w13,w234,w1,w4,w5],[w13,w1,w2,w4,w46,w5],[w13,w47,w1,w2,w4,w5],[w13,w1,w2,w4,w5,w43],[w13,w250,w1,w2,w4,w5],[w13,w1,w2,w15,w4,w5],[w13,w1,w15,w4,w5],[w119,w13,w1,w2,w4,w5],[w119,w13,w1,w4,w5],[w13,w1,w2,w4,w120,w5],[w3,w13,w1,w2,w4,w5],[w13,w1,w2,w4,w5,w39],[w240,w13,w1,w2,w4,w5],[w13,w1,w37,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_2 : LevelN true s18_T 5 s18_d_5_2 := levelStep_fast (nl := 82) (nx := s18_x_4) (decHints s18_P 70 [1233425560659569120,15550930269231734027,15056061367307587768,35119708491279,2238847361004787487,13092036623276908450,15906072593731280129,147767227]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_3 : List (List Nat) := [[w13,w1,w2,w4,w121,w5],[w33,w13,w1,w2,w4,w5],[w122,w13,w1,w2,w4,w5],[w13,w1,w182,w2,w4,w5],[w13,w1,w2,w4,w5,w24],[w34,w13,w1,w2,w4,w5],[w183,w13,w1,w2,w4,w5],[w13,w1,w2,w184,w4,w5],[w13,w1,w2,w4,w5,w8],[w49,w13,w1,w2,w4,w5],[w175,w13,w1,w2,w4,w5],[w0,w1,w2,w4,w251],[w252,w0,w1,w2,w4],[w0,w1,w2,w178,w5],[w0,w1,w2,w83,w5],[w0,w1,w37,w2,w71,w5],[w183,w0,w1,w2,w4,w118],[w119,w0,w1,w4,w5],[w94,w1,w2,w4,w5],[w53,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_3 : LevelN true s18_T 5 s18_d_5_3 := levelStep_fast (nl := 82) (nx := s18_x_4) (decHints s18_P 32 [3526897955405623549,1082569600732886031,1225296712165196023,4261112979936]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_4 : List (List Nat) := [[w119,w0,w1,w15,w4,w5],[w119,w0,w15,w4,w5],[w0,w1,w37,w15,w4,w5],[w33,w0,w1,w15,w4,w5],[w0,w1,w2,w27,w5],[w95,w0,w1,w2,w5],[w94,w1,w15,w4,w5],[w53,w1,w15,w4,w5],[w0,w1,w15,w4,w120,w5],[w3,w0,w1,w15,w4,w5],[w0,w1,w15,w4,w5,w39],[w0,w1,w27,w15,w4,w5],[w0,w1,w27,w15,w5],[w95,w0,w1,w15,w4,w5],[w95,w0,w1,w15,w5],[w0,w1,w15,w4,w5,w8],[w49,w0,w1,w15,w4,w5],[w0,w1,w15,w4,w5],[w97,w1,w2,w4,w5],[w98,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_4 : LevelN true s18_T 5 s18_d_5_4 := levelStep_fast (nl := 82) (nx := s18_x_4) (decHints s18_P 103 [79588158227061792,17559880259586961680,140934666866529264,14410345926048451,13547598574257385504,2248206339424722795,2449610278963035192,9011193359608883,12388795185]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_5 : List (List Nat) := [[w0,w1,w2,w4,w99],[w0,w1,w219,w2,w4],[w119,w0,w1,w4,w5,w24],[w183,w119,w0,w1,w4,w5],[w119,w97,w1,w4,w5],[w119,w98,w1,w4,w5],[w119,w0,w1,w4,w5,w99],[w119,w0,w1,w4,w99],[w119,w0,w1,w219,w4,w5],[w119,w0,w1,w219,w4],[w119,w0,w1,w4,w120,w5],[w119,w0,w1,w4,w5,w39],[w119,w240,w0,w1,w4,w5],[w119,w0,w1,w4,w5,w8],[w175,w119,w0,w1,w4,w5],[w0,w1,w48,w4,w5],[w21,w0,w1,w4,w5],[w101,w1,w2,w4,w5],[w102,w1,w2,w4,w5],[w0,w1,w253,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_5 : LevelN true s18_T 5 s18_d_5_5 := levelStep_fast (nl := 82) (nx := s18_x_4) (decHints s18_P 89 [15119731968503389965,1163249153725247804,8872654289443356944,4430153460760011249,1707199684909593053,2240754120412552113,2315378047065333260,3366402]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_6 : List (List Nat) := [[w0,w1,w254,w4,w5],[w0,w1,w2,w4,w255],[w0,w1,w2,w4,w256],[w73,w0,w1,w37,w2,w5],[w62,w1,w2,w4,w5],[w105,w1,w2,w4,w5],[w0,w1,w257,w4,w5],[w258,w0,w1,w4,w5],[w107,w1,w2,w4,w5],[w60,w1,w2,w4,w5],[w0,w1,w259,w4,w5],[w0,w1,w260,w4,w5],[w0,w1,w2,w261,w5],[w0,w1,w2,w109,w5],[w74,w183,w0,w1,w2,w4],[w262,w1,w2,w4,w5],[w263,w1,w2,w4,w5],[w0,w1,w2,w264,w4,w5],[w0,w1,w112,w2,w4,w5],[w0,w1,w2,w4,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_6 : LevelN true s18_T 5 s18_d_5_6 := levelStep_fast (nl := 82) (nx := s18_x_4) (decHints s18_P 57 [2460337716741548256,2450554137155416544,135422459045288416,3463320688159482446,4473761042188]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5_7 : List (List Nat) := [[w0,w1,w2,w4,w228],[w0,w1,w265,w2,w4,w5],[w0,w1,w2,w266,w4,w5],[w241,w0,w1,w2,w4,w5],[w0,w1,w2,w63,w5],[w113,w0,w1,w2,w5],[w0,w1,w267,w2,w4,w5],[w1,w2,w4,w210,w5],[w268,w1,w2,w4,w5],[w0,w1,w2,w4,w269,w5],[w0,w1,w4,w230,w5],[w231,w0,w1,w4,w5],[w243,w0,w1,w2,w4,w5],[w0,w1,w232,w4,w5],[w233,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5_7 : LevelN true s18_T 5 s18_d_5_7 := levelStep_fast (nl := 82) (nx := s18_x_4) (decHints s18_P 80 [2319390302721347356,3527096004434329616,12750606385679638035,2458967464000684802,1230345897862545712,1111387397335420764,1265783915875998920]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_d_5 : List (List Nat) := (((s18_d_5_0 ++ s18_d_5_1) ++ (s18_d_5_2 ++ s18_d_5_3)) ++ ((s18_d_5_4 ++ s18_d_5_5) ++ (s18_d_5_6 ++ s18_d_5_7)))
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := (LevelN_append (LevelN_append (LevelN_append s18_l_5_0 s18_l_5_1) (LevelN_append s18_l_5_2 s18_l_5_3)) (LevelN_append (LevelN_append s18_l_5_4 s18_l_5_5) (LevelN_append s18_l_5_6 s18_l_5_7)))
def s18_x_5 := toC16 s18_d_5
set_option maxHeartbeats 0 in
theorem s18_n_5 : 155 = s18_d_5.length := by decide +kernel
def s18_d_6_0 : List (List Nat) := [[w16,w0,w1,w2,w4,w5],[w16,w1,w2,w4,w5],[w0,w1,w75,w2,w4,w5],[w115,w0,w1,w2,w4,w5],[w13,w0,w1,w2,w4,w5],[w13,w1,w2,w4,w5],[w116,w0,w1,w2,w4,w5],[w0,w1,w2,w25,w4,w5],[w117,w0,w1,w2,w4,w5],[w10,w0,w1,w2,w4,w5],[w6,w0,w1,w2,w4,w5],[w0,w1,w2,w4,w71,w5],[w79,w0,w1,w2,w4,w5],[w9,w0,w1,w2,w4,w5],[w185,w0,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w118],[w80,w0,w1,w2,w4,w5],[w180,w0,w1,w2,w4,w5],[w0,w7,w1,w2,w4,w5],[w0,w1,w2,w15,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6_0 : LevelN true s18_T 6 s18_d_6_0 := levelStep_fast (nl := 155) (nx := s18_x_5) (decHints s18_P 515 [39213017321583584,11736542257862412721,8799472929575404034,1064732269677425584,275512054332263932,54319236259040187,14323070539567120412,4470342526675833015,144680345676160519,144680345676066048,5827922903625346562,144678180982112272,1948609611208720898,2237110827698032399,297181513718570753,17294087538666958301,1103931729765338896,14540169918517567733,1302103251392569594,2378507667655869474,360572185372262944,17663680697629541123,153740530330706577,3476796573854212624,1302105579296133856,9572417524613632,6105544586878992,2531060383108575267,2468254217394200577,3315498157328125442,1311112778551991809,9572554960278098,85570021952073792,4760922740794458688,16150523999458295826,16155221241648648244,4616207630903149361,3603445734478712880,2071674253782158111,4485056626281157084,8499168866984689]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_1 : List (List Nat) := [[w0,w1,w15,w4,w5],[w18,w0,w1,w2,w4,w5],[w119,w0,w1,w2,w4,w5],[w119,w0,w1,w4,w5],[w0,w11,w1,w2,w4,w5],[w0,w1,w2,w4,w120,w5],[w73,w0,w1,w2,w4,w5],[w3,w0,w1,w2,w4,w5],[w0,w136,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w39],[w74,w0,w1,w2,w4,w5],[w240,w0,w1,w2,w4,w5],[w0,w1,w37,w2,w4,w5],[w0,w1,w2,w4,w121,w5],[w33,w0,w1,w2,w4,w5],[w122,w0,w1,w2,w4,w5],[w0,w1,w182,w2,w4,w5],[w0,w1,w2,w4,w5,w24],[w34,w0,w1,w2,w4,w5],[w183,w0,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6_1 : LevelN true s18_T 6 s18_d_6_1 := levelStep_fast (nl := 155) (nx := s18_x_5) (decHints s18_P 545 [144184612447325360,7060729560020558143,3464094958824321244,4482558565192823359,5783452387883807279,7201275676445388816,4558734638775005712,9057629573689624,7129570892510511564,3448856487890927362,4603789136875171348,2314885593898740495,1814678172827332352,1391423562652207,4503806860596465,144765351644429073,2166249506857759989,17536457590514385683,7274439643132657732,1322984157251695360,135479163956004080,72884494708970512,17366061528838836481,3674990073298833588,4620909770470067996,1383452844217269583,16497668415970099987,17365886708686844160,17308128264239202325,5842067306367299621,661800451354394643,1081429201074336515,14047040731999498267,1102591647091344097,16227842760343822371,16213334623328022833,4680585124404158275,2526873301915934485,14056629508616684032,166904504633217525,1230430559177928706,17510560725158314259,3544688761695650642,14263816168068419891,807517628424782353,15415856718321628943,13262921755549315843,3544672462348415799,17]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6_2 : List (List Nat) := [[w0,w1,w2,w184,w4,w5],[w0,w1,w2,w4,w5,w8],[w49,w0,w1,w2,w4,w5],[w175,w0,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6_2 : LevelN true s18_T 6 s18_d_6_2 := levelStep_fast (nl := 155) (nx := s18_x_5) (decHints s18_P 110 [17721996994507509613,1230398939357708592,1238830613640843631,4657551248365624445,6265687082853807856,94610785425371441,16236623652056810721,4833260715129176626,1383831243905277201,787]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_d_6 : List (List Nat) := (s18_d_6_0 ++ (s18_d_6_1 ++ s18_d_6_2))
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := (LevelN_append s18_l_6_0 (LevelN_append s18_l_6_1 s18_l_6_2))
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 44 = s18_d_6.length := rfl
def s18_d_7 : List (List Nat) := [[w0,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 44) (nx := s18_x_6) (decHints s18_P 44 [13020952884867206022,13903123184334845370,935600676857920813,8965642440970873884,1129732312560131339,1827069]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 1517736233240892688
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[4,8,10],[0,2,5,6,9,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [16,256,1024]
def s19_QM : List Nat := [1,4,32,64,512,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 63 3 6 64 4161 262143 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 17583447147272270852
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,3,[2,3,1],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[2,10,12,14],[0,3,6,8,9])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,1024,4096,16384]
def s20_QM : List Nat := [1,8,64,256,512]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 31 4 5 32 33825 1048575 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 1519133849959074864
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (6124988953138320640,3,[2,1,4],false) := mkSlice (w := 8) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (18374966859414961920,5,[0,2,4,1],false) := mkSlice (w := 8) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (3472328296227680304,3,[4,0,3],true) := mkSlice (w := 4) s21_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (1080880403494997760,3,[0,4,1],false) := mkSlice (w := 8) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(23925738098196565,3,[1,2,4],false),(6124988953138320640,3,[2,1,4],false),(71777214294589695,5,[0,1,4,2],false),(18374966859414961920,5,[0,2,4,1],false),(14355442858917939,3,[0,4,2],false),(3472328296227680304,3,[4,0,3],true),(868082074056920076,3,[0,4,3],false),(1080880403494997760,3,[0,4,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_7
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(3,0,2)]),(3,[]),(2,[]),(4,[]),(5,[]),(6,[]),(7,[]),(3,[(0,0,2)]),(3,[(3,0,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[4,5,10,11,16,18,20,26,28],[0,1,2,3,6,7,8,9,12,13,14,15,17,19,21,22,23,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,32,1024,2048,65536,262144,1048576,67108864,268435456]
def s21_QM : List Nat := [1,2,4,8,64,128,256,512,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 11 11 4194303 9 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,262143]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,5,8,4,3,7,2,6,1,10,9,15,19,20,11,14],[16,21,22,12,13,18,28,56,17,24,33,55,82,23,26,27],[32,34,35,37,38,39,67,25,29,30,31,36,42,43,45,51],[53,54,57,58,61,62,63,64,80,81,83,84,85,86,87,90],[91,40,41,44,46,47,48,52,59,60,65,66,68,69,70,71],[72,73,74,75,76,77,78,79,88,89,92,93,94,95,96,97],[49,50,102,103,104,105,106,107,108,109,110,111,112,113,114,115],[126,127,128,129,131,132,136,137,141,142,146,147,149,150,154,155],[159,160,164,165,98,99,100,101,116,117,118,119,120,121,122,123],[124,125,130,133,134,135,138,139,140,143,144,145,148,151,152,153],[156,157,158,161,162,163]]
def s21_d_3 : List (List Nat) := [[w270,w1,w2,w8],[w271,w1,w2,w39],[w1,w272,w4,w5],[w240,w271,w1,w2],[w49,w273,w1,w2],[w274,w1,w2,w24],[w275,w2,w4,w5],[w183,w274,w1,w2],[w276,w180,w1,w2],[w49,w180,w277,w1],[w180,w1,w2,w278],[w180,w279,w2,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 12 = s21_d_3.length := rfl
def s21_d_4_0 : List (List Nat) := [[w180,w1,w280,w2,w4],[w0,w1,w2,w43,w8],[w180,w250,w1,w2,w4],[w0,w250,w1,w2,w8],[w180,w1,w2,w281,w4],[w49,w0,w1,w2,w85],[w180,w282,w1,w2,w4],[w49,w0,w282,w1,w2],[w180,w283,w2,w4,w5],[w284,w180,w2,w4,w5],[w180,w1,w152,w4,w5],[w153,w180,w1,w4,w5],[w285,w1,w2,w4,w5],[w284,w283,w2,w4,w5],[w1,w283,w152,w4,w5],[w283,w2,w152,w4,w5],[w283,w152,w4,w5],[w153,w1,w152,w4,w5],[w1,w286,w2,w4,w5],[w185,w1,w2,w4,w287]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_0 : LevelN true s21_T 4 s21_d_4_0 := levelStep_fast (nl := 12) (nx := s21_x_3) (decHints s21_P 6 [526464]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_1 : List (List Nat) := [[w288,w185,w1,w2,w4],[w270,w1,w2,w4,w5],[w185,w1,w2,w39,w8],[w289,w1,w2,w4,w5],[w185,w1,w290,w4,w5],[w185,w277,w1,w4,w5],[w240,w185,w1,w2,w8],[w273,w1,w2,w4,w5],[w49,w185,w1,w2,w24],[w291,w1,w2,w4,w5],[w185,w267,w2,w4,w5],[w185,w279,w2,w4,w5],[w49,w183,w185,w1,w2],[w271,w1,w2,w5],[w274,w1,w2,w5],[w180,w1,w292,w4,w5],[w180,w1,w293,w4,w5],[w180,w294,w2,w4,w5],[w180,w295,w2,w4,w5],[w1,w296,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_1 : LevelN true s21_T 4 s21_d_4_1 := levelStep_fast (nl := 12) (nx := s21_x_3) (decHints s21_P 14 [818260176657922875,188408597818331]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_2 : List (List Nat) := [[w297,w1,w2,w4,w5],[w180,w1,w2,w4,w287],[w288,w180,w1,w2,w4],[w180,w1,w2,w298,w4],[w35,w180,w1,w2,w4],[w180,w136,w1,w2,w8],[w49,w180,w1,w2,w39],[w74,w180,w1,w2,w8],[w180,w1,w290,w4,w5],[w180,w277,w1,w4,w5],[w49,w240,w180,w1,w2],[w49,w180,w1,w182,w2],[w180,w1,w2,w24,w8],[w34,w49,w180,w1,w2],[w180,w267,w2,w4,w5],[w180,w279,w2,w4,w5],[w183,w180,w1,w2,w8],[w180,w274,w1,w2,w5],[w180,w271,w1,w2,w5],[w1,w299,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_2 : LevelN true s21_T 4 s21_d_4_2 := levelStep_fast (nl := 12) (nx := s21_x_3) (decHints s21_P 14 [7722348566118370075,188478121511771]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_3 : List (List Nat) := [[w1,w300,w2,w4,w5],[w301,w1,w2,w4,w5],[w302,w1,w2,w4,w287],[w301,w1,w2,w4,w287],[w303,w288,w1,w2,w4],[w297,w288,w1,w2,w4],[w304,w1,w2,w4,w5],[w0,w1,w2,w245,w5],[w0,w1,w2,w305,w5],[w306,w0,w2,w4,w5],[w276,w0,w1,w2,w5],[w60,w1,w2,w5,w8],[w49,w60,w1,w2,w5],[w307,w1,w2,w5,w8],[w74,w0,w277,w4,w5],[w0,w1,w290,w5,w8],[w49,w0,w1,w290,w5],[w49,w0,w277,w1,w5],[w308,w0,w1,w4,w5],[w0,w1,w2,w278,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_3 : LevelN true s21_T 4 s21_d_4_3 := levelStep_fast (nl := 12) (nx := s21_x_3) (decHints s21_P 3 [7023387]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_4 : List (List Nat) := [[w209,w1,w2,w5,w8],[w49,w209,w1,w2,w5],[w49,w114,w1,w2,w5],[w34,w0,w279,w4,w5],[w0,w267,w2,w5,w8],[w49,w0,w267,w2,w5],[w0,w279,w2,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4_4 : LevelN true s21_T 4 s21_d_4_4 := levelStep_fast (nl := 12) (nx := s21_x_3) (decHints s21_P 1 [123]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4 : List (List Nat) := ((s21_d_4_0 ++ s21_d_4_1) ++ (s21_d_4_2 ++ (s21_d_4_3 ++ s21_d_4_4)))
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := (LevelN_append (LevelN_append s21_l_4_0 s21_l_4_1) (LevelN_append s21_l_4_2 (LevelN_append s21_l_4_3 s21_l_4_4)))
def s21_x_4 := toC16 s21_d_4
set_option maxHeartbeats 0 in
theorem s21_n_4 : 87 = s21_d_4.length := by decide +kernel
def s21_d_5_0 : List (List Nat) := [[w0,w1,w2,w4,w5,w222],[w223,w0,w1,w2,w4,w5],[w180,w16,w1,w2,w4,w5],[w185,w1,w75,w2,w4,w5],[w180,w1,w75,w2,w4,w5],[w74,w0,w75,w2,w4,w5],[w0,w1,w280,w2,w4,w5],[w77,w0,w1,w2,w4,w5],[w0,w1,w75,w2,w5,w8],[w49,w0,w1,w75,w2,w5],[w0,w1,w2,w4,w5,w309],[w0,w1,w310,w2,w4,w5],[w115,w180,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w43],[w0,w250,w1,w2,w4,w5],[w13,w185,w1,w2,w4,w5],[w13,w180,w1,w2,w4,w5],[w13,w0,w2,w4,w5,w39],[w13,w0,w1,w2,w5,w8],[w0,w1,w2,w4,w5,w251]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_0 : LevelN true s21_T 5 s21_d_5_0 := levelStep_fast (nl := 87) (nx := s21_x_4) (decHints s21_P 48 [12683176074498302048,5801551562014798851,11192935136264564875,2248456368]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_1 : List (List Nat) := [[w252,w0,w1,w2,w4,w5],[w180,w116,w1,w2,w4,w5],[w185,w1,w2,w25,w4,w5],[w180,w1,w2,w25,w4,w5],[w34,w0,w1,w25,w4,w5],[w0,w1,w2,w281,w4,w5],[w82,w0,w1,w2,w4,w5],[w0,w1,w2,w25,w5,w8],[w49,w0,w1,w2,w25,w5],[w0,w1,w2,w4,w5,w311],[w0,w1,w2,w312,w4,w5],[w117,w180,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w85],[w0,w282,w1,w2,w4,w5],[w10,w185,w1,w2,w4,w5],[w10,w180,w1,w2,w4,w5],[w10,w0,w1,w4,w5,w24],[w49,w10,w0,w1,w2,w5],[w0,w283,w2,w4,w5],[w284,w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_1 : LevelN true s21_T 5 s21_d_5_1 := levelStep_fast (nl := 87) (nx := s21_x_4) (decHints s21_P 56 [4614782290992038726,411798114367045667,6561101969769895387,3098494692820865195,8]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_2 : List (List Nat) := [[w0,w1,w152,w4,w5],[w153,w0,w1,w4,w5],[w180,w0,w1,w2,w4,w5],[w185,w1,w2,w4,w5,w118],[w180,w185,w1,w2,w4,w5],[w180,w185,w1,w2,w4],[w185,w1,w283,w2,w4,w5],[w185,w283,w2,w4,w5],[w284,w185,w1,w2,w4,w5],[w284,w185,w2,w4,w5],[w185,w1,w2,w152,w4,w5],[w185,w1,w152,w4,w5],[w153,w185,w1,w2,w4,w5],[w153,w185,w1,w4,w5],[w185,w1,w2,w194,w5],[w195,w185,w1,w2,w5],[w180,w1,w2,w4,w5],[w185,w7,w1,w2,w4,w5],[w185,w1,w2,w15,w4,w5],[w18,w185,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_2 : LevelN true s21_T 5 s21_d_5_2 := levelStep_fast (nl := 87) (nx := s21_x_4) (decHints s21_P 98 [611082314137497607,10932121621730869300,16937139574889537670,16999690131269272512,5533810908788339680,13527415161392705536,720587579212674016,17008422089189135934,41212]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_3 : List (List Nat) := [[w119,w185,w1,w2,w4,w5],[w185,w136,w1,w2,w4,w5],[w185,w1,w2,w4,w5,w39],[w74,w185,w1,w2,w4,w5],[w240,w185,w1,w2,w4,w5],[w185,w1,w182,w2,w4,w5],[w185,w1,w2,w4,w5,w24],[w34,w185,w1,w2,w4,w5],[w183,w185,w1,w2,w4,w5],[w185,w1,w2,w5,w8],[w49,w185,w1,w2,w5],[w180,w1,w2,w4,w5,w118],[w0,w1,w2,w5,w118,w8],[w49,w0,w1,w2,w5,w118],[w185,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w118],[w80,w180,w1,w2,w4,w5],[w180,w0,w1,w2,w198,w5],[w180,w155,w0,w1,w2,w5],[w180,w0,w1,w2,w5,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_3 : LevelN true s21_T 5 s21_d_5_3 := levelStep_fast (nl := 87) (nx := s21_x_4) (decHints s21_P 54 [10090892743132535818,728862916831124490,634928449874749485,10605322238202756382,9224642163384929798]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_4 : List (List Nat) := [[w49,w180,w0,w1,w2,w5],[w313,w180,w1,w2,w4,w5],[w180,w1,w314,w2,w4,w5],[w315,w180,w1,w2,w4,w5],[w180,w316,w1,w2,w4,w5],[w317,w180,w1,w2,w4,w5],[w180,w1,w2,w318,w4,w5],[w319,w180,w1,w2,w4,w5],[w180,w320,w1,w2,w4,w5],[w180,w1,w2,w198,w5],[w180,w155,w1,w2,w5],[w180,w7,w1,w2,w4,w5],[w180,w1,w2,w15,w4,w5],[w18,w180,w1,w2,w4,w5],[w119,w180,w1,w2,w4,w5],[w180,w136,w1,w2,w4,w5],[w180,w1,w2,w4,w5,w39],[w74,w180,w1,w2,w4,w5],[w240,w180,w1,w2,w4,w5],[w180,w1,w182,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_4 : LevelN true s21_T 5 s21_d_5_4 := levelStep_fast (nl := 87) (nx := s21_x_4) (decHints s21_P 55 [4281129912361511176,7353086621732821865,10724811690654394792,14657260127067685110,7629376012003605868,11364765]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_5 : List (List Nat) := [[w180,w1,w2,w4,w5,w24],[w34,w180,w1,w2,w4,w5],[w183,w180,w1,w2,w4,w5],[w180,w1,w2,w5,w8],[w49,w180,w1,w2,w5],[w0,w1,w199,w2,w4,w5],[w1,w199,w2,w4,w5],[w321,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w287],[w0,w1,w2,w4,w287],[w288,w0,w1,w2,w4,w5],[w288,w0,w1,w2,w4],[w53,w0,w1,w2,w4,w5],[w0,w1,w2,w298,w4,w5],[w35,w0,w1,w2,w4,w5],[w0,w1,w2,w15,w5,w8],[w49,w0,w1,w2,w15,w5],[w18,w0,w1,w2,w5,w8],[w49,w119,w0,w1,w2,w5],[w0,w1,w203,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_5 : LevelN true s21_T 5 s21_d_5_5 := levelStep_fast (nl := 87) (nx := s21_x_4) (decHints s21_P 87 [10385284234516092431,15626562551959686086,42363023903845323,8418106306991070589,17348145867434950946,14993171411369202257,9363308350059790868,11669748923487050015,3412010904634416]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_6 : List (List Nat) := [[w0,w136,w2,w4,w5,w39],[w0,w136,w1,w2,w5,w8],[w107,w1,w2,w4,w5],[w60,w0,w1,w2,w4,w5],[w60,w1,w2,w4,w5],[w0,w1,w2,w5,w39,w8],[w49,w0,w1,w2,w5,w39],[w0,w307,w1,w2,w4,w5],[w307,w1,w2,w4,w5],[w322,w1,w2,w4,w5],[w74,w240,w0,w2,w4,w5],[w74,w0,w1,w2,w5,w8],[w0,w262,w1,w2,w4,w5],[w0,w1,w290,w4,w5],[w0,w277,w1,w4,w5],[w240,w0,w1,w2,w5,w8],[w49,w240,w0,w1,w2,w5],[w0,w1,w2,w208,w4,w5],[w0,w1,w182,w4,w5,w24],[w49,w0,w1,w182,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_6 : LevelN true s21_T 5 s21_d_5_6 := levelStep_fast (nl := 87) (nx := s21_x_4) (decHints s21_P 59 [2019310691347712989,1108163718359350269,67852911389966352,2463735145915992280,18239333365560774413,11372137783822651936,2906717727]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_7 : List (List Nat) := [[w323,w1,w2,w4,w5],[w209,w0,w1,w2,w4,w5],[w209,w1,w2,w4,w5],[w0,w1,w2,w5,w24,w8],[w49,w0,w1,w2,w5,w24],[w0,w114,w1,w2,w4,w5],[w114,w1,w2,w4,w5],[w324,w1,w2,w4,w5],[w34,w183,w0,w1,w4,w5],[w34,w49,w0,w1,w2,w5],[w0,w325,w1,w2,w4,w5],[w0,w267,w2,w4,w5],[w0,w279,w2,w4,w5],[w183,w0,w1,w2,w5,w8],[w49,w183,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5_7 : LevelN true s21_T 5 s21_d_5_7 := levelStep_fast (nl := 87) (nx := s21_x_4) (decHints s21_P 53 [13686990187430174720,212338724681044216,13250206557036544,1239319135200415693,17384722697666174749,15074377793119989538,2]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5 : List (List Nat) := (((s21_d_5_0 ++ s21_d_5_1) ++ (s21_d_5_2 ++ s21_d_5_3)) ++ ((s21_d_5_4 ++ s21_d_5_5) ++ (s21_d_5_6 ++ s21_d_5_7)))
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := (LevelN_append (LevelN_append (LevelN_append s21_l_5_0 s21_l_5_1) (LevelN_append s21_l_5_2 s21_l_5_3)) (LevelN_append (LevelN_append s21_l_5_4 s21_l_5_5) (LevelN_append s21_l_5_6 s21_l_5_7)))
def s21_x_5 := toC16 s21_d_5
set_option maxHeartbeats 0 in
theorem s21_n_5 : 155 = s21_d_5.length := by decide +kernel
def s21_d_6_0 : List (List Nat) := [[w16,w0,w1,w2,w4,w5],[w0,w1,w75,w2,w4,w5],[w115,w0,w1,w2,w4,w5],[w13,w0,w1,w2,w4,w5],[w116,w0,w1,w2,w4,w5],[w0,w1,w2,w25,w4,w5],[w117,w0,w1,w2,w4,w5],[w10,w0,w1,w2,w4,w5],[w185,w0,w1,w2,w4,w5],[w185,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w118],[w80,w0,w1,w2,w4,w5],[w180,w0,w1,w2,w4,w5],[w180,w1,w2,w4,w5],[w0,w7,w1,w2,w4,w5],[w0,w1,w2,w15,w4,w5],[w18,w0,w1,w2,w4,w5],[w119,w0,w1,w2,w4,w5],[w0,w136,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_0 : LevelN true s21_T 6 s21_d_6_0 := levelStep_fast (nl := 155) (nx := s21_x_5) (decHints s21_P 608 [265769840926527488,1225261164984799371,2689312326660961617,12133500410606659,8864966655036379216,1154347033243750400,75648509143167511,360290015058904001,148549432626131457,18096061575965727744,15223353968262467948,73465015256452208,16165405906165777463,3459086770057105441,4404556173759292228,17662566948227053839,2307205305780469842,12708317229347781647,491701862197640196,15055689122319216832,17297441958135664143,1295854377308717296,5904406046162678303,10516092081774130719,17081548707292379679,1521022354539441418,16159833559506822949,3765889379093975281,1088754216194810096,4921624269393319186,14178106480670227999,12736295841601541829,17434858304064913868,17595338284913061935,14722101932896964500,17955714237507632304,18244014999589197474,17383617481220396770,15343926930420241955,8282435409042007281,6850312670341701905,16222306647858550256,17608798570472870225,3697756706589650721,6049853778825528404,1388292932537484863,8147593475730306325,4913731896275465205,2455053537142843171,5904508691201075026,3550034089665960751,13497749814112097555,10804232672461911583,5921760255889745397,4859032933973842]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_1 : List (List Nat) := [[w74,w0,w1,w2,w4,w5],[w240,w0,w1,w2,w4,w5],[w0,w1,w182,w2,w4,w5],[w0,w1,w2,w4,w5,w24],[w34,w0,w1,w2,w4,w5],[w183,w0,w1,w2,w4,w5],[w0,w1,w2,w5,w8],[w49,w0,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6_1 : LevelN true s21_T 6 s21_d_6_1 := levelStep_fast (nl := 155) (nx := s21_x_5) (decHints s21_P 255 [1285197227810840336,8210444000000418161,136230861062741295,2692975921493728863,9363286219779551343,5761218129176108591,1521987502951460608,5703566151888548386,4585220839889117729,8390051551513081600,17831757873405039959,6265072386143702836,3612209158704735855,5914346846897513284,542385121497772578,8320302392580437361,6135024328056730692,9347367224330220146,4681770940471298268,4550675578260177727,5702090339821532154,12700186009510825763,71724102455132418,1747139640621486320,7274526318179327039,2127]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6 : List (List Nat) := (s21_d_6_0 ++ s21_d_6_1)
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := (LevelN_append s21_l_6_0 s21_l_6_1)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 28 = s21_d_6.length := rfl
def s21_d_7 : List (List Nat) := [[w0,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 28) (nx := s21_x_6) (decHints s21_P 44 [12383591704456563515,16946055198103254083,17067574153337126092,971771445774605564,1237552195]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def stop_T : Nat := 364510898251860104
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,32,40),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395255531667456,5,[2,3,4,0],false) := mkSlice (w := 34) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14355442858917939,3,[2,4,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348813882916864,4,[0,4,2,3],true) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (2459565876494606882,5,[2,3,4,5],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689348814741910323,6,[2,3,0,5,4],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (14699973487531969536,5,[2,5,4,0],false) := mkSlice (w := 10) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148914689804861440,4,[4,1,3,2],true) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (2863311530,3,[2,4,1],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (11068046444225730969,7,[2,3,5,4,0],false) := mkEqSlice (src := 0) (dst := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1229782938247303441,4,[2,3,5,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3435973836,3,[2,4,0],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (187647121205930,3,[3,5,1],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (217020518514230019,4,[3,0,5,4],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (868082074056920076,4,[3,5,0,4],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1095216660735,3,[1,0,5],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (281470681808895,5,[3,1,5,0],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (16557098929935,5,[3,1,5,0],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (264913582878960,5,[3,1,5,0],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1085102592571150095,8,[3,5,1,0,4],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (14714328930390887475,8,[2,1,0,4,5],false) := mkEqSlice (src := 1) (dst := 3) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (71777214294589695,6,[2,1,4,0,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18374687579166474495,8,[2,3,1,0,5],false) := mkEqSlice (src := 3) (dst := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (23925738098196565,4,[2,1,5,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (12249977906276641280,4,[5,2,4,1],false) := mkSlice (w := 9) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (4278255360,4,[2,0,1,4],false) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (71777214277877760,4,[0,1,4,2],true) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (12273903644374837845,8,[2,0,5,1,4],false) := mkEqSlice (src := 0) (dst := 3) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (11574427654092267680,4,[4,3,5,1],false) := mkSlice (w := 5) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (723401728380766730,4,[3,5,1,4],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (47851476196393130,4,[2,4,1,5],false) := mkSlice (w := 1) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (16711935,4,[2,0,1,4],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (67555025218437360,4,[4,1,0,5],false) := mkSlice (w := 4) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (4222189076152335,4,[1,0,5,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395255531667456,5,[2,3,4,0],false),(14355442858917939,3,[2,4,5],false),(3689348813882916864,4,[0,4,2,3],true),(2459565876494606882,5,[2,3,4,5],false),(3689348814741910323,6,[2,3,0,5,4],false),(14699973487531969536,5,[2,5,4,0],false),(6148914689804861440,4,[4,1,3,2],true),(2863311530,3,[2,4,1],false),(11068046444225730969,7,[2,3,5,4,0],false),(1229782938247303441,4,[2,3,5,4],false),(3435973836,3,[2,4,0],false),(187647121205930,3,[3,5,1],false),(217020518514230019,4,[3,0,5,4],false),(868082074056920076,4,[3,5,0,4],false),(1095216660735,3,[1,0,5],false),(281470681808895,5,[3,1,5,0],false),(16557098929935,5,[3,1,5,0],false),(264913582878960,5,[3,1,5,0],false),(1085102592571150095,8,[3,5,1,0,4],false),(14714328930390887475,8,[2,1,0,4,5],false),(71777214294589695,6,[2,1,4,0,5],false),(18374687579166474495,8,[2,3,1,0,5],false),(23925738098196565,4,[2,1,5,4],false),(12249977906276641280,4,[5,2,4,1],false),(4278255360,4,[2,0,1,4],false),(71777214277877760,4,[0,1,4,2],true),(12273903644374837845,8,[2,0,5,1,4],false),(11574427654092267680,4,[4,3,5,1],false),(723401728380766730,4,[3,5,1,4],false),(47851476196393130,4,[2,4,1,5],false),(16711935,4,[2,0,1,4],false),(67555025218437360,4,[4,1,0,5],false),(4222189076152335,4,[1,0,5,4],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(2,[]),(3,[(3,1,3)]),(3,[(0,0,2)]),(4,[(3,0,4)]),(5,[]),(3,[(0,1,3)]),(6,[]),(4,[(3,1,3)]),(7,[]),(8,[(3,0,3)]),(8,[(0,0,3)]),(6,[(1,1,2)]),(9,[(3,1,2)]),(10,[]),(5,[(3,0,2)]),(11,[]),(3,[]),(0,[(3,0,2)]),(0,[]),(5,[(0,0,2)]),(12,[]),(13,[]),(14,[]),(3,[(3,0,2)]),(15,[(0,1,3)]),(13,[(0,0,1)]),(16,[(0,1,3)]),(17,[(0,1,3)]),(18,[(1,2,4)]),(17,[(3,0,2)]),(4,[]),(18,[]),(18,[(2,2,4),(0,0,1)]),(17,[(0,0,2)]),(16,[(3,0,2)]),(19,[(3,0,3),(0,1,2)]),(18,[(0,2,3),(1,5,4)]),(16,[]),(8,[]),(20,[(2,1,2)]),(0,[(3,1,3)]),(5,[(3,1,3)]),(20,[(1,1,2)]),(21,[]),(22,[]),(16,[(0,0,2)]),(18,[(0,1,3),(2,3,4)]),(23,[]),(18,[(0,0,1),(2,3,4)]),(18,[(3,0,1),(2,3,4)]),(24,[]),(9,[]),(18,[(0,1,3),(1,5,4)]),(18,[(0,1,3),(1,3,4)]),(25,[]),(26,[(2,1,4),(3,1,2)]),(19,[]),(26,[(2,1,4),(1,3,4)]),(18,[(1,2,4),(1,3,4)]),(18,[(2,1,2),(0,0,1)]),(18,[(0,0,1),(1,3,4)]),(18,[(3,0,1),(1,3,4)]),(18,[(0,1,3),(3,5,2)]),(18,[(3,0,1),(0,1,3)]),(18,[(2,2,4)]),(18,[(0,1,3),(2,5,4)]),(5,[(0,1,3)]),(18,[(2,2,4),(0,1,3)]),(18,[(0,1,3),(1,2,4)]),(26,[(3,0,4),(3,1,2)]),(18,[(0,1,3),(2,1,4)]),(18,[(0,1,3),(1,1,4)]),(20,[(1,2,4)]),(26,[(2,3,4),(3,0,4)]),(18,[(3,1,3),(3,0,1)]),(0,[(0,1,3)]),(18,[(3,0,1),(2,2,4)]),(26,[(2,3,4),(0,0,4)]),(18,[(0,0,1),(1,2,4)]),(18,[(3,0,1),(1,2,4)]),(21,[(3,1,2)]),(18,[(0,0,1),(1,1,2)]),(19,[(3,0,3),(0,1,4)]),(21,[(3,1,4),(3,0,1)]),(18,[(2,1,4),(0,0,1)]),(18,[(0,0,1),(1,1,4)]),(19,[(0,0,3),(0,1,4)]),(21,[(3,1,2),(3,1,4)]),(26,[(3,1,2),(0,0,4)]),(27,[]),(28,[]),(24,[(0,1,2)]),(17,[]),(18,[(0,2,3),(3,5,1)]),(26,[]),(19,[(0,1,2)]),(18,[(0,2,3),(0,0,3)]),(18,[(0,2,3),(0,1,3)]),(18,[(0,2,3),(1,0,2)]),(18,[(0,2,3),(1,2,4)]),(18,[(2,1,2),(0,2,3)]),(18,[(3,0,1),(0,2,3)]),(18,[(0,2,3),(0,0,1)]),(17,[(2,1,3)]),(18,[(2,2,3),(1,5,1)]),(20,[]),(18,[(2,2,3),(3,5,1)]),(29,[]),(18,[(2,2,3),(0,0,3)]),(18,[(2,2,3),(0,1,3)]),(26,[(1,3,4)]),(18,[(2,2,3),(1,1,2)]),(19,[(3,0,3)]),(26,[(3,0,4)]),(18,[(2,2,3),(0,0,1)]),(18,[(3,0,1),(2,2,3)]),(30,[]),(21,[(3,1,4)]),(18,[(0,0,3),(3,5,1)]),(18,[(0,0,3),(1,0,2)]),(21,[(1,1,2)]),(26,[(2,3,4)]),(18,[(3,0,1),(0,0,3)]),(18,[(0,0,1),(1,0,3)]),(18,[(1,0,3),(0,5,1)]),(18,[(2,3,4)]),(31,[]),(18,[(1,3,4),(1,1,4)]),(18,[(1,3,4),(0,5,1)]),(18,[(1,3,4)]),(18,[(0,1,3),(1,5,2)]),(18,[(0,1,3),(1,1,2)]),(18,[(2,1,2),(0,1,3)]),(18,[(0,1,3),(0,0,1)]),(18,[(0,1,3),(1,0,1)]),(26,[(3,1,2)]),(18,[(1,1,3),(0,5,2)]),(18,[(1,1,3),(2,5,2)]),(18,[(1,1,3),(2,5,0)]),(32,[]),(18,[(3,1,3),(3,5,0)]),(18,[(3,1,3),(1,5,4)]),(18,[(3,1,3),(2,2,4)]),(18,[(0,1,3)]),(20,[(3,2,4)]),(18,[(3,1,3),(2,1,4)]),(18,[(2,1,3),(0,0,1)]),(18,[(3,0,1),(2,1,3)]),(18,[(1,0,2),(2,5,3)]),(18,[(2,2,4),(1,0,2)]),(18,[(1,0,2),(2,5,4)]),(18,[(1,2,4),(0,5,3)]),(18,[(1,2,4),(2,5,3)]),(18,[(2,2,4),(1,2,4)]),(16,[(2,1,3)]),(18,[(2,2,4),(3,5,1)]),(18,[(2,2,4),(1,1,2)]),(19,[(2,1,3)]),(18,[(2,2,4),(2,1,2)]),(21,[(3,1,2),(1,1,2)]),(26,[(2,3,4),(0,1,2)]),(18,[(2,2,4),(1,0,1)]),(18,[(0,1,2)]),(18,[(1,1,2),(0,5,3)]),(18,[(1,1,2),(2,5,3)]),(18,[(1,1,2),(2,5,0)]),(18,[(1,1,2),(2,5,4)]),(18,[(3,1,2),(3,5,0)]),(18,[(3,1,2),(1,5,4)]),(18,[(3,1,2)]),(18,[(2,1,2),(3,5,3)]),(18,[(2,1,2),(1,5,4)]),(19,[(0,1,4)]),(18,[(2,0,4)]),(26,[(3,0,4),(0,1,2)]),(21,[(3,0,1)]),(18,[(3,0,1)]),(18,[(0,0,1)]),(18,[(2,1,4)]),(18,[(1,1,4)]),(18,[(0,0,1),(3,5,3)]),(18,[(0,0,1),(3,5,2)]),(18,[(3,0,1),(0,0,1)]),(21,[(0,1,4)]),(18,[(1,0,1),(2,5,4)]),(18,[(2,0,1),(3,5,3)]),(18,[(3,0,1),(1,5,4)]),(18,[(2,1,4),(3,0,1)]),(18,[(1,1,4),(0,5,3)]),(18,[(1,1,4),(2,5,0)]),(18,[(2,1,4),(3,5,3)]),(18,[(2,1,4),(3,5,2)]),(18,[(0,2,3)]),(18,[(1,2,3)]),(18,[(3,2,3)]),(18,[(2,2,3)]),(18,[(0,0,3)]),(18,[(1,0,3)]),(26,[(2,1,4)]),(18,[(1,1,3)]),(18,[(3,1,3)]),(21,[(2,3,4)]),(18,[(2,1,3)]),(18,[(0,0,2)]),(18,[(1,0,2)]),(18,[(1,1,2)]),(18,[(2,1,2)]),(18,[(1,0,4)]),(26,[(0,1,2)]),(18,[(1,0,1)]),(18,[(2,0,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[7,11,15,16,25,26,27,32,33,35,36,37,39,49,50,51,56,58],[0,1,4,5,6,8,9,10,13,14,20,22,23,29,31,34,38,40,42,43,44,45,47,52,53,55,57,59,60,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [128,2048,32768,65536,33554432,67108864,134217728,4294967296,8589934592,34359738368,68719476736,137438953472,549755813888,562949953421312,1125899906842624,2251799813685248,72057594037927936,288230376151711744]
def stop_QM : List Nat := [1,2,16,32,64,256,512,1024,8192,16384,1048576,4194304,8388608,536870912,2147483648,17179869184,274877906944,1099511627776,4398046511104,8796093022208,17592186044416,35184372088832,140737488355328,4503599627370496,9007199254740992,36028797018963968,144115188075855872,576460752303423488,1152921504606846976,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 213 213 2147483647 18 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,262143]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[6,18,20,39,32,19,24,31,2,3,15,53,33,47,41,9],[94,46,25,7,52,30,16,17,34,5,66,96,45,8,0,10],[107,14,35,58,56,1,36,109,49,68,78,91,82,43,128,23],[26,44,28,4,65,179,105,74,118,141,178,123,216,61,54,29],[213,215,217,234,246,40,64,42,70,214,218,229,240,241,21,257],[263,83,92,221,223,226,228,230,232,235,239,242,248,251,264,265],[267,268,76,86,219,220,222,225,227,236,238,250,259,262,266,404],[415,145,224,243,245,247,249,252,270,287,289,297,342,408,413,443],[115,231,233,237,244,260,269,271,282,285,288,306,325,348,349,350],[397,402,431,432,434,441,442,453,499,89,144,164,253,254,255,258],[261,276,279,286,290,295,301,307,309,310,311,312,330,332,339,351],[358,360,364,365,366,375,376,380,387,391,392,398,401,410,414,416],[417,418,424,426,427,440,448,451,465,117,119,256,272,38,275,277],[280,281,51,284,292,296,300,304,314,317,321,322,324,328,329,334],[335,337,338,340,341,343,344,345,346,347,357,362,367,369,370,373],[374,381,384,386,388,390,395,396,411,412,419,420,433,435,437,445],[450,456,460,461,462,466,472,480,484,500,501]]
def stop_d_3 : List (List Nat) := [[w326,w183,w0,w327],[w328,w183,w0,w329],[w330,w331,w182,w118],[w330,w332,w333,w39],[w330,w334,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 5 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w6,w182,w120,w222,w335],[w336,w333,w182,w4,w222],[w330,w333,w1,w182,w222],[w336,w0,w182,w327,w222],[w326,w183,w0,w4,w335],[w326,w0,w2,w327,w5],[w0,w337,w182,w327,w5],[w183,w0,w337,w327,w5],[w330,w183,w333,w1,w43],[w183,w0,w327,w43,w338],[w328,w0,w2,w327,w43],[w328,w183,w0,w339,w4],[w183,w340,w333,w1,w5],[w340,w333,w1,w182,w5],[w183,w0,w329,w5,w338],[w328,w183,w13,w0,w327],[w0,w182,w329,w5,w338],[w328,w0,w2,w329,w5],[w331,w182,w4,w118,w335],[w330,w331,w2,w5,w118]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 5) (nx := stop_x_3) (decHints stop_P 8 [1144183753899369743,101671166]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w332,w333,w4,w39,w335],[w330,w333,w182,w118,w39],[w330,w333,w1,w341,w5],[w330,w332,w333,w1,w5],[w332,w107,w4,w39,w335],[w332,w0,w327,w39,w335],[w330,w332,w0,w39,w335],[w80,w330,w331,w2,w5],[w80,w330,w183,w333,w39],[w330,w342,w343,w0,w182],[w342,w344,w0,w2,w5],[w345,w0,w4,w346,w335],[w0,w347,w4,w346,w335],[w330,w331,w0,w182,w5],[w330,w183,w331,w0,w5],[w330,w333,w0,w348,w5],[w330,w349,w333,w0,w5],[w330,w183,w350,w0,w5],[w330,w183,w351,w333,w5],[w352,w330,w183,w333,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 5) (nx := stop_x_3) (decHints stop_P 5 [27287546692169999]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w330,w333,w2,w5,w353],[w330,w351,w333,w182,w5],[w354,w107,w4,w39,w335],[w349,w107,w4,w222,w335],[w74,w328,w183,w0,w327],[w355,w0,w2,w356,w5],[w74,w357,w183,w358,w4],[w359,w0,w2,w356,w5],[w0,w348,w327,w5,w360],[w349,w0,w327,w5,w360],[w74,w357,w349,w0,w327],[w74,w357,w361,w0,w327],[w357,w0,w2,w356,w362],[w328,w183,w0,w279,w327],[w328,w363,w183,w0,w327],[w364,w183,w0,w1,w327],[w183,w0,w1,w327,w365],[w366,w355,w183,w0,w1],[w328,w367,w0,w1,w327],[w368,w0,w2,w5,w369]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 5) (nx := stop_x_3) (decHints stop_P 3 [63162127]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2))
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 60 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w6,w2,w120,w5,w222,w335],[w6,w1,w182,w4,w222,w335],[w107,w1,w182,w4,w222,w335],[w336,w333,w2,w4,w5,w222],[w333,w1,w182,w4,w222,w335],[w330,w333,w1,w2,w5,w222],[w0,w182,w4,w120,w222,w335],[w370,w0,w2,w4,w222,w335],[w0,w182,w4,w222,w39,w335],[w336,w0,w182,w4,w222,w335],[w336,w0,w2,w327,w5,w222],[w0,w1,w182,w327,w222,w335],[w330,w0,w1,w182,w222,w335],[w183,w371,w0,w1,w327,w5],[w371,w0,w1,w182,w327,w5],[w336,w16,w333,w182,w4,w5],[w183,w336,w16,w333,w4,w5],[w330,w183,w16,w333,w1,w5],[w330,w16,w333,w1,w182,w5],[w326,w0,w2,w4,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 27 [18307098367399478543,13320179665313266016,17370111638201499326,1112659656019676944,15]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w0,w337,w182,w4,w5,w335],[w183,w0,w337,w4,w5,w335],[w0,w337,w2,w327,w5],[w183,w336,w16,w0,w327,w5],[w336,w16,w0,w182,w327,w5],[w372,w0,w1,w2,w327,w5],[w183,w6,w1,w4,w43,w335],[w183,w333,w1,w4,w43,w335],[w330,w333,w1,w2,w5,w43],[w183,w0,w4,w43,w335,w338],[w0,w2,w327,w5,w43,w338],[w328,w0,w2,w4,w43,w335],[w183,w0,w1,w327,w43,w335],[w330,w183,w0,w1,w43,w335],[w0,w339,w182,w4,w5,w338],[w183,w0,w339,w4,w5,w338],[w328,w0,w339,w2,w4,w5],[w183,w0,w339,w1,w327,w5],[w330,w183,w0,w339,w1,w5],[w0,w339,w1,w182,w327,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 39 [14035661796492245295,1118234904341170362,1223061150836429567,18099879001469196319,17951331592491430000,18086702119480991666,474995]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w330,w0,w339,w1,w182,w5],[w0,w373,w339,w1,w182,w5],[w183,w0,w373,w339,w1,w5],[w374,w0,w339,w1,w182,w5],[w374,w183,w0,w339,w1,w5],[w185,w1,w2,w329,w5,w335],[w330,w183,w13,w333,w1,w5],[w340,w333,w1,w2,w5],[w330,w13,w333,w1,w182,w5],[w375,w333,w1,w2,w4,w5],[w183,w13,w0,w327,w5,w338],[w328,w183,w13,w0,w4,w335],[w0,w2,w329,w5,w338],[w13,w0,w182,w327,w5,w338],[w328,w13,w0,w2,w327,w5],[w183,w0,w1,w329,w5,w335],[w183,w340,w0,w1,w5,w335],[w117,w1,w2,w329,w5,w335],[w0,w1,w182,w329,w5,w335],[w340,w0,w1,w182,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 43 [11139310767088402655,18099917399141841439,12823788538247716770,14991912215773241227,17891478413514868875,2288390528035725249,18230817320160178681,663297]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w331,w2,w4,w5,w118,w335],[w333,w182,w4,w118,w39,w335],[w330,w333,w2,w5,w118,w39],[w330,w183,w333,w1,w5,w118],[w330,w333,w1,w182,w5,w118],[w333,w1,w182,w4,w118,w376],[w107,w182,w4,w118,w39,w335],[w0,w182,w327,w118,w39,w335],[w330,w0,w182,w118,w39,w335],[w330,w183,w0,w1,w5,w377],[w0,w1,w182,w327,w118,w376],[w330,w0,w1,w182,w5,w377],[w336,w0,w1,w378,w327,w5],[w80,w331,w2,w4,w5,w335],[w80,w183,w333,w4,w39,w335],[w80,w330,w333,w2,w5,w39],[w80,w330,w183,w333,w1,w5],[w80,w357,w183,w333,w1,w4],[w80,w330,w333,w1,w182,w5],[w80,w183,w107,w4,w39,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 24 [17874634047306724943,5756436020832243665,8426551501896282872,17446913010987823647,213405665]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w80,w379,w2,w4,w5,w39],[w80,w0,w348,w4,w39,w335],[w80,w183,w0,w327,w39,w335],[w80,w330,w183,w0,w39,w335],[w80,w357,w183,w0,w1,w327],[w0,w380,w182,w4,w346,w335],[w381,w0,w380,w4,w5,w335],[w343,w0,w380,w182,w4,w335],[w330,w183,w333,w0,w380,w5],[w330,w333,w0,w380,w182,w5],[w382,w0,w182,w4,w5,w335],[w382,w183,w0,w4,w5,w335],[w183,w0,w383,w4,w5,w335],[w0,w2,w4,w384,w346,w335],[w343,w0,w2,w4,w384,w335],[w342,w0,w182,w4,w346,w335],[w381,w342,w0,w4,w5,w335],[w342,w343,w0,w182,w4,w335],[w330,w342,w343,w0,w2,w5],[w330,w183,w342,w333,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 14 [2449711850730347697,829204623193029]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w330,w342,w0,w2,w385,w5],[w330,w342,w333,w0,w182,w5],[w386,w2,w4,w5,w384,w335],[w0,w182,w4,w5,w384,w335],[w183,w0,w4,w5,w384,w335],[w0,w387,w4,w5,w384,w335],[w388,w0,w4,w5,w384,w335],[w183,w389,w0,w4,w5,w335],[w183,w342,w0,w327,w5,w335],[w330,w183,w342,w0,w5,w335],[w342,w0,w182,w327,w5,w335],[w330,w342,w0,w182,w5,w335],[w330,w381,w333,w0,w1,w5],[w330,w333,w0,w1,w182,w346],[w0,w182,w4,w346,w39,w335],[w74,w0,w182,w4,w346,w335],[w0,w182,w4,w346,w390,w335],[w381,w0,w4,w5,w390,w335],[w391,w0,w182,w4,w346,w335],[w391,w381,w0,w4,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 9 [17964632395812352047,20824678669]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w0,w1,w182,w327,w346,w335],[w330,w0,w1,w182,w346,w335],[w330,w343,w333,w0,w1,w182],[w344,w333,w0,w1,w2,w5],[w331,w0,w379,w2,w4,w5],[w331,w0,w182,w4,w5,w335],[w183,w331,w0,w4,w5,w335],[w330,w331,w0,w2,w5],[w357,w331,w0,w2,w4,w5],[w330,w183,w333,w0,w5,w39],[w330,w333,w0,w182,w5,w39],[w0,w392,w182,w4,w5,w335],[w183,w0,w392,w4,w5,w335],[w0,w392,w2,w327,w5,w335],[w330,w0,w392,w2,w5,w335],[w0,w392,w2,w4,w5,w376],[w357,w0,w392,w2,w4,w5],[w74,w330,w183,w333,w0,w5],[w74,w357,w183,w333,w0,w4],[w74,w330,w333,w0,w182,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 23 [4580431642925199407,17946582818941443754,1121662524923654051,81524667384]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w74,w393,w333,w0,w2,w5],[w394,w183,w333,w0,w1,w5],[w328,w183,w333,w0,w1,w4],[w394,w333,w0,w1,w182,w5],[w330,w183,w333,w325,w1,w5],[w330,w183,w395,w333,w1,w5],[w183,w350,w0,w4,w5,w335],[w330,w183,w333,w0,w267,w5],[w183,w0,w396,w4,w5,w335],[w330,w183,w333,w0,w279,w5],[w397,w183,w333,w0,w1,w5],[w330,w183,w333,w398,w1,w5],[w330,w183,w399,w333,w1,w5],[w393,w183,w333,w0,w1,w5],[w330,w351,w333,w2,w5],[w352,w330,w333,w1,w2,w5],[w330,w333,w398,w1,w182,w5],[w330,w399,w333,w1,w182,w5],[w330,w400,w333,w0,w1,w5],[w393,w333,w0,w1,w182,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 13 [17972955657867096127,2809190164661205270]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w74,w357,w0,w2,w401,w5],[w74,w183,w0,w4,w402,w335],[w403,w74,w330,w183,w0,w5],[w403,w74,w357,w183,w0,w4],[w74,w330,w404,w0,w2,w5],[w403,w74,w330,w0,w182,w5],[w183,w0,w279,w405,w5,w335],[w403,w330,w183,w0,w279,w5],[w330,w404,w183,w0,w1,w5],[w330,w404,w0,w1,w182,w5],[w183,w101,w279,w4,w5,w335],[w107,w379,w2,w4,w5],[w349,w107,w0,w4,w5,w335],[w107,w0,w348,w4,w5,w335],[w107,w182,w4,w222,w39,w335],[w406,w183,w107,w4,w39,w335],[w349,w107,w4,w5,w335],[w107,w348,w4,w5,w335],[w407,w2,w5,w43,w39,w335],[w379,w2,w4,w5,w43,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 33 [13599359124107412422,3958839130910604988,6035887487010430411,298523829]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w60,w331,w379,w2,w4,w5],[w349,w60,w4,w5,w335],[w60,w348,w4,w5,w335],[w357,w408,w0,w2,w4,w5],[w408,w0,w2,w5,w362,w335],[w183,w0,w1,w327,w5,w360],[w0,w1,w182,w327,w5,w360],[w74,w409,w182,w4,w5,w335],[w74,w183,w409,w4,w5,w335],[w74,w183,w0,w327,w5,w338],[w74,w394,w183,w0,w5,w335],[w74,w328,w183,w0,w4,w335],[w0,w2,w327,w356,w5,w338],[w74,w0,w182,w327,w5,w338],[w74,w355,w0,w2,w327,w5],[w74,w328,w0,w2,w327,w5],[w74,w394,w0,w182,w5,w335],[w74,w183,w336,w0,w327,w5],[w336,w0,w2,w327,w356,w5],[w74,w336,w0,w182,w327,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 41 [14390064826222623266,6941609779305100227,2250740167738639626,14213906086511442100,5949523]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w74,w357,w183,w0,w1,w327],[w0,w259,w4,w356,w5,w335],[w74,w330,w0,w259,w327,w5],[w0,w259,w327,w356,w5,w335],[w358,w2,w4,w261,w5,w335],[w0,w2,w327,w261,w5,w410],[w74,w358,w182,w4,w5,w335],[w74,w183,w358,w4,w5,w335],[w74,w357,w358,w2,w4,w5],[w74,w0,w182,w327,w5,w410],[w74,w411,w0,w182,w5,w335],[w74,w183,w0,w327,w5,w410],[w74,w411,w183,w0,w5,w335],[w74,w357,w183,w0,w4,w410],[w0,w2,w327,w356,w5,w410],[w74,w359,w0,w2,w327,w5],[w74,w357,w0,w2,w412,w5],[w0,w348,w4,w5,w360,w335],[w74,w0,w182,w327,w5,w360],[w349,w0,w4,w5,w360,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 21 [14218214853512104789,18036788282431128051,39537041929892]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w74,w183,w0,w327,w5,w360],[w74,w357,w183,w0,w4,w360],[w0,w2,w327,w356,w5,w360],[w74,w413,w349,w4,w5,w335],[w74,w349,w0,w327,w5,w335],[w74,w330,w349,w0,w5,w335],[w74,w357,w349,w0,w4,w335],[w74,w357,w183,w0,w327,w335],[w74,w357,w183,w0,w327],[w74,w414,w183,w0,w4,w335],[w74,w357,w330,w183,w0,w335],[w74,w357,w361,w0,w4,w335],[w0,w2,w356,w5,w8,w335],[w0,w260,w4,w356,w5,w335],[w79,w0,w2,w356,w5,w335],[w330,w0,w2,w356,w5,w335],[w0,w2,w4,w356,w5,w376],[w357,w0,w2,w4,w356,w5],[w74,w415,w0,w2,w327,w5],[w74,w330,w0,w260,w327,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 20 [14204111279700595263,3415528552636830195,1664032355]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w74,w0,w2,w327,w5,w416],[w0,w260,w327,w356,w5,w335],[w417,w0,w2,w356,w5,w335],[w0,w2,w356,w5,w362,w335],[w418,w0,w2,w327,w356,w5],[w0,w2,w327,w356,w5,w376],[w357,w0,w2,w327,w356,w5],[w419,w357,w0,w2,w327,w5],[w74,w357,w0,w2,w327,w362],[w74,w368,w0,w2,w327,w5],[w74,w0,w182,w4,w416,w335],[w74,w330,w0,w182,w416,w335],[w0,w1,w182,w4,w420,w335],[w409,w1,w182,w4,w420,w335],[w421,w409,w1,w4,w5,w335],[w422,w409,w1,w182,w4,w335],[w183,w409,w279,w4,w5,w335],[w183,w0,w279,w327,w5,w338],[w394,w183,w0,w279,w5,w335],[w328,w183,w0,w279,w4,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 17 [4825117677997797222,14622678864804742]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w183,w0,w1,w423,w327,w5],[w363,w183,w0,w327,w5,w338],[w183,w0,w1,w327,w362,w338],[w366,w183,w0,w1,w327,w338],[w355,w183,w0,w1,w327,w5],[w328,w183,w0,w1,w327,w5],[w328,w183,w0,w1,w327],[w363,w0,w182,w327,w5,w338],[w328,w363,w0,w2,w327,w5],[w367,w0,w1,w327,w5,w338],[w328,w0,w1,w2,w327,w362],[w364,w0,w1,w2,w327,w5],[w0,w1,w2,w327,w365,w5],[w366,w355,w0,w1,w2,w5],[w328,w366,w0,w1,w2,w327],[w355,w0,w1,w2,w424,w5],[w355,w0,w1,w182,w327,w5],[w328,w0,w1,w425,w327,w5],[w328,w0,w1,w426,w327,w5],[w328,w0,w1,w182,w327,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 43 [3446374458249785173,1005362780662742870,3744007496735662001,887018886702412277,954600441858161743,5756686193980]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w328,w0,w1,w2,w327,w24],[w328,w183,w0,w1,w2,w327],[w183,w0,w1,w327,w5,w427],[w0,w1,w182,w327,w5,w427],[w428,w0,w1,w2,w327,w5],[w183,w429,w0,w1,w327,w5],[w183,w336,w0,w279,w327,w5],[w363,w183,w336,w0,w327,w5],[w183,w336,w0,w1,w327,w362],[w366,w183,w336,w0,w1,w327],[w363,w336,w0,w182,w327,w5],[w367,w336,w0,w1,w327,w5],[w336,w430,w1,w2,w327,w5],[w330,w183,w0,w431,w1,w5],[w183,w432,w0,w1,w327,w5],[w183,w433,w279,w4,w5,w335],[w183,w434,w279,w4,w5,w335],[w183,w0,w279,w327,w5,w435],[w436,w183,w0,w279,w5,w335],[w183,w432,w0,w279,w327,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 9 [914073525238789]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w417,w330,w183,w0,w1,w5],[w363,w330,w183,w0,w5,w335],[w417,w183,w0,w437,w5,w335],[w417,w183,w0,w1,w362,w335],[w363,w183,w0,w327,w438,w5],[w357,w361,w0,w1,w327,w5],[w330,w183,w351,w0,w5,w335],[w352,w330,w183,w0,w1,w335],[w417,w0,w1,w2,w5,w416],[w417,w330,w0,w1,w182,w5],[w363,w330,w0,w182,w5,w335],[w417,w0,w182,w437,w5,w335],[w439,w417,w0,w2,w5,w335],[w439,w0,w440,w327,w5,w335],[w439,w0,w441,w327,w5,w335],[w439,w0,w2,w327,w5,w442],[w439,w357,w0,w2,w327,w5],[w0,w2,w327,w5,w369,w376],[w363,w0,w182,w327,w438,w5],[w363,w368,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 13 [4330763838135677685,1719770880]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w419,w357,w0,w2,w327,w362],[w419,w443,w0,w2,w327,w5],[w368,w0,w1,w2,w5,w362],[w330,w0,w2,w5,w353,w335],[w330,w351,w0,w182,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 60) (nx := stop_x_4) (decHints stop_P 7 [685094369387567]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3)) ++ ((stop_d_5_4 ++ stop_d_5_5) ++ (stop_d_5_6 ++ stop_d_5_7))) ++ (((stop_d_5_8 ++ stop_d_5_9) ++ (stop_d_5_10 ++ stop_d_5_11)) ++ ((stop_d_5_12 ++ stop_d_5_13) ++ (stop_d_5_14 ++ (stop_d_5_15 ++ stop_d_5_16)))))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3)) (LevelN_append (LevelN_append stop_l_5_4 stop_l_5_5) (LevelN_append stop_l_5_6 stop_l_5_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_8 stop_l_5_9) (LevelN_append stop_l_5_10 stop_l_5_11)) (LevelN_append (LevelN_append stop_l_5_12 stop_l_5_13) (LevelN_append stop_l_5_14 (LevelN_append stop_l_5_15 stop_l_5_16)))))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 325 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w6,w1,w2,w4,w5,w222,w335],[w107,w1,w2,w4,w5,w222,w335],[w333,w1,w2,w4,w5,w222,w335],[w0,w2,w4,w120,w5,w222,w335],[w0,w2,w4,w5,w222,w39,w335],[w336,w0,w2,w4,w5,w222,w335],[w183,w0,w1,w4,w5,w222,w335],[w444,w0,w1,w4,w5,w222,w335],[w0,w1,w2,w327,w5,w222,w335],[w330,w0,w1,w2,w5,w222,w335],[w183,w371,w0,w1,w4,w5,w335],[w371,w0,w1,w2,w327,w5],[w183,w16,w6,w1,w4,w5,w335],[w336,w16,w333,w2,w4,w5],[w183,w16,w333,w1,w4,w5,w335],[w330,w16,w333,w1,w2,w5],[w357,w16,w333,w1,w2,w4,w5],[w183,w16,w0,w4,w120,w5,w335],[w370,w16,w0,w2,w4,w5,w335],[w183,w16,w0,w4,w5,w39,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 118 [17858477934282478863,1517696543347503424,5164364269968397040,10199969239076499592,570621184725139125,17339558797315219208,11669574013636594672,6494141150959141344,17375593803198832863,2256338262589882640,17985444617903587824,17445853575063874032,16048817834049622541,1973]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w0,w337,w2,w4,w5,w335],[w183,w336,w16,w0,w4,w5,w335],[w336,w16,w0,w2,w327,w5],[w183,w445,w0,w1,w4,w5,w335],[w183,w16,w0,w267,w4,w5,w335],[w183,w16,w0,w1,w327,w5,w335],[w330,w183,w16,w0,w1,w5,w335],[w357,w16,w0,w1,w2,w327,w5],[w0,w1,w2,w4,w5,w446,w335],[w372,w0,w1,w2,w4,w5,w335],[w16,w0,w1,w447,w4,w5,w335],[w6,w1,w2,w4,w5,w43,w335],[w333,w1,w2,w4,w5,w43,w335],[w0,w2,w4,w5,w43,w39,w335],[w0,w2,w4,w5,w43,w335,w338],[w183,w0,w1,w4,w43,w335],[w0,w1,w2,w327,w5,w43,w335],[w330,w0,w1,w2,w5,w43,w335],[w183,w0,w1,w4,w5,w448],[w0,w339,w2,w4,w5,w338]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 149 [581282191338815760,2242934414105694712,2270063733143302158,9880762067651166222,17892672868004408459,11670369985156344802,3405566495642746415,2458703648905097487,3432008206183538929,14662537114526122992,13240336046585924587,12695625133756381116,10662341421543953406,10443930145015364827,6824454529957451708,18032206784216756757,3018990098]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w183,w0,w339,w1,w4,w5,w335],[w0,w339,w1,w2,w327,w5],[w330,w0,w339,w1,w2,w5],[w0,w373,w339,w1,w2,w5],[w374,w0,w339,w1,w2,w5],[w0,w339,w2,w4,w5,w39],[w183,w0,w339,w1,w4,w5],[w183,w13,w6,w1,w4,w5,w335],[w13,w449,w1,w2,w4,w5,w335],[w13,w185,w1,w2,w327,w5,w335],[w330,w13,w185,w1,w2,w5,w335],[w183,w13,w333,w1,w4,w5,w335],[w330,w13,w333,w1,w2,w5],[w357,w13,w333,w1,w2,w4,w5],[w183,w13,w0,w4,w5,w335,w338],[w13,w0,w2,w327,w5,w338],[w328,w13,w0,w2,w4,w5,w335],[w183,w13,w0,w1,w327,w5,w335],[w330,w183,w13,w0,w1,w5,w335],[w0,w1,w2,w329,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 213 [2517582470568457963,2894266770292474408,9490409028153492472,8019543910881268914,12267394492561629937,11046107961627715320,1449888551738771787,2507321379621282034,3421587336162167620,18140143830898769585,6129944642286189297,11035729598652981567,4564109227565644178,9291259196101174257,5512409445675237599,10079601910152201263,17527728872497065004,5696243544772791377,4568390905327760377,1133698696094152041,4578906833378538873,10092435421733108429,3442149261834750991,328643827718]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w340,w0,w1,w2,w5,w335],[w0,w1,w2,w4,w5,w450,w335],[w375,w0,w1,w2,w4,w5,w335],[w451,w0,w2,w4,w5,w39,w335],[w74,w451,w0,w2,w4,w5,w335],[w183,w451,w0,w1,w4,w5,w335],[w6,w2,w4,w5,w118,w39,w335],[w80,w6,w2,w4,w5,w39,w335],[w80,w6,w1,w2,w5,w8,w335],[w183,w6,w0,w1,w120,w5,w335],[w370,w6,w0,w1,w2,w5,w335],[w74,w6,w0,w2,w5,w8,w335],[w74,w330,w6,w0,w2,w5,w335],[w330,w183,w6,w0,w1,w5,w335],[w183,w0,w1,w327,w71,w5,w335],[w183,w0,w1,w4,w452,w5,w335],[w0,w1,w2,w327,w71,w5,w376],[w0,w1,w2,w4,w5,w453,w335],[w0,w1,w2,w4,w452,w5,w376],[w284,w0,w2,w327,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 61 [12725383609726028619,5486497340125551092,17734158724357207760,13070490700871324173,7710756786689260990,12249344277774856]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w330,w284,w0,w2,w4,w5,w335],[w330,w284,w0,w2,w5,w335],[w449,w0,w1,w2,w327,w5],[w454,w0,w1,w2,w4,w5,w335],[w336,w185,w0,w1,w2,w327,w5],[w333,w380,w2,w4,w5,w118,w335],[w455,w333,w1,w2,w4,w5,w335],[w333,w2,w4,w5,w118,w39,w335],[w183,w333,w1,w4,w5,w118,w335],[w330,w333,w1,w2,w5,w118],[w333,w1,w2,w4,w5,w118,w376],[w357,w333,w1,w2,w4,w5,w118],[w107,w2,w4,w5,w118,w39,w335],[w0,w2,w327,w5,w118,w39,w335],[w330,w0,w2,w5,w118,w39,w335],[w0,w2,w4,w5,w377,w39,w335],[w183,w0,w1,w327,w5,w118,w335],[w330,w183,w0,w1,w5,w118,w335],[w183,w0,w1,w4,w5,w377,w335],[w456,w0,w1,w327,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 97 [2441082498307353451,7362026025735888546,17636461369769897025,3521597145471717661,10721184279729628912,7825399028368642975,1116179063814299129,14312221877093113620,17843018791568157307,15842490304635424614,5511363669348092748,509897]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w330,w456,w0,w1,w5,w335],[w0,w1,w2,w327,w5,w118,w376],[w330,w0,w1,w2,w5,w377],[w457,w1,w2,w4,w5,w118,w335],[w0,w1,w2,w4,w5,w377,w376],[w458,w1,w2,w4,w5,w118,w335],[w0,w1,w378,w4,w120,w5,w335],[w336,w0,w1,w378,w4,w5,w335],[w0,w1,w378,w327,w5,w335],[w330,w0,w1,w378,w4,w5,w335],[w330,w0,w1,w378,w5,w335],[w459,w0,w2,w4,w5,w39,w335],[w459,w183,w0,w1,w4,w5,w335],[w0,w2,w4,w5,w460,w39,w335],[w74,w0,w2,w4,w5,w460,w335],[w80,w333,w2,w4,w5,w39,w335],[w80,w183,w333,w1,w4,w5,w335],[w80,w330,w333,w1,w2,w5],[w80,w357,w333,w1,w2,w4,w5],[w80,w461,w2,w4,w5,w39,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 82 [13479801001904409420,11500674581364643778,13168049750372242680,7772047358330128326,8558747798147155911,9724374762393742126,18320422492221799999,14324140785120407539,14938209532869736854,14670178090151452150]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w0,w1,w2,w4,w462,w5,w335],[w80,w183,w0,w1,w4,w39,w335],[w80,w107,w2,w4,w5,w39,w335],[w80,w60,w2,w4,w5,w39,w335],[w80,w183,w0,w4,w39,w335],[w80,w0,w2,w327,w5,w39,w335],[w80,w330,w0,w2,w5,w39,w335],[w80,w74,w0,w2,w327,w5,w335],[w80,w74,w330,w0,w2,w5,w335],[w80,w336,w0,w1,w2,w327,w5],[w80,w183,w0,w1,w4,w8,w335],[w80,w183,w0,w1,w327,w5,w335],[w80,w330,w183,w0,w1,w5,w335],[w80,w357,w183,w0,w1,w4,w335],[w80,w357,w0,w1,w2,w327,w5],[w80,w330,w398,w1,w2,w5,w335],[w316,w0,w2,w327,w5,w335],[w330,w316,w0,w2,w5,w335],[w0,w463,w1,w2,w327,w5],[w330,w0,w463,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 119 [15280518641743348140,3521565030520692983,14055158068708253179,7377492069969554227,12248225058081520031,12249597182397590396,1145304666994105212,16070244728822429282,358440080373972784,598014538609011580,597900699502012546,194422305562532171,7111949871145878192,10913041218964892582,119]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w464,w0,w463,w1,w2,w5],[w465,w0,w463,w1,w2,w5],[w0,w1,w2,w466,w5,w335],[w467,w0,w1,w2,w5,w335],[w0,w380,w2,w4,w5,w346,w335],[w343,w0,w380,w2,w4,w5,w335],[w183,w333,w0,w380,w4,w5,w335],[w330,w333,w0,w380,w2,w5],[w382,w0,w2,w4,w5,w335],[w183,w0,w380,w4,w5,w335],[w333,w0,w2,w4,w5,w384,w335],[w342,w0,w2,w4,w5,w346,w335],[w342,w343,w0,w2,w4,w5,w335],[w183,w342,w333,w0,w4,w5,w335],[w330,w342,w333,w0,w2,w5],[w0,w2,w4,w5,w384,w335],[w183,w342,w0,w4,w5,w335],[w342,w0,w2,w327,w5,w335],[w330,w342,w0,w2,w5,w335],[w381,w333,w0,w1,w4,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 207 [12878653898338445963,7053403069827168440,10037529161853643686,343030476107885355,11059038839952190251,17643451732913256343,13398403964563796509,2995499353003225067,13186014002463294658,200972179335023371,14552631488397123061,4613368411994480469,14336133471560544735,573636100205492658,10563924279145449881,17783016143406576095,14059659363324297177,5381574917388893855,13742975124334976500,579556560685754878,18010811763008374924,5450106054735701178,16080843587367966990,5902891809]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w330,w333,w0,w1,w2,w5,w346],[w0,w2,w4,w5,w346,w39,w335],[w74,w0,w2,w4,w5,w346,w335],[w0,w2,w4,w5,w346,w390,w335],[w391,w0,w2,w4,w5,w346,w335],[w183,w0,w1,w4,w5,w346,w335],[w381,w0,w1,w4,w5,w346,w335],[w0,w1,w2,w327,w5,w346,w335],[w330,w0,w1,w2,w5,w346,w335],[w343,w333,w0,w1,w182,w4,w335],[w330,w343,w333,w0,w1,w2,w5],[w331,w333,w0,w2,w4,w5,w335],[w331,w0,w2,w4,w5,w335],[w183,w333,w0,w4,w5,w39,w335],[w330,w333,w0,w2,w5,w39],[w357,w333,w0,w2,w4,w5,w39],[w0,w392,w2,w4,w5,w335],[w74,w183,w333,w0,w4,w5,w335],[w74,w333,w0,w2,w327,w5,w335],[w74,w333,w0,w2,w4,w5,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 133 [1583532322409556332,12875580505356452319,428980062026706815,1092111986993667568,9158968137707949555,12091528665179891697,11470942560888769282,2493029494960416507,12259539280957601529,2487940903233843780,17477048399964927919,5756712476926336922,11496267775923088801,11034405103923819763,18135714271974890225,1096048578112892874,10209457995179084541,153]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w74,w330,w333,w0,w2,w4,w5],[w74,w330,w333,w0,w2,w5,w335],[w74,w330,w333,w0,w2,w5],[w74,w333,w0,w2,w4,w5,w376],[w74,w357,w333,w0,w2,w4,w5],[w183,w333,w0,w1,w4,w5,w338],[w394,w333,w0,w1,w2,w5],[w328,w333,w0,w1,w2,w4,w5],[w333,w0,w1,w2,w4,w5,w427],[w183,w336,w333,w0,w1,w4,w5],[w183,w0,w469,w1,w4,w5,w335],[w183,w470,w0,w1,w4,w5,w335],[w183,w333,w325,w1,w4,w5,w335],[w183,w395,w333,w1,w4,w5,w335],[w183,w333,w0,w267,w4,w5,w335],[w183,w333,w0,w279,w4,w5,w335],[w183,w333,w0,w1,w4,w5,w471],[w183,w333,w0,w1,w472,w4,w5],[w183,w333,w0,w1,w327,w5,w335],[w183,w333,w0,w1,w4,w5,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 67 [10538025939335050161,17321371299362556219,9156767015970692933,10620014751120866996,7052516534552531564,12863232571662015988,18086093175881925118,2159053216656218099,11480720114806942614,645599]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w330,w183,w333,w0,w1,w4,w5],[w330,w183,w333,w0,w1,w5,w335],[w330,w183,w333,w0,w1,w5],[w183,w333,w0,w1,w4,w5,w376],[w357,w183,w333,w0,w1,w4,w5],[w333,w0,w1,w2,w4,w5,w416],[w330,w333,w398,w1,w2,w5],[w330,w399,w333,w1,w2,w5],[w330,w333,w0,w1,w2,w5,w416],[w330,w333,w0,w1,w2,w473,w5],[w393,w333,w0,w1,w2,w5],[w183,w0,w474,w4,w5,w335],[w183,w475,w0,w4,w5,w335],[w476,w183,w0,w1,w5,w335],[w477,w183,w0,w1,w4,w335],[w74,w0,w2,w401,w5,w335],[w183,w0,w1,w401,w5,w335],[w357,w0,w1,w2,w401,w5],[w74,w0,w2,w4,w5,w402,w335],[w183,w0,w1,w4,w5,w402,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 178 [8644224138078778726,15041855584552548479,4594217526215662041,1005533160596793073,9193803506538610564,2015811262195969236,8643181303142676889,11036539033051819161,15600253565372623948,7823722182905469388,14826451140448545938,6448951385347186466,6320061784996498411,6752960001460616395,14644715695372028795,9491480136814122363,5472519214560870946,2478798858497644518,7259561540560162380,101102590319606]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w478,w0,w1,w4,w5,w402,w335],[w403,w74,w183,w0,w4,w5,w335],[w403,w74,w330,w0,w2,w4,w5],[w403,w74,w330,w0,w2,w5],[w403,w74,w357,w0,w2,w4,w5],[w183,w479,w0,w1,w4,w5,w335],[w403,w183,w0,w279,w4,w5,w335],[w403,w183,w0,w1,w472,w4,w5],[w403,w330,w183,w0,w1,w4,w5],[w403,w330,w183,w0,w1,w5],[w403,w357,w183,w0,w1,w4,w5],[w0,w1,w2,w4,w5,w480,w335],[w403,w233,w0,w1,w4,w5,w335],[w330,w404,w0,w1,w2,w5],[w357,w481,w0,w1,w2,w4,w5],[w403,w357,w0,w1,w447,w4,w5],[w0,w2,w4,w5,w482,w39,w335],[w183,w461,w0,w1,w327,w5,w335],[w330,w183,w461,w0,w1,w5,w335],[w183,w102,w1,w4,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 81 [9168262037673926427,2202989322611439610,18122286964817731058,15378655174376994589,14314679580596404057,2967133363460159475,5493103113657281644,14321419455986523938,6038403191056022708,16535906891964595067,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w74,w183,w0,w4,w120,w5,w335],[w183,w0,w279,w4,w120,w5,w335],[w183,w0,w1,w483,w4,w5,w335],[w370,w183,w0,w1,w4,w5,w335],[w370,w0,w1,w484,w4,w5,w335],[w485,w0,w1,w2,w327,w5],[w0,w1,w2,w4,w486,w5,w335],[w0,w1,w2,w327,w486,w5,w335],[w183,w107,w0,w1,w4,w5,w335],[w74,w107,w2,w4,w5,w335],[w183,w107,w1,w4,w5,w335],[w183,w60,w1,w4,w5,w335],[w74,w183,w0,w4,w39,w335],[w60,w107,w2,w4,w5,w335],[w107,w0,w182,w4,w5,w39,w335],[w183,w107,w0,w4,w5,w39,w335],[w107,w2,w4,w5,w222,w39,w335],[w406,w107,w2,w4,w5,w39,w335],[w107,w182,w4,w5,w39,w335],[w183,w107,w4,w5,w39,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 170 [13795052701509279548,2163165389561592663,2884595746764653090,1301558988588698416,13059415674825594321,4380730501486721884,6320093239499798453,18134864834190851102,17370384867083923941,13596966610859581856,16126085656203096108,14671027597979939201,9025478721712019441,6762143664350108175,4349727191968201931,4337515947121541599,17680354082494897468,15374081162817265067,21845]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w0,w379,w2,w4,w5,w39],[w60,w407,w2,w5,w39,w335],[w60,w2,w4,w5,w43,w39,w335],[w60,w379,w2,w4,w5,w39],[w60,w182,w4,w5,w39,w335],[w183,w60,w4,w5,w39,w335],[w0,w348,w4,w5,w39,w335],[w183,w0,w327,w5,w39,w335],[w330,w183,w0,w5,w39,w335],[w417,w0,w2,w4,w5,w39,w335],[w408,w0,w2,w4,w5,w335],[w357,w0,w2,w327,w4,w5,w39],[w0,w2,w327,w487,w5,w39,w335],[w417,w0,w2,w327,w5,w39,w335],[w0,w2,w327,w5,w39,w362,w335],[w408,w0,w2,w327,w5,w335],[w357,w0,w2,w327,w5,w39],[w458,w0,w2,w4,w5,w39,w335],[w0,w1,w259,w327,w5,w335],[w330,w0,w1,w259,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 256 [11607956714403262753,17298627627060735786,1156506714079498727,17868611960606613249,2386766039075589835,3223655400736466879,10200032146618102034,6682412896246054091,14108849414988577995,13789093850824034515,6320059585917664187,6539042762973377365,13815554553958848725,13142319530258425194,8279399140554103645,9206896363618854363,3253100267196209823,2440993674541155360,7377701099990432959,7640476614643459423,195847347608835574,11685611943881605664,15842406221263634987,8596133139129584571,30539]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w183,w0,w1,w4,w5,w360,w335],[w0,w1,w2,w327,w5,w360],[w74,w409,w2,w4,w5,w335],[w74,w183,w0,w4,w5,w335,w338],[w74,w0,w2,w327,w5,w338],[w74,w394,w0,w2,w5,w335],[w74,w328,w0,w2,w4,w5,w335],[w74,w183,w336,w0,w4,w5,w335],[w74,w336,w0,w2,w327,w5],[w74,w183,w0,w1,w327,w5,w335],[w74,w330,w183,w0,w1,w5,w335],[w74,w357,w183,w0,w1,w4,w335],[w0,w1,w2,w4,w356,w5,w335],[w0,w1,w2,w327,w356,w5,w335],[w74,w357,w0,w1,w2,w327,w5],[w74,w0,w259,w327,w4,w5,w335],[w74,w0,w259,w327,w5,w335],[w74,w330,w0,w259,w4,w5,w335],[w74,w330,w0,w259,w5,w335],[w0,w2,w4,w261,w5,w335,w410]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 158 [16071131015173114099,1157724935364870017,4324046013747634433,17526072368998887823,9225721821927082819,8727402542559784960,339089447396372555,13187544523403557266,9260121373732193279,13765261059529083019,10332934338894375166,9343901555188577522,6421553112949729476,5701560116474555839,9820377955605690611,17854603546821769349,8618065869537758035,15947749617]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w74,w0,w182,w4,w261,w5,w335],[w74,w183,w0,w4,w261,w5,w335],[w74,w0,w2,w327,w261,w5,w335],[w74,w0,w2,w4,w488,w5,w335],[w74,w489,w0,w2,w4,w5,w335],[w74,w330,w0,w2,w109,w5,w335],[w74,w358,w2,w4,w5,w335],[w74,w0,w182,w4,w5,w335,w410],[w74,w183,w0,w4,w5,w335,w410],[w74,w0,w2,w327,w4,w5,w410],[w74,w0,w2,w327,w5,w410],[w74,w0,w2,w412,w5,w335],[w74,w411,w0,w2,w5,w335],[w74,w357,w0,w2,w4,w5,w410],[w74,w0,w182,w4,w5,w360,w335],[w74,w183,w0,w4,w5,w360,w335],[w74,w0,w2,w327,w4,w5,w360],[w74,w0,w2,w327,w5,w360],[w74,w357,w0,w2,w4,w5,w360],[w74,w349,w0,w4,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 151 [4674509883201085371,629033416584312763,6408922484662010427,16078449697323356689,17756037435604555169,17760217469298702877,472671524219755037,17447651017263450251,17315155422412237341,17459090583455500324,10521733297691417117,6493620711372496377,8502411129331251343,13259803876650711135,2087241535437207688,8929419783233079304,13453315225343654891,13237400778331898830,2158296464927437775,2065560427]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w74,w183,w0,w4,w8,w335],[w74,w183,w0,w327,w5,w335],[w74,w183,w0,w4,w5,w335,w468],[w74,w330,w183,w0,w4,w5,w335],[w74,w330,w183,w0,w5,w335],[w74,w357,w183,w0,w4,w335],[w74,w0,w2,w327,w5,w8,w335],[w74,w0,w2,w4,w5,w490,w335],[w74,w0,w2,w4,w356,w5,w335],[w0,w2,w4,w356,w5,w335],[w74,w330,w0,w2,w327,w5,w335],[w74,w330,w0,w2,w327,w5],[w74,w0,w2,w327,w4,w5,w376],[w74,w357,w0,w2,w327,w4,w5],[w74,w0,w2,w327,w356,w5,w335],[w0,w2,w327,w356,w5,w335],[w419,w0,w2,w327,w5,w335],[w74,w417,w0,w2,w327,w5,w335],[w74,w0,w2,w327,w5,w362,w335],[w74,w0,w2,w327,w5,w376]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 205 [13503536841193370399,5827486186694489651,7907672025378215520,3980238666254935854,17760995933292460895,7761801216085420829,4559041023537280987,16111056535986233172,9171565126572784817,7264100550109204331,12817025668604888795,14614094888168434830,13327193311476430442,5456381218438115792,4268088763415989391,17755093744957410048,16089380163085671453,183429519004108481,17908118387452665659,16111893798379535212,9839170977330493889,14953274258795976763,15809893979832196599,2489014909879356662,610752119596672]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w74,w357,w0,w2,w327,w5,w335],[w74,w357,w0,w2,w327,w5],[w74,w414,w0,w2,w4,w5,w335],[w491,w74,w357,w0,w2,w4,w5],[w74,w415,w0,w2,w4,w5,w335],[w74,w0,w2,w4,w5,w416,w335],[w74,w330,w415,w0,w2,w5,w335],[w74,w330,w399,w0,w2,w5,w335],[w74,w330,w0,w2,w5,w416,w335],[w74,w357,w330,w0,w2,w5,w335],[w74,w393,w0,w2,w5,w335],[w0,w1,w2,w4,w5,w420,w335],[w183,w409,w0,w1,w4,w5,w335],[w409,w1,w2,w4,w5,w420,w335],[w422,w409,w1,w2,w4,w5,w335],[w183,w409,w1,w4,w5,w335],[w183,w492,w1,w4,w5,w335],[w183,w0,w279,w4,w5,w335,w338],[w183,w0,w1,w423,w4,w5,w335],[w183,w0,w1,w327,w5,w338]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 139 [3133381979782765436,3110716455197065695,13317045099862647328,18198847506649971570,4307970528665926685,14374294643318060745,2307162473754849979,8195864129045619167,16090707194936352597,6111911439516107729,6557486608329069023,6038403179372672443,16103567275844941179,18112298165051811537,2264499128377406747,6148855336877904838,13627317798808768991,2158726004573262303,4246599149]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w394,w183,w0,w1,w5,w335],[w328,w183,w0,w1,w4,w5,w335],[w328,w183,w0,w1,w4,w335],[w363,w0,w2,w327,w5,w338],[w0,w1,w2,w327,w5,w362,w338],[w366,w0,w1,w2,w327,w5,w338],[w355,w0,w1,w2,w327,w5],[w328,w0,w1,w2,w327,w5],[w328,w0,w1,w425,w4,w5,w335],[w183,w0,w1,w493,w5,w335],[w183,w0,w1,w4,w5,w494,w335],[w495,w0,w1,w4,w5,w494,w335],[w183,w496,w0,w1,w4,w5,w335],[w0,w1,w2,w4,w5,w497,w335],[w183,w498,w0,w1,w4,w5,w335],[w183,w0,w1,w4,w5,w427,w335],[w0,w1,w2,w327,w5,w427],[w183,w429,w0,w1,w4,w5,w335],[w183,w336,w0,w279,w4,w5,w335],[w183,w336,w0,w1,w327,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 193 [4345266783114738519,18103407402955203039,4896771580096365557,6140128072275054421,10040209249410962875,15123031404906586120,15122946940573076394,17311306946667569659,16095335037048490972,47254670852095185,488293942236415152,12169253379418098176,7934773946094313951,13699381489546822223,17317167403690746335,14852291187573792285,18361703369564611039,13222038489310166301,13143005536802698577,13742711292025322621,10367814087718935306,17428657879174350848,8758677565480432,3395148279361437621,5827470159580585813,17074657119810215764,122174636501237]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w363,w336,w0,w2,w327,w5],[w336,w0,w1,w2,w327,w5,w362],[w366,w336,w0,w1,w2,w327,w5],[w183,w0,w431,w1,w4,w5,w335],[w183,w0,w325,w1,w327,w5,w335],[w330,w183,w0,w325,w1,w5,w335],[w183,w395,w0,w1,w327,w5,w335],[w330,w183,w395,w0,w1,w5,w335],[w0,w279,w267,w4,w5,w335],[w183,w499,w0,w1,w4,w5,w335],[w183,w499,w1,w4,w5,w335],[w183,w500,w1,w4,w5,w335],[w183,w499,w0,w267,w4,w5,w335],[w183,w499,w267,w4,w5,w335],[w183,w500,w267,w4,w5,w335],[w183,w0,w267,w327,w5,w335],[w330,w183,w0,w267,w5,w335],[w183,w432,w0,w1,w4,w5,w335],[w183,w0,w279,w1,w327,w5,w335],[w330,w183,w0,w279,w1,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 138 [2157365545799301128,17442438023920668543,17873082538609119005,18424137143958204189,1057214881515024157,4349735467836898299,14662363958027705525,13077134899217413436,6679900192512876119,4380691484116868021,6320181200513906123,6752697207056882462,9175371031893206629,16092978978835756886,102664433957873]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w79,w183,w0,w279,w4,w5,w335],[w183,w0,w279,w4,w501,w5,w335],[w183,w0,w279,w4,w5,w335,w435],[w183,w432,w0,w279,w4,w5,w335],[w183,w0,w279,w327,w5,w335],[w183,w0,w279,w4,w5,w335,w468],[w330,w183,w0,w279,w4,w5,w335],[w330,w183,w0,w279,w5,w335],[w502,w183,w0,w1,w4,w5,w335],[w79,w183,w0,w1,w503,w5,w335],[w183,w504,w0,w1,w4,w5,w335],[w330,w183,w0,w1,w503,w5,w335],[w183,w505,w0,w1,w4,w5,w335],[w183,w0,w1,w327,w5,w471],[w183,w0,w1,w506,w5,w335],[w397,w183,w0,w1,w5,w335],[w507,w183,w0,w1,w4,w5,w335],[w183,w0,w1,w472,w327,w5,w335],[w183,w0,w1,w472,w327,w5],[w330,w183,w0,w1,w472,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 77 [16103710212396741087,3313469824408973041,2161080100808513024,7383202328515633135,7455647544953493467,8531600133134905013,16077425942401497574,6133451232988584801,2278]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w183,w0,w1,w4,w8,w335,w376],[w417,w183,w0,w1,w4,w5,w335],[w363,w183,w0,w4,w5,w335],[w330,w183,w0,w1,w327,w5,w335],[w330,w183,w0,w1,w327,w5],[w183,w0,w1,w327,w487,w5,w335],[w417,w183,w0,w1,w327,w5,w335],[w183,w0,w327,w437,w5,w335],[w363,w183,w0,w1,w327,w5,w335],[w363,w183,w0,w327,w5,w335],[w183,w0,w1,w327,w362,w335],[w366,w183,w0,w1,w327,w335],[w183,w0,w1,w327,w5,w376],[w357,w183,w0,w1,w327,w5,w335],[w357,w183,w0,w1,w327,w5],[w183,w0,w1,w508,w4,w5,w335],[w414,w183,w0,w1,w4,w5,w335],[w183,w509,w0,w1,w4,w5,w335],[w183,w510,w0,w1,w4,w5,w335],[w183,w0,w1,w4,w5,w416,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 130 [13503592021749528166,2318778901724554987,5651374684838908127,3310993308894954207,5981588782829461312,16093161740197848421,7306788007462261840,17646880348309675878,17430689973977620525,7300580627023117597,2160832680670641590,6133454294988781167,206983679121454694,17574829589116542822,4352348566768969220,443219868511]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w330,w183,w510,w0,w1,w5,w335],[w330,w183,w0,w398,w1,w5,w335],[w330,w183,w399,w0,w1,w5,w335],[w330,w183,w0,w1,w5,w416,w335],[w357,w330,w183,w0,w1,w5,w335],[w183,w457,w0,w1,w4,w5,w335],[w393,w183,w0,w1,w5,w335],[w357,w361,w0,w1,w4,w5,w335],[w183,w458,w0,w1,w4,w5,w335],[w511,w330,w0,w2,w5,w335],[w233,w0,w1,w327,w5,w335],[w417,w0,w1,w2,w5,w8,w335],[w0,w1,w2,w327,w5,w8,w376],[w0,w1,w2,w4,w5,w490,w376],[w417,w330,w0,w1,w2,w5],[w357,w417,w0,w1,w2,w4,w5],[w363,w330,w0,w2,w5,w335],[w0,w1,w2,w327,w5,w416],[w0,w1,w182,w327,w487,w5,w335],[w0,w1,w2,w327,w487,w5,w376]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 112 [9236310363889170422,14060071457792671967,2197112819392204643,16126015820705257855,15842387615371953666,7122643342178934886,16628085543063789670,5506895518805011952,3247145883147398189,16111944387665376434,16126592716496567042,11269695967689771266,583912860]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w417,w0,w2,w437,w5,w335],[w417,w0,w1,w182,w327,w5,w335],[w417,w0,w1,w2,w5,w362,w335],[w0,w182,w327,w437,w5,w335],[w439,w0,w2,w327,w5,w335],[w357,w0,w2,w327,w437,w5],[w363,w0,w1,w182,w327,w5,w335],[w0,w2,w327,w5,w369,w335],[w363,w0,w2,w327,w438,w5],[w363,w0,w182,w327,w5,w335],[w363,w0,w2,w327,w5,w376],[w357,w363,w0,w2,w327,w5],[w0,w2,w327,w5,w362,w512,w335],[w419,w0,w2,w327,w5,w362,w335],[w367,w0,w1,w327,w5,w335],[w0,w1,w2,w327,w5,w362,w376],[w357,w0,w1,w2,w327,w5,w362],[w357,w0,w1,w2,w327,w362],[w443,w0,w1,w2,w327,w5,w362],[w513,w1,w2,w327,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 246 [1111065299198163771,18159322570030825724,17010043213522612269,14031530749051401408,7377693077913190644,14284413492878115551,16131944401500096099,4251730040628428546,16077854740107297503,7071999562760233234,1005359428631437990,7397865104681680005,3312549727231110570,9944101911203064353,7675453523360944863,16587089466416849862,9372799113356127734,3044765343926085248,7684943955626164970,7884941104954826598,7355186904089716320,2158035520405224886,8155445420372686479,16608416213139332106,14565252411622077105,13143693686743214756,7377228174176928434,14296880094729778374,2829204]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w430,w1,w2,w327,w5,w335],[w0,w514,w2,w327,w5,w335],[w357,w366,w0,w1,w2,w327],[w515,w0,w2,w327,w5,w335],[w368,w0,w1,w2,w327,w5],[w0,w1,w447,w327,w5,w335],[w357,w0,w1,w447,w327,w5],[w330,w351,w0,w2,w5,w335],[w352,w330,w0,w1,w2,w5,w335],[w330,w0,w398,w1,w182,w5,w335],[w330,w399,w0,w1,w182,w5,w335],[w330,w0,w1,w182,w5,w416,w335],[w330,w400,w0,w1,w5,w335],[w516,w330,w0,w2,w5,w335],[w515,w330,w0,w2,w5,w335],[w330,w0,w1,w447,w5,w335],[w357,w517,w0,w2,w4,w5,w335],[w458,w0,w1,w447,w4,w5,w335],[w0,w518,w1,w447,w4,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 325) (nx := stop_x_5) (decHints stop_P 163 [3110698075663575932,8553095138861244204,12949652686243572523,12295920686525459332,12143807000879232,3313754470060195879,6689836522190729793,8981722315579817050,6172115887136949626,3312406091815222442,10461291913830550401,512842764786270943,17566592571260011231,2158978989559686413,14083283214051031821,11867116519287359353,2237478080512227730,1289031159]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ (stop_d_6_9 ++ (stop_d_6_10 ++ stop_d_6_11)))) ++ (((stop_d_6_12 ++ (stop_d_6_13 ++ stop_d_6_14)) ++ (stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17))) ++ ((stop_d_6_18 ++ (stop_d_6_19 ++ stop_d_6_20)) ++ ((stop_d_6_21 ++ stop_d_6_22) ++ (stop_d_6_23 ++ stop_d_6_24)))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append stop_l_6_9 (LevelN_append stop_l_6_10 stop_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_12 (LevelN_append stop_l_6_13 stop_l_6_14)) (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17))) (LevelN_append (LevelN_append stop_l_6_18 (LevelN_append stop_l_6_19 stop_l_6_20)) (LevelN_append (LevelN_append stop_l_6_21 stop_l_6_22) (LevelN_append stop_l_6_23 stop_l_6_24)))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 499 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w1,w2,w4,w5,w222,w335],[w371,w0,w1,w2,w4,w5,w335],[w16,w6,w1,w2,w4,w5,w335],[w16,w185,w1,w2,w4,w5,w335],[w16,w333,w1,w2,w4,w5,w335],[w16,w0,w2,w4,w120,w5,w335],[w16,w0,w2,w4,w5,w39,w335],[w336,w16,w0,w2,w4,w5,w335],[w183,w16,w0,w1,w4,w5,w335],[w16,w0,w1,w2,w327,w5,w335],[w330,w16,w0,w1,w2,w5,w335],[w16,w0,w1,w2,w4,w519,w5,w335],[w357,w16,w0,w1,w2,w4,w5,w335],[w77,w0,w1,w2,w4,w5,w335],[w183,w0,w1,w75,w4,w5,w335],[w183,w115,w0,w1,w4,w5,w335],[w0,w1,w2,w4,w5,w43,w335],[w0,w1,w2,w4,w5,w448],[w0,w339,w1,w2,w4,w5,w335],[w0,w339,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 499) (nx := stop_x_6) (decHints stop_P 737 [1231682911489552705,4904685392883682831,1089390309964400399,1957361290730940927,17301705817194459575,2168960587743833985,9475577677809299940,17658038287439512475,1012203976024045855,1229505852721906145,1354114380334810127,6980299115965320688,16213153318443205362,12397139911515379666,13913819832015065516,17429214312567002578,810912988798259552,2166814237040290988,17015394284903309810,289431128781271538,1589190223785509135,5047955883185541137,4701800131721448479,302991268282411847,16213377642272990244,152573865616077089,9223672234923524676,3176236501070595136,6980317334696176656,4480852991466832118,8506735338733657579,17540319568041039245,6159677398401149842,8922466172154949611,17874764844129762335,10212049054998667250,9431148433311512683,10064537514158486514,2242795373982813035,1293178571602660862,338333244133670987,5454691185995484747,14035765429000676535,17315015696985303442,1203378227676935693,4540766507424216128,1459467477262405112,13212277840353956929,2171036011730153904,5777199890422563553,6149581508118270843,6011097574523659755,5583149860774630347,6319506557664933180,2186415960309317203,13627360109431345428,1093892089371161313,940631416939760313,13194264588560969675,4629616785803560380,16225028127757314484,11253701193219866177,17354373832576464671,9089066428887327266,8582504377009390049,11205941069772732443,16077371553834345539,17495529225360702560,11178667885393093158,14119991963522318817,14414330020909134916,8033938618143228414,17807176769603388484,14705362015024432653,15518956]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w13,w6,w1,w2,w4,w5,w335],[w13,w185,w1,w2,w4,w5,w335],[w13,w333,w1,w2,w4,w5,w335],[w13,w0,w2,w4,w5,w39,w335],[w13,w0,w2,w4,w5,w335,w338],[w183,w13,w0,w1,w4,w5,w335],[w13,w0,w1,w2,w327,w5,w335],[w330,w13,w0,w1,w2,w5,w335],[w13,w0,w1,w2,w4,w519,w5,w335],[w357,w13,w0,w1,w2,w4,w5,w335],[w451,w0,w1,w2,w4,w5,w335],[w6,w1,w2,w4,w5,w118,w335],[w80,w6,w1,w2,w4,w5,w335],[w6,w0,w1,w2,w120,w5,w335],[w6,w0,w2,w4,w5,w39,w335],[w74,w6,w0,w2,w4,w5,w335],[w183,w6,w0,w1,w4,w5,w335],[w6,w0,w1,w2,w5,w8,w335],[w330,w6,w0,w1,w2,w5,w335],[w183,w0,w1,w4,w71,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 499) (nx := stop_x_6) (decHints stop_P 721 [15195590380801298689,80443345259797195,12442331208796205313,75172629964720912,8001508596272315665,2243914926717148117,2383003545149248021,13622171352843489537,3674762332138967569,8364367523532172322,4643456425165867700,8008598760835991823,1270279053895580948,1450233855407278866,5494147336302247940,1234288393060447472,373542642742071041,4373915207066477298,6164807678531718123,13485762984071850987,16938879044476532459,18353614296038716395,8909515873064140566,5980424852365867979,9784114174232444907,9638750494365878491,587423445372603199,2592026938421775106,17304570434892735115,339109499560216333,1319736093826891,13568062429896319051,5413972489505095499,10346088081407799883,337938484869812734,2158593782511996747,4176033195058410529,15690135438877201563,4666029126207904557,45049816261178368,14034258449374233356,7420420016820832669,14534824499126072479,14065048925004145589,7354685432281222172,854782334259223569,13889348301944130609,12901417863007506608,11485880380573135552,12759828115354990262,12889584782662373792,959151331786948624,8840566979295908319,16156340891553962679,17829487047991240401,490899849813033049,9201136546065159185,17447986318988615607,9941239541061849417,7761925603444341563,2159007862966643557,15344580299128057697,13861010339342513126,17298327723470490037,13838946181807734921,337774026665492757,16573122915537241264,14825861121736221623,8054421844474119874,3601961282115713976,13500584124455040635,14680393098643356539,3142972659]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w0,w1,w2,w327,w71,w5,w335],[w520,w0,w1,w2,w4,w5,w335],[w0,w1,w2,w4,w452,w5,w335],[w0,w1,w2,w4,w71,w5,w335,w376],[w521,w0,w1,w2,w4,w71,w5,w335],[w0,w283,w2,w4,w5,w335],[w284,w0,w2,w4,w5,w335],[w449,w0,w1,w2,w4,w5,w335],[w185,w0,w1,w2,w4,w120,w5,w335],[w336,w185,w0,w1,w2,w4,w5,w335],[w185,w0,w1,w2,w327,w5,w335],[w330,w185,w0,w1,w2,w4,w5,w335],[w330,w185,w0,w1,w2,w5,w335],[w333,w1,w2,w4,w5,w118,w335],[w0,w2,w4,w5,w118,w39,w335],[w183,w0,w1,w4,w5,w118,w335],[w456,w0,w1,w4,w5,w335],[w0,w1,w2,w327,w5,w118,w335],[w330,w0,w1,w2,w5,w118,w335],[w0,w1,w2,w4,w5,w118,w335,w376]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 499) (nx := stop_x_6) (decHints stop_P 591 [626810185766898571,13708912245730184624,4540202398184570886,12804878611593827535,13889595694906825596,2166259673709220288,869494254820117264,1225332316776239297,1103354480895422897,10877070553340972074,8133390091607413611,12840358406027210973,2023078309770891798,1157446076576366699,3683383620008022803,144132656211247531,16002666802236744478,2440819717908205539,4661525445515288053,1418637944372179968,795786207694106931,4626224561906955235,3495656112770714627,13288762425739575473,3110821421969506818,2458449979722382299,7740319927163134642,3182685302024973195,11244409835312537679,483503672687194160,525647884011139228,8760037158807713536,7812786000902670962,4381095828389753319,17501474071973600755,14829725481668932365,11525307317518212596,2167095048277139740,3521589627352855007,12923944522275795772,1230545858890634965,16362162600621905679,3709615235394303924,13141140784499373811,17795890257253612395,1960674816237337429,359748897493594999,573033966931861851,12923986442041703900,13308902952279722165,10017686401500627170,15491873504878069768,9190576746965732315,10719908211104990400,14522739514606062443,16823611522206664964,5448352355925750978,14536747680956089520,12220411568105027999,18384220972759331295,6572356147111641885,2391678488933092767,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w357,w0,w1,w2,w4,w5,w118,w335],[w0,w1,w2,w4,w5,w377,w335],[w80,w0,w1,w378,w4,w5,w335],[w0,w1,w378,w4,w5,w335],[w459,w0,w1,w2,w4,w5,w335],[w0,w1,w2,w4,w5,w460,w335],[w80,w333,w1,w2,w4,w5,w335],[w80,w461,w1,w2,w4,w5,w335],[w80,w0,w1,w2,w4,w120,w5,w335],[w80,w0,w1,w2,w4,w5,w39,w335],[w80,w0,w2,w4,w5,w39,w335],[w80,w74,w0,w2,w4,w5,w335],[w80,w336,w0,w1,w2,w4,w5,w335],[w80,w183,w0,w1,w4,w5,w335],[w80,w0,w1,w2,w4,w5,w8,w335],[w80,w0,w1,w2,w327,w5,w335],[w80,w330,w0,w1,w2,w4,w5,w335],[w80,w330,w0,w1,w2,w5,w335],[w80,w357,w0,w1,w2,w4,w5,w335],[w0,w314,w2,w4,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 499) (nx := stop_x_6) (decHints stop_P 585 [11466464488788794865,3593659277300751164,1004603163834782740,4252443801668251432,3527359874501155744,827311107275878579,14631011063004625675,808337909647891323,6583078529338422219,12913890642981841715,12732621018841003952,2159394345906057399,3205210422431677427,1961136723769548667,6582916146288243575,2157417096361408179,50677639210709812,825767365022321408,1083990973381090075,17528254988515721395,4746524674464393749,2002917677411343862,1374629244096442807,12759580802686884652,13218311961989681328,804720547531011760,3174592688224788238,12759028371425509759,12768104141245455548,17312614102160451568,15284637417979376413,1246008031624366859,13453155556058534068,7854398334213249845,2157824209398535185,3536367004952769380,16368318204220405167,4689231803107732209,18100911613739611153,797450498886016507,1203326614117670690,697929244370211091,17343941625313771656,6191098428596144916,6131074179148789483,12947624057999975371,12626597140659129084,2025497625460198139,12946425110154232001,17854166370737107637,7740346200031460601,7745202495110744891,7722665295802477419,1004671244608974699,14893171395079679779,64738972701604288,7740442072682901852,13567938626503428544,18211565095817705260,8554221090134698649,3200959766638074231,2381219992878904191,2158168749674476977,1923300794476375988,16365520295200763412,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w316,w0,w2,w4,w5,w335],[w0,w1,w2,w4,w5,w522],[w0,w463,w1,w2,w4,w5,w335],[w0,w463,w1,w2,w4,w5],[w180,w0,w1,w2,w327,w5,w335],[w330,w180,w0,w1,w2,w5,w335],[w333,w0,w380,w2,w4,w5,w335],[w0,w380,w2,w4,w5,w335],[w342,w333,w0,w2,w4,w5,w335],[w342,w0,w2,w4,w5,w335],[w333,w0,w1,w2,w4,w5,w346,w335],[w0,w1,w2,w4,w5,w346,w335],[w343,w333,w0,w1,w2,w4,w5,w335],[w333,w0,w2,w4,w5,w39,w335],[w74,w333,w0,w2,w4,w5,w335],[w333,w0,w1,w2,w4,w5,w338],[w336,w333,w0,w1,w2,w4,w5],[w183,w333,w0,w1,w4,w5,w335],[w333,w0,w1,w2,w327,w5,w335],[w333,w0,w1,w2,w4,w5,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 499) (nx := stop_x_6) (decHints stop_P 694 [71562681974963172,1288950874651189196,4476595498548137214,1963873031915704803,3724487911710268211,9199943519309074718,2175346233273272756,16126297569582141409,16414536652044218721,9850141918931156497,12879647732145332267,3113709129449061810,11723470292970650411,13308896338233570431,14296880094729778370,16110713058658402996,10716758093469385825,10923366084720168960,10893803298694468137,9286153330766608761,18082153370934890676,838265406418681611,16089124998067917345,43670949077329761,797154797920387329,10817076620784963761,17618327264582242304,16288381311654905869,16213541271350947329,12749885300675059185,17345245313559629579,1301833935340112759,13961060673616608015,16243991763803326898,3364460204928333501,13382089016458932927,8205447617429551542,12733787187321121203,16127657511667960624,1300145091969283185,17585288827972730642,12042046936170403613,13194974180509159195,18194262944225401691,1086266479517305707,9176067914417119763,17806668266719611704,7854398333348684443,8930638207938157555,2462056806916562418,3369223087123796513,17343716387048201599,12763502876778846237,3724493388599244671,17375187190055746175,2161586980482143245,6196038001437564824,814622395607360530,17690384669441400338,2158059978977190408,3369011452996490249,1291419567554437519,17762442198937311775,10511194767220405093,1091269215621029365,16957505024292802813,18354841741109453279,6892510686035555883,18117755888939531057,10352641669732858682,4103711560457741808,11538255391989757247,737424291722378226,11683053403046357819,16713599885582447818,11717568929726521122,15862283390808404514,17906557459706810731,949889461483]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w330,w333,w0,w1,w2,w4,w5],[w330,w333,w0,w1,w2,w5,w335],[w330,w333,w0,w1,w2,w5],[w333,w0,w1,w2,w4,w5,w376],[w357,w333,w0,w1,w2,w4,w5],[w0,w474,w2,w4,w5,w335],[w475,w0,w2,w4,w5,w335],[w183,w0,w1,w4,w5,w335,w523],[w476,w0,w1,w2,w5,w335],[w477,w0,w1,w2,w4,w5,w335],[w0,w1,w2,w401,w5,w335],[w0,w1,w2,w4,w5,w402,w335],[w403,w74,w0,w2,w4,w5,w335],[w403,w183,w0,w1,w4,w5,w335],[w403,w0,w1,w2,w4,w5,w8,w335],[w403,w330,w0,w1,w2,w4,w5],[w403,w330,w0,w1,w2,w5],[w403,w357,w0,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w482,w335],[w461,w0,w2,w4,w5,w39,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 499) (nx := stop_x_6) (decHints stop_P 732 [16351464053376336364,4281916007664871665,7848907990549458012,16135316822841661129,3817321710148508033,2458579059612576875,14083283025664156850,13990880459836082043,3001682079309271748,14565391210619313449,17972841834430390182,12239255642341558779,2479827505911823005,14544025075178795666,11489209780622772694,14514141468464618271,10563500749761929110,17503753131544539794,14068362153899991635,2387491433295585826,2172018786351328447,1380424614359724780,1007031883828671249,13220802354790329476,17527730420548581817,1005815215327141833,4747122628589096836,2277938351615918718,8714701807334985207,16248474850363556322,9286225747911893261,135840392159744219,4380730654164124206,8887145046159962963,7303046250416803669,6004293317207348469,3089572790166052019,9286266253222113249,16239461901215592668,8482471741075100738,2526831652728675275,940631175647531314,10019254676956483531,10019254676367313723,5633055213857655266,16033060883435117627,14101301334707003091,16081826899938362293,6855077914222837409,17417777077845770311,14245395183659907085,4689427070715960321,2368910046919129874,3320040640294805307,17449583741139755282,2158135657780605484,18137510712156960107,3856756774043800916,10327826379485082965,11957590917874431322,17347907272352052725,2509117751124019997,16289902736423436845,2491222235554175425,8284141910653858511,2157825476982651487,10864338793492456171,3399499681085167305,14514009344856146647,10531994462182796438,17489151802705490399,17447639315440139037,17447247591134669069,14925530403947208632,13969988010448063987,2002725021395719185,3171026840677216695,8147305514798944556,3538736329960463025,12834715950810996993,287190204]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w183,w461,w0,w1,w4,w5,w335],[w461,w0,w1,w2,w327,w5,w335],[w330,w461,w0,w1,w2,w5,w335],[w183,w0,w11,w1,w4,w5,w335],[w102,w1,w2,w4,w5,w335],[w74,w0,w2,w4,w120,w5,w335],[w183,w0,w1,w4,w120,w5,w335],[w370,w0,w1,w2,w4,w5,w335],[w485,w0,w1,w2,w4,w5,w335],[w0,w136,w1,w2,w327,w4,w5,w335],[w0,w136,w1,w2,w327,w5,w335],[w330,w0,w136,w1,w2,w5,w335],[w107,w0,w1,w2,w4,w5,w335],[w107,w1,w2,w4,w5,w335],[w60,w1,w2,w4,w5,w335],[w74,w0,w2,w4,w5,w39,w335],[w74,w0,w2,w4,w39,w335],[w183,w0,w1,w4,w5,w39,w335],[w524,w0,w1,w4,w5,w335],[w107,w0,w2,w4,w5,w39,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 499) (nx := stop_x_6) (decHints stop_P 754 [14662537086645255347,7762999504578237837,12747357654061923507,10330404035151747004,13670878762965672492,2932609385281859747,10024494568910261026,3001032639385839794,12683466490160679434,11084088289617811348,17694888754794802329,13503686945596990408,12963149416121131878,16145703929124159003,16072587365147604177,2171262935762871489,76915253656699924,10439202859373170703,2315726532158735863,15546952808304598864,6147338539714606020,6220810150298867023,6004806512665384550,4742485092883314383,8773538857372211396,10095974269735270235,2157335211552021644,17911061046615072945,1954071722984283500,1244152622931974963,3080988990269244483,593151071976534834,9839111193876964272,4289625377680887218,2342624000808772096,21158059831590920,5425598726071328843,5414646490133384188,3531966112315671730,1156312405839557649,12757467338771407172,1302121594844352528,183796085427343376,15038661598316134401,80538256324369927,706801263002517761,9050280284240482337,16150717633958895374,1225789443812695585,17360209504393567745,16293462898496376093,12370055960012603713,1859708337124541444,13659169436020454190,15204211373102070591,144716771295567105,3882391917715701220,3315267457488269360,6898031058218081794,10156935734902988795,945181406890040821,5995374068545010518,13199592790401898014,2164747849112968053,176328382180170667,12906755653165757278,2319357235536005818,772220757487006176,17857302560485995294,3593728595598774080,16333693900101081841,152564736817176049,529]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w107,w2,w4,w5,w39,w335],[w60,w0,w2,w4,w5,w39,w335],[w60,w2,w4,w5,w39,w335],[w183,w0,w4,w5,w39,w335],[w524,w0,w4,w5,w39,w335],[w0,w2,w327,w4,w5,w39,w335],[w0,w2,w327,w5,w39,w335],[w330,w0,w2,w5,w39,w335],[w357,w0,w2,w4,w5,w39,w335],[w0,w1,w259,w4,w5,w335],[w0,w1,w2,w4,w5,w360,w335],[w74,w0,w2,w4,w5,w335,w338],[w74,w336,w0,w2,w4,w5,w335],[w74,w183,w0,w1,w4,w5,w335],[w74,w0,w1,w2,w327,w4,w5,w335],[w74,w0,w1,w2,w327,w5,w335],[w74,w330,w0,w1,w2,w5,w335],[w74,w357,w0,w1,w2,w4,w5,w335],[w74,w0,w259,w4,w5,w335],[w74,w0,w2,w4,w261,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 499) (nx := stop_x_6) (decHints stop_P 844 [17857300826065997693,778849879783857437,16706052100561175010,16152406483619855600,1230010601797885170,508326288769002263,17442760288212652273,72546999401946397,1931763934769912785,1225542923883516417,72089002581938464,17347051927906210271,2165336277122158764,17086077457143029693,1230010630822306784,3524829644968559074,13526031790003838971,14937628470366298987,13067405343946749275,13140605874287812156,5900798529518837243,8136511253963454238,6582910119131426475,157066336376339971,17396593930382891822,8840573559065619997,3467778755748083627,16070764180752986335,10379857962730465,8970091840522030512,7885272939466026283,16285053822713225003,364214015946638003,3115963185900752427,16077886003181248991,16275795944321059041,14374295953790337065,15560567863243468667,16275858906912092642,2814679929994362369,13466289625374122023,30869524250834362,3008160679082603117,3017938613157700403,5611799880087515698,13212239993099320110,8480770403447077755,10079582895019373432,16232577810606980024,10439137377915257892,9240104091741199869,2319408985035188656,298368149382841499,10439113175736451345,16077991067815714302,16077304834652242417,4701833110074962673,16211560058773053508,14918752044696406065,16981855845752828430,13072748734595197819,17272206024974360250,7979357568926990000,12750218221342749523,17428771257381022974,2157731868809748279,4632429658208711839,2921579107638739584,10213522440875662216,17474777994777784799,2893606915033067037,152873837608837640,17459056016344481010,10716679271814512413,13568021651021831755,12683458486389984252,5405649501010833924,337852455557838000,12841363702648266748,17938364186798325833,16454814175569690397,13257466411101183505,16083961426648346863,18370710133972794609,4624705634976399133,67572772010586176,16073397613177582305,3471696561011180034,567360334450736]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w74,w0,w2,w109,w4,w5,w335],[w74,w0,w2,w4,w5,w335,w410],[w74,w0,w2,w4,w5,w360,w335],[w74,w183,w0,w4,w5,w335],[w74,w0,w2,w4,w5,w8,w335],[w74,w0,w2,w327,w4,w5,w335],[w74,w0,w2,w327,w5,w335],[w74,w0,w2,w4,w5,w335,w468],[w491,w74,w0,w2,w4,w5,w335],[w74,w330,w0,w2,w4,w5,w335],[w74,w330,w0,w2,w5,w335],[w74,w0,w2,w4,w5,w335,w376],[w74,w357,w0,w2,w4,w5,w335],[w263,w0,w1,w2,w4,w5,w335],[w183,w0,w525,w1,w4,w5,w335],[w409,w0,w1,w2,w4,w5,w335],[w409,w1,w2,w4,w5,w335],[w492,w1,w2,w4,w5,w335],[w183,w0,w1,w4,w5,w335,w338],[w0,w1,w2,w327,w5,w338]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 499) (nx := stop_x_6) (decHints stop_P 885 [9201945872085288004,2572431823426971643,206949104114216434,4918568510603674646,17501392969575502402,17869016379116453933,17454582920884953133,16081513001749889069,4918287367165459970,18375494887345898050,17329916785855234349,253195680149410093,12340194976816246264,2318780395257850795,10389239993411253995,16361290878235631595,12389934099662338913,3697787291683086203,3311959018193477475,13408024430254415745,621247435439722549,5849599647576690703,2104125523570439163,1359837707457393459,1359891086396293644,17886964789183116221,16113929975609438253,1006752089693729042,2751377763963976490,12767128455957257522,3314388599790644027,9851661765587427074,10213522798366537867,5921662048184509151,16105628928818946619,7074584040336896530,2515245791942748987,12839118304877403019,1359853146807858109,9380419869608127999,4614089700625493490,17366145149519263808,575070656389921293,194268255697509890,3438357237382398596,38280810806369243,17636709608678647426,342219634927522349,1085650016066002763,1018621863253802928,17978896997248129795,540764006839794732,9816376158981727,13351770739240291104,18211514552270932884,3665658552927956992,16100389755882833664,8753234999591698194,17481777107347020537,10461289604160506653,4045127429851432892,2381046029060702770,6567368932657405489,2437054478598349535,2536427287566471197,17519947051728909091,12731975982854955053,8439830641587647,17429842007415796253,10533341335076970797,3617199475819946719,122496264322495282,3535640322719616012,12921674174242624272,13741993964111653726,6142546188455794014,12975153118395129525,3665701450002052977,1085666706547880116,797331751915163834,6489106593932714273,13406952208162173663,17343890261488045552,1230088747669480237,2157505765223436304,11592068894575169790,3311729981936766453,1288625438092026499,1005659378123017982,16098695163213307754,2171262935762872626,16083818570250923509,5993716097922063154,10605402607591828981,17706814877313489845,13137687167521637165,3665707124479156059,14280683544022015838,3209708137773975730,16142077524229958795,7058864246060162546,18022856171415560698,3759925302105084973,1143862240]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w394,w0,w1,w2,w5,w335],[w328,w0,w1,w2,w4,w5,w335],[w0,w1,w2,w493,w5,w335],[w0,w1,w2,w4,w5,w494,w335],[w526,w183,w0,w1,w4,w5,w335],[w498,w0,w1,w2,w4,w5,w335],[w0,w1,w2,w4,w5,w427,w335],[w183,w336,w0,w1,w4,w5,w335],[w336,w0,w1,w2,w327,w5],[w183,w0,w325,w1,w4,w5,w335],[w183,w395,w0,w1,w4,w5,w335],[w183,w0,w1,w267,w4,w5,w335],[w183,w0,w267,w4,w5,w335],[w183,w0,w279,w1,w4,w5,w335],[w183,w0,w279,w4,w5,w335],[w183,w0,w1,w4,w527,w5,w335],[w183,w0,w1,w503,w4,w5,w335],[w183,w0,w1,w4,w5,w335,w471],[w183,w0,w1,w472,w4,w5,w335],[w183,w0,w1,w4,w5,w8,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 499) (nx := stop_x_6) (decHints stop_P 789 [21284366223454688,10577034208733037746,340341315317213484,12695398811343040587,11592118166235400964,6786136148924036311,12970371657180582155,13303878995932360177,235365864604549553,963539431558347599,16132788802889506562,16438701882684346162,13178696772843003409,4438875770851804611,6645938824794815981,1446185445026323515,2442265064286470686,11592014151676502239,2043372188896817594,17523509595805450688,6221014076914766893,3909933052778831803,11592242717577921247,280889343792075723,868070715573932353,1230627579959107376,14559558157510316043,10311009697115357919,2307114045737533473,8194330051399753951,16077852594333779739,3311064042237201730,6035403992047375332,3916924780140164475,7346920158278730463,373224528158838613,3310955971932250197,10025278718692417748,12704526234712322575,16146862573064230136,2376247977407741170,16114533537106026286,7367387284430336850,7977386458074963763,4984906114504506299,7290753108063517525,7977386450255296435,6144020068598987707,17527084587450328779,3311586328258245933,14651763175128955797,6320058063577043679,4229842901829178079,13815550205297565267,16399064194380676689,3313896019052260017,13527528307470063077,13073023206063808054,16365617875300297579,1598210203237670753,3716927598616031715,8929489601784708091,12329566858816777083,16096536729534274555,3314284267272320705,16084093693562186659,2177863015413462114,7978047294566239995,8873483124787568507,7977672501590733279,8515742506317165563,10821576089296625643,14280346395535368927,13527524336027789027,3682743157997155686,2176987063553250843,7954165524662712246,7305317096590896821,5634129437608862431,6131419950547334453,6207981143286166395,8277435478772473686,5995227763839185716,10338953224500035379,13526055012725926130,7434869259218656107,17757192446793970399,13527523206591085069,7761220664571966262,10893633809999410739,12281187]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w183,w0,w1,w327,w4,w5,w335],[w183,w0,w1,w327,w5,w335],[w183,w0,w1,w4,w5,w335,w468],[w491,w183,w0,w1,w4,w5,w335],[w330,w183,w0,w1,w4,w5,w335],[w330,w183,w0,w1,w5,w335],[w183,w0,w1,w4,w5,w335,w376],[w357,w183,w0,w1,w4,w5,w335],[w268,w0,w1,w2,w4,w5,w335],[w511,w0,w2,w4,w5,w335],[w528,w0,w1,w2,w4,w5,w335],[w330,w0,w1,w2,w184,w5,w335],[w233,w0,w1,w4,w5,w335],[w0,w1,w2,w327,w5,w8,w335],[w0,w1,w2,w4,w5,w8,w335,w376],[w0,w1,w2,w4,w5,w490,w335],[w417,w0,w1,w2,w4,w5,w335],[w363,w0,w2,w4,w5,w335],[w330,w0,w1,w2,w327,w5,w335],[w330,w0,w1,w2,w327,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 499) (nx := stop_x_6) (decHints stop_P 811 [13143434296949957478,796572257373072887,8277456352807183718,13527518486776993387,13128949605099529062,8277553640351542891,7445258760271914605,7124472706552442357,7093977923771375209,17680902850998596319,17757538161726977747,6223118568111452118,7098481257632269023,7355186809786912598,7351332498589278037,8277414002374705887,7314654309522025980,11974496880764027615,17907120487973232863,8155444410299250155,17533636344610644453,16098035737771284525,7162476949877910146,3311102672317537893,13498690749682924472,7186557730081323861,8277470669095959478,4674661352332054464,18137609076947760375,16097928911605170477,9430385224999369842,3313451420169763773,13477353901906050040,16103426903067012599,1598203339921651282,18229582155783482871,14192354389744547671,6148525713888634615,2157754045853924191,16101901273125805951,6093171344177770898,16077379218489643743,17682651124707244402,3691031903041035021,12744963275896345427,6824522298896881141,15778329781172137653,16084872010093884815,17759995667316435474,3581487886653135149,13911832282559267251,12912862138833445040,5385148658880492224,9249332610163663182,4661525445515750896,11537349171672626176,7740336580775910400,8575762142075270627,339659728346364672,353251547514620672,3692395029562290800,16166644716672610739,11190598216848202549,14038795049513440,6572356172774563587,6631743994215980892,988090915643010544,6643787113516761307,47773311522025472,17704594862422032386,126849754286823725,3310164078698024988,7476503463568868545,126839673042203062,3310641726957330460,1963574089973013417,3612081243198462839,12732750099135007692,12880502470114588851,12744920911662936240,15471756510834929142,10583226823195542226,13682338408928632396,17094955060608348163,266787901637058365,13660225819547775035,8948096864948433449,3068298946731052464,978089967513258914,17851279095622610416,10338614018639366925,17294629654168593919,13026297737746901293,7726973192748053955,16081797666816420684,12744970738352193570,6646007087198237416]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w0,w1,w2,w327,w4,w5,w376],[w357,w0,w1,w2,w327,w4,w5],[w0,w1,w2,w327,w487,w5,w335],[w417,w0,w1,w2,w327,w5,w335],[w0,w2,w327,w437,w5,w335],[w363,w0,w1,w2,w327,w5,w335],[w363,w0,w2,w327,w5,w335],[w0,w1,w2,w327,w5,w362,w335],[w366,w0,w1,w2,w327,w5,w335],[w0,w1,w2,w327,w519,w5,w335],[w0,w1,w2,w327,w5,w376],[w357,w0,w1,w2,w327,w5,w335],[w357,w0,w1,w2,w327,w5],[w414,w0,w1,w2,w4,w5,w335],[w509,w0,w1,w2,w4,w5,w335],[w491,w357,w0,w1,w2,w4,w5],[w0,w1,w2,w4,w5,w416,w335],[w330,w0,w398,w1,w2,w5,w335],[w330,w399,w0,w1,w2,w5,w335],[w330,w0,w1,w2,w5,w416,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 499) (nx := stop_x_6) (decHints stop_P 960 [14784423464320969933,8947375926890328802,3111093653811395627,144713471598629599,126162566681471023,16112510140973882275,11190489925517442194,16131034713448046491,2767394590544065058,2958295076165098290,1025566428015332139,17330001684486327147,8996938453560811037,7749406224474411743,3310183808362918585,8996925453444533258,3128678116047444860,4290676157320045088,1886435106515209323,14277219432760348523,3314494153578902722,14036474151387753274,13165644266882778804,7719732858286910966,13098090260050242380,17094901321977430051,14101434736434143037,11736136545936458677,7651038394450969093,61792313643075768,16865402820235540648,2891348379200684584,3310710893044695592,2643639566973722389,12115292722067704714,16080284038724100831,7749405893761441858,7749405486772599691,15255316757195401867,9430324233888214526,6675957208086880930,16114647123192812255,7731638473051196578,17861803184910723979,3312447703480824365,3310500726725337066,9430365906224839717,3311971858112015795,10330147224120146938,1958486064022926271,17447520198485290490,12889173676078938925,196006836761178804,3110821221008681730,2459722114943167451,6655241957365643819,13129450807195806507,12948609466514760370,3133148517769115074,17488077697739090827,15792957458103700269,2856049638878438955,12817854915152913074,3173399451326203842,16113354668127497165,2315457288660200354,5827424255146208002,17488570646365528759,2493637336819895085,12826294313566218287,15842440603232074925,3036167404942723643,3312449332516675370,16297166588285692776,14031529799404113058,18061738169392115191,2455009500458556173,11872836805776386892,11708271282355129387,2500283041967648242,3036235110735798751,16336859512099798059,3310623872670772720,797431232701053483,2007890441426124804,3585361183600811035,16116991063748444893,4612845041155574146,14067851107692672795,4268042527212384444,13478695482031213516,11180663463819772639,14499226266859954,7404531255326317467,17337848049951617180,18208298965655675437,11272992671496128557,13970196860963391323,3587620412716559865,10511554401204699587,3311475697032794719,16111512887216955595,10532117982369914290,10417081222352265104,12683455993351881184,12017745982969576388,7794688620675647836,3310201659651263738,512855774423343099,17986412427735964679,12703268261959850525,11293912058455842564,11529710786704033788,241136298]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w330,w0,w1,w2,w473,w5,w335],[w330,w0,w1,w2,w519,w5,w335],[w357,w330,w0,w1,w2,w5,w335],[w529,w0,w1,w2,w4,w5,w335],[w0,w2,w4,w5,w530,w335],[w515,w0,w2,w4,w5,w335],[w457,w0,w1,w2,w4,w5,w335],[w531,w0,w1,w4,w5,w335],[w393,w0,w1,w2,w5,w335],[w532,w1,w2,w4,w5,w335],[w533,w0,w1,w2,w4,w5,w335],[w533,w1,w2,w4,w5,w335],[w0,w534,w2,w4,w5,w335],[w0,w535,w2,w4,w5,w335],[w0,w1,w2,w536,w5,w335],[w357,w0,w537,w1,w2,w4,w5,w335],[w357,w458,w0,w1,w2,w4,w5,w335],[w458,w0,w1,w2,w4,w5,w335],[w357,w0,w518,w1,w2,w4,w5,w335],[w357,w0,w1,w447,w4,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 499) (nx := stop_x_6) (decHints stop_P 558 [16110160311473959024,3312198514405656225,755041712982130732,5416305094799369994,2483457855025623152,11100915274313311975,3312304912209327305,3074400687786600268,15784538569309333551,18914290651206367,3724688838567866804,3940846704518017809,280151624778956979,359779868008899358,16375997211359584992,4458931188960337409,17992488210019320062,792636017476844589,4254789195961670468,2157823674676883697,16135005417416821699,8246783298042471058,3634883698403686235,13092980254716993059,3594494491789484597,6908560462659672923,3232594729250185248,3311799521119428391,16102479390326317107,18307821293803389842,16374560547775845132,13890141058931884099,16365554526143460272,3594468672836907185,7713291986399339038,2171266213926365963,16374560547772703715,2171266213389475331,2162646648644043235,2180273412646113251,71552800818875873,7726802785280078818,2171266213926353771,3471747615356232675,16112597370955471678,12732041337375630786,14533732552418274809,12805829083363586228,12903148429822181571,795979476893085872,16072236497757134636,17853077218642015634,7795161068010609677,12957334654995617179,6609307001255352761,11221613450892882779,341306]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w0,w1,w447,w4,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 499) (nx := stop_x_6) (decHints stop_P 63 [12958465218934298687,13067672998745725369,6580702115471521209,8193021577485243150,15229866840413641527,3801846893704326643,23349]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6))) ++ ((stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)) ++ ((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ stop_d_7_13))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6))) (LevelN_append (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)) (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 stop_l_7_13))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 261 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w16,w0,w1,w2,w4,w5,w335],[w0,w1,w75,w2,w4,w5,w335],[w115,w0,w1,w2,w4,w5,w335],[w13,w0,w1,w2,w4,w5,w335],[w6,w0,w1,w2,w4,w5,w335],[w0,w1,w2,w4,w71,w5,w335],[w185,w0,w1,w2,w4,w5,w335],[w0,w1,w2,w4,w5,w118,w335],[w80,w0,w1,w2,w4,w5,w335],[w180,w0,w1,w2,w4,w5,w335],[w333,w0,w1,w2,w4,w5,w335],[w0,w1,w2,w4,w5,w335,w523],[w403,w0,w1,w2,w4,w5,w335],[w461,w0,w1,w2,w4,w5,w335],[w0,w11,w1,w2,w4,w5,w335],[w0,w1,w2,w4,w120,w5,w335],[w0,w136,w1,w2,w4,w5,w335],[w0,w1,w2,w4,w5,w39,w335],[w0,w2,w4,w5,w39,w335],[w74,w0,w1,w2,w4,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 261) (nx := stop_x_7) (decHints stop_P 1707 [1964771977291776324,1100080917306721348,5624789511012828229,1085697423577263681,2168218436131302934,17718448405903111140,1006379554429758370,13897956777368018732,3174459563308974578,2234360663416156267,16433988310715757561,1446803456760348178,1229958860896473408,1207247347840561499,1301841631948771603,15334989556530093569,16293462898496426736,1950077406347871297,1238925376089757889,1244138093339021569,1243015573636256788,5561383968870318100,13897911964135637215,16293462898496418292,12989607562958869569,14143770737684778049,2180661686770614464,3336357417366897138,1679580273101103425,16437608809215037230,16786117048918139639,10307996337296100352,918965421408973022,2238834514069340364,630575476418736674,6573948532229357964,12809859373531405148,2572219888382099907,13208795018541154140,13352909789227715344,1157443843456603120,3394094544248213744,16135617912114315521,11307892099394033344,12708097136634051996,11285137908412646851,1264647381706990045,1950586739510614209,1008085996208763153,11224079530209512828,3314896482816024333,1328299183049671023,11500804907141099804,3755844718196113904,1959416870200438531,6643023907537400547,1088269341267538193,797331958996603153,3535520368577163537,1382942733137015089,5906101543624765740,6778448790856624940,4566108229633773915,1445959074799664659,3690715233488581438,1274818977481188083,14826794684440179035,4597050470975979836,17802150730439380429,1287766786907938609,12685304463541539090,8024070888501756160,12804225707093112246,1280905485679505856,17492556146615978769,797389683253403933,16227467873852528959,12779510447580580657,16128781607763907349,4489827974599613201,8012817916035969883,7725571389493828408,3186701304947986255,11092666331838946803,1238801150080139745,1279334676020597169,2440706774132637889,3472241957893250582,5749971916054150113,2441973672660749760,196452706564587810,17419096397578548977,13885086999809579875,3509929947054524085,2158524994399707615,18311373400647275283,17368994740465349072,1230083105028508467,14335245626140398098,15059314917647446546,4567772689759008319,17450621615778812150,3418068957466946403,16130197533004341375,11500834666129767217,1467631342282931742,3593609805549154783,13897952292802251215,2170807446651662553,14828600612548055473,13911913990025260489,17501323632656191504,144750035549102346,2171212355996856897,3755427878418910220,17723038039046550066,1202754741802307761,2387225703656579362,18401464063719726866,13898097415210118157,16117272556925095418,17777750481898972737,16301608067515202573,1274873704762906610,13911901875272225115,17371246996465062160,16223339534091280739,16112570008325924855,15906959457452344720,1008034317858311664,14743602774652166745,11178668040125555887,16001821692309587012,10095738032452013708,307427970535146510,16430333107030459460,16056420916966268420,14042290858355924467,1292802323665198597,1805664088956685632,1228357969818419456,1302128114778729200,553731667237012484,121597306943455236,5614878223232879963,65515371943084255,13874165485331677742,1460325301996225025,1967989770060817428,5243470090954097716,5309537537096893532,12615972407201383294,113421351325205002,1157454454629528577,1286605397970210579,16912162373143367936,4899920792693680960,10183897336116291,12806746812353019940,9154334464924103098,13835211999798225588,158246404077256712,46146411481399298,17559849360990171359,2746615236493510173,16911719334835085791,16915431340403727862,17689890862371041329,18424893925541049885,4900482188303344437,18425424207771091988,5243346934645777419,4918568830684480652,16002487124528685535,8859782212918162500,6856151973474726980,9796530371427578947,3589423808693366523,2534383235675058623,15347]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w74,w0,w2,w4,w5,w335],[w240,w0,w1,w2,w4,w5,w335],[w0,w525,w1,w2,w4,w5,w335],[w0,w1,w2,w4,w5,w335,w338],[w526,w0,w1,w2,w4,w5,w335],[w336,w0,w1,w2,w4,w5,w335],[w183,w0,w1,w4,w5,w335],[w0,w1,w2,w184,w4,w5,w335],[w0,w1,w2,w4,w5,w8,w335],[w0,w1,w2,w327,w4,w5,w335],[w0,w1,w2,w327,w5,w335],[w0,w1,w2,w4,w5,w335,w468],[w491,w0,w1,w2,w4,w5,w335],[w330,w0,w1,w2,w4,w5,w335],[w330,w0,w1,w2,w5,w335],[w0,w1,w2,w4,w519,w5,w335],[w0,w1,w2,w4,w5,w335,w376],[w521,w0,w1,w2,w4,w5,w335],[w357,w0,w1,w2,w4,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 261) (nx := stop_x_7) (decHints stop_P 1578 [13813726559035724820,6856155110065692495,18095386883591719603,17404707427721482993,18138237533586584006,12042048287073497886,16653738300640293343,3567377810378944991,12946629791686270483,3585740758434131505,1243612737808123020,2387243364023087412,3765911163972567873,16365520295200752644,5611838346318922817,10107275706219371294,307164250995050692,1954812000479204,15928618229295210607,5710847189253751328,3175812897308414664,702281312772415265,5386024847607693791,8643533859775856704,13897934688041051200,9222261487697661439,409857252932984366,39416134125482558,3467254400890702016,4905515829844520960,4734484267008123924,13543947271200869406,1459241270551245892,16438952432670479428,17504261258961001510,144713992579965525,12817254366885970658,14042377577016875777,2180586711180837640,940673021025262127,8007933336782700801,18085043209576989,17428970415291664372,17442174235355176736,2585099311345765645,16084147787053007247,2158166631627305873,10511175371122138985,9366853023872115129,18176444529688837423,16641793439976214356,18249112786173968863,8133262392927651101,13256766917268758322,3499823945878591475,17550304491621711551,4593450134241840979,17513459073763684559,2176276574847064605,4090186432737156203,2164194481487954828,12912694452191876067,17524389278021115441,265813787798174237,241887274766055311,865786232425021503,8367122725424119824,2157224435725108123,233633851405763479,13777410458224275504,409857459091413822,567952402145714655,12941360771175942287,481887359363833609,13097520751557065920,4254841555949891782,6645955213001158748,15838071835941653611,6668806904665017040,2331748331725649348,17689859300700851696,15780648287443476251,15806292308017261851,12527797261050761435,3085578942861401005,3873592322809871138,415378515064762368,17824965996722106591,3428921234697657221,6691132633620017707,15273148192554611407,15801708528122789711,17776234657065216722,16102090445797096221,2519748747452084337,15770966931606974863,6678032147409460666,18268279453676587663,5547504412958600031,11592033290253365728,572762187860024835,11385382157872267746,4470033738750626943,17568787599692374239,135763245420984845,16150999370155687963,17301703875968774100,2360462495403010845,2605544092032020959,12514696439464833563,9007414475080242,12947853046870955698,2513043974764543174,265714577582060064,4462290206950609840,16150475269144978575,13839579298829123105,409857290533899264,126627463183735552,16131825560983706624,17978615101161148367,10600903691521219634,1040859133637734178,14978936969346743358,10308704100624695263,9653288909006635015,17319982816051274208,5484804886595035336,657434861511886320,17595560436977897968,2161058914844110788,1139688173290332851,1112915962849332143,10375727284349567490,17448846974076596166,15123969297564531741,3949429494377986493,3301670257279311409,3763252127975355035,1958557736266023391,2032745335313511219,13970055142510801379,2441834132177628726,14033391932151280414,16339936799101132601,3612751263633776114,2607060249544372706,12744964514927092768,12923962185675125557,9003358805364448033,2616347082064959731,17438531631462882366,2643858318978855820,18166943864631268579,2179055038640476639,13971040354249714932,3734011153154322881,14034377094175318574,4481611723524152889,12843760233079517666,2157676210209901049,16069408936034426717,16094665456772925393,12805054113246460369,2061251908573395185,12899138554326888994,2158312306845234613,17451061095033855761,3646558709076957975,2528804123497078258,3696063258046083870,11184045031577292019,14973094343011417999,2537710081181020708,9010]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 39 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[w0,w1,w2,w4,w5,w335]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 39) (nx := stop_x_8) (decHints stop_P 53 [2169346294523426063,11743469232148510479,18171870535279114271,10127665363024747425,17820693106358611999,2013945005382442880,13987918698208239470,17960237632906785217,3387827593032646544,2]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 364510898251860104
def wit : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [12, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 13]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 32) (p1 := 34) (p2 := 35) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127032__k12

theorem PEqualNP.Outside.V_meta_127032__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (364510898251860104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (364510898251860104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127032__k12.upper, PEqualNP.Outside.V_meta_127032__k12.lower⟩
