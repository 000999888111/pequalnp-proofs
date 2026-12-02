import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127142__k12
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

def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)

def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)

def w0 : Nat := 0xf0000000f0

def w1 : Nat := 0xf0c00000f0c

def w2 : Nat := 0x303000003030

def w3 : Nat := 0x330000003300

def w4 : Nat := 0xc0f00000c0f0

def w5 : Nat := 0xf0c00000f0c0

def w6 : Nat := 0xf0f00000f0f0

def w7 : Nat := 0xf3f00000f3f0

def w8 : Nat := 0xf4f40000f4f4

def w9 : Nat := 0xfcfc0000fcfc

def w10 : Nat := 0xff000000ff00

def w11 : Nat := 0xffcc0000ffcc

def w12 : Nat := 0xfff00000fff0

def w13 : Nat := 0xfffc0000fffc

def w14 : Nat := 0xc000c000c000c

def w15 : Nat := 0x30333000303330

def w16 : Nat := 0x30f0f00030f0f0

def w17 : Nat := 0x30ff300030ff30

def w18 : Nat := 0x30fffc0030fffc

def w19 : Nat := 0x33330000333300

def w20 : Nat := 0x33f0f00033f0f0

def w21 : Nat := 0xcc00cc00cc00cc

def w22 : Nat := 0xf000f000f000f0

def w23 : Nat := 0xf0f0f000f0f0f0

def w24 : Nat := 0xf0fff000f0fff0

def w25 : Nat := 0xf0fffc00f0fffc

def w26 : Nat := 0xfc00fc00fc00fc

def w27 : Nat := 0xfcfcfc00fcfcfc

def w28 : Nat := 0xfcfffc00fcfffc

def w29 : Nat := 0xff000000ff0000

def w30 : Nat := 0xff00cc00ff00cc

def w31 : Nat := 0xff00f000ff00f0

def w32 : Nat := 0xfff0f000fff0f0

def w33 : Nat := 0xffff0000ffff00

def w34 : Nat := 0x300030003000300

def w35 : Nat := 0x303000003030000

def w36 : Nat := 0x303030003030300

def w37 : Nat := 0x303303003033030

def w38 : Nat := 0x303330003033300

def w39 : Nat := 0x303fcfc0303fcfc

def w40 : Nat := 0x504050405040504

def w41 : Nat := 0x700070007000700

def w42 : Nat := 0x707070007070700

def w43 : Nat := 0xa0a0a0a0a0a0a0a

def w44 : Nat := 0xb000b000b000b00

def w45 : Nat := 0xb0a0b0a0b0a0b0a

def w46 : Nat := 0xb0abbaa0b0abbaa

def w47 : Nat := 0xc0c0f0c0c0c0f0c

def w48 : Nat := 0xf000f000f000f00

def w49 : Nat := 0xf00fff00f00fff0

def w50 : Nat := 0xf030f000f030f00

def w51 : Nat := 0xf0c0c0c0f0c0c0c

def w52 : Nat := 0xf0c0f0c0f0c0f0c

def w53 : Nat := 0xf0cffcc0f0cffcc

def w54 : Nat := 0xf0f00000f0f0000

def w55 : Nat := 0xf0f0c0c0f0f0c0c

def w56 : Nat := 0xf0f0f000f0f0f00

def w57 : Nat := 0xf0f0f0c0f0f0f0c

def w58 : Nat := 0xf0f3c3c0f0f3c3c

def w59 : Nat := 0xf0f3f0c0f0f3f0c

def w60 : Nat := 0xf0ff0f00f0ff0f0

def w61 : Nat := 0xf0ffcfc0f0ffcfc

def w62 : Nat := 0xf0fff000f0fff00

def w63 : Nat := 0xf0fff0c0f0fff0c

def w64 : Nat := 0xf0fffcc0f0fffcc

def w65 : Nat := 0xf0ffff00f0ffff0

def w66 : Nat := 0xf3f0f0c0f3f0f0c

def w67 : Nat := 0x3000330030003300

def w68 : Nat := 0x3000f0f03000f0f0

def w69 : Nat := 0x3000ff003000ff00

def w70 : Nat := 0x3030303030303030

def w71 : Nat := 0x3030333030303330

def w72 : Nat := 0x3030ff303030ff30

def w73 : Nat := 0x3200320032003200

def w74 : Nat := 0x3300030033000300

def w75 : Nat := 0x3300330033003300

def w76 : Nat := 0x3300333033003330

def w77 : Nat := 0x3300f3f03300f3f0

def w78 : Nat := 0x3303030033030300

def w79 : Nat := 0x3303330033033300

def w80 : Nat := 0x3330303033303030

def w81 : Nat := 0x3330330033303300

def w82 : Nat := 0x3330333033303330

def w83 : Nat := 0x3333000033330000

def w84 : Nat := 0x3333303033333030

def w85 : Nat := 0x3333330033333300

def w86 : Nat := 0x3333333033333330

def w87 : Nat := 0x3333f0f03333f0f0

def w88 : Nat := 0x3f000f003f000f00

def w89 : Nat := 0x3f0f00003f0f0000

def w90 : Nat := 0x3f0f33003f0f3300

def w91 : Nat := 0x4444444444444444

def w92 : Nat := 0x444444f4444444f4

def w93 : Nat := 0x4444545444445454

def w94 : Nat := 0x4444554444445544

def w95 : Nat := 0x4444f4f44444f4f4

def w96 : Nat := 0x44f444f444f444f4

def w97 : Nat := 0x44f4f4f444f4f4f4

def w98 : Nat := 0x4544454445444544

def w99 : Nat := 0x4545444445454444

def w100 : Nat := 0x5444544454445444

def w101 : Nat := 0x5444554454445544

def w102 : Nat := 0x5454545454545454

def w103 : Nat := 0x5505440455054404

def w104 : Nat := 0x5505550455055504

def w105 : Nat := 0x5544444455444444

def w106 : Nat := 0x5544454455444544

def w107 : Nat := 0x5544554455445544

def w108 : Nat := 0x5544f5f45544f5f4

def w109 : Nat := 0x5555444455554444

def w110 : Nat := 0x7747774477477744

def w111 : Nat := 0x8888888888888888

def w112 : Nat := 0x8888bb888888bb88

def w113 : Nat := 0x8888f8f88888f8f8

def w114 : Nat := 0x88bbbb8888bbbb88

def w115 : Nat := 0x88f8f8f888f8f8f8

def w116 : Nat := 0x8a8a8a8a8a8a8a8a

def w117 : Nat := 0xaa0aaa0aaa0aaa0a

def w118 : Nat := 0xaaaaaaaaaaaaaaaa

def w119 : Nat := 0xaaaafafaaaaafafa

def w120 : Nat := 0xaafaaafaaafaaafa

def w121 : Nat := 0xb888bb88b888bb88

def w122 : Nat := 0xbabababababababa

def w123 : Nat := 0xbb000b00bb000b00

def w124 : Nat := 0xbbaa0b0abbaa0b0a

def w125 : Nat := 0xbbaabbaabbaabbaa

def w126 : Nat := 0xbbaabbbabbaabbba

def w127 : Nat := 0xbbaafbfabbaafbfa

def w128 : Nat := 0xbbabbbaabbabbbaa

def w129 : Nat := 0xbbbabbbabbbabbba

def w130 : Nat := 0xbbbbaaaabbbbaaaa

def w131 : Nat := 0xbbbbbbaabbbbbbaa

def w132 : Nat := 0xc0c0f0f0c0c0f0f0

def w133 : Nat := 0xc0f0c0f0c0f0c0f0

def w134 : Nat := 0xc8c8c8fac8c8c8fa

def w135 : Nat := 0xc8c8fac8c8c8fac8

def w136 : Nat := 0xc8c8fafac8c8fafa

def w137 : Nat := 0xc8fac8fac8fac8fa

def w138 : Nat := 0xcc00ff00cc00ff00

def w139 : Nat := 0xccc0ccc0ccc0ccc0

def w140 : Nat := 0xccc0fff0ccc0fff0

def w141 : Nat := 0xcccccccccccccccc

def w142 : Nat := 0xccccccfcccccccfc

def w143 : Nat := 0xccccf0f0ccccf0f0

def w144 : Nat := 0xccccfcfcccccfcfc

def w145 : Nat := 0xccccff00ccccff00

def w146 : Nat := 0xccccffccccccffcc

def w147 : Nat := 0xccccfffcccccfffc

def w148 : Nat := 0xccfcccfcccfcccfc

def w149 : Nat := 0xccfcfcfcccfcfcfc

def w150 : Nat := 0xccfcfffcccfcfffc

def w151 : Nat := 0xccff0000ccff0000

def w152 : Nat := 0xccffc0f0ccffc0f0

def w153 : Nat := 0xccffccccccffcccc

def w154 : Nat := 0xccffffccccffffcc

def w155 : Nat := 0xcf00cf00cf00cf00

def w156 : Nat := 0xcfcccfcccfcccfcc

def w157 : Nat := 0xcfcfcccccfcfcccc

def w158 : Nat := 0xcfcfcf00cfcfcf00

def w159 : Nat := 0xcfcfcfcccfcfcfcc

def w160 : Nat := 0xcfcffcfccfcffcfc

def w161 : Nat := 0xcfcfffcccfcfffcc

def w162 : Nat := 0xdcdcdcdcdcdcdcdc

def w163 : Nat := 0xeafaeafaeafaeafa

def w164 : Nat := 0xeeeeeeeeeeeeeeee

def w165 : Nat := 0xf0000f00f0000f00

def w166 : Nat := 0xf000f000f000f000

def w167 : Nat := 0xf000f030f000f030

def w168 : Nat := 0xf000f0f0f000f0f0

def w169 : Nat := 0xf000f300f000f300

def w170 : Nat := 0xf000ff00f000ff00

def w171 : Nat := 0xf030f030f030f030

def w172 : Nat := 0xf0c0c0f0f0c0c0f0

def w173 : Nat := 0xf0c0f0c0f0c0f0c0

def w174 : Nat := 0xf0c0f0f0f0c0f0f0

def w175 : Nat := 0xf0c0ffccf0c0ffcc

def w176 : Nat := 0xf0f00000f0f00000

def w177 : Nat := 0xf0f03000f0f03000

def w178 : Nat := 0xf0f0c0c0f0f0c0c0

def w179 : Nat := 0xf0f0c0f0f0f0c0f0

def w180 : Nat := 0xf0f0f000f0f0f000

def w181 : Nat := 0xf0f0f0c0f0f0f0c0

def w182 : Nat := 0xf0f0f0f0f0f0f0f0

def w183 : Nat := 0xf0f0f3f0f0f0f3f0

def w184 : Nat := 0xf0f0fff0f0f0fff0

def w185 : Nat := 0xf0f0fffcf0f0fffc

def w186 : Nat := 0xf0f30000f0f30000

def w187 : Nat := 0xf0f3f0f0f0f3f0f0

def w188 : Nat := 0xf0f3f3f0f0f3f3f0

def w189 : Nat := 0xf0fcf0fcf0fcf0fc

def w190 : Nat := 0xf0ff0000f0ff0000

def w191 : Nat := 0xf0fff0f0f0fff0f0

def w192 : Nat := 0xf2f2f2f2f2f2f2f2

def w193 : Nat := 0xf333f000f333f000

def w194 : Nat := 0xf3f03300f3f03300

def w195 : Nat := 0xf3f0f3f0f3f0f3f0

def w196 : Nat := 0xf3f3f0f0f3f3f0f0

def w197 : Nat := 0xf3f3f3f0f3f3f3f0

def w198 : Nat := 0xf400f400f400f400

def w199 : Nat := 0xf400ff00f400ff00

def w200 : Nat := 0xf444f444f444f444

def w201 : Nat := 0xf444f4f4f444f4f4

def w202 : Nat := 0xf4f4f444f4f4f444

def w203 : Nat := 0xf4f4f4f4f4f4f4f4

def w204 : Nat := 0xf555f444f555f444

def w205 : Nat := 0xf5f4f5f4f5f4f5f4

def w206 : Nat := 0xf8f8f8f8f8f8f8f8

def w207 : Nat := 0xf8f8fbf8f8f8fbf8

def w208 : Nat := 0xf8fbfbf8f8fbfbf8

def w209 : Nat := 0xfabafabafabafaba

def w210 : Nat := 0xfac8c8c8fac8c8c8

def w211 : Nat := 0xfac8fac8fac8fac8

def w212 : Nat := 0xfac8fafafac8fafa

def w213 : Nat := 0xfaeafaeafaeafaea

def w214 : Nat := 0xfaeafafafaeafafa

def w215 : Nat := 0xfafafac8fafafac8

def w216 : Nat := 0xfafafafafafafafa

def w217 : Nat := 0xfafafbfafafafbfa

def w218 : Nat := 0xfbfafbfafbfafbfa

def w219 : Nat := 0xfc00fc00fc00fc00

def w220 : Nat := 0xfc00fcfcfc00fcfc

def w221 : Nat := 0xfc00ff00fc00ff00

def w222 : Nat := 0xfcccfcccfcccfccc

def w223 : Nat := 0xfcccfcfcfcccfcfc

def w224 : Nat := 0xfcccffccfcccffcc

def w225 : Nat := 0xfcfcccccfcfccccc

def w226 : Nat := 0xfcfcfc00fcfcfc00

def w227 : Nat := 0xfcfcfcccfcfcfccc

def w228 : Nat := 0xfcfcfcfcfcfcfcfc

def w229 : Nat := 0xfcfcfffcfcfcfffc

def w230 : Nat := 0xfcffccccfcffcccc

def w231 : Nat := 0xfcfff0f0fcfff0f0

def w232 : Nat := 0xff000000ff000000

def w233 : Nat := 0xff000300ff000300

def w234 : Nat := 0xff000b00ff000b00

def w235 : Nat := 0xff000f00ff000f00

def w236 : Nat := 0xff00cc00ff00cc00

def w237 : Nat := 0xff00cf00ff00cf00

def w238 : Nat := 0xff00f000ff00f000

def w239 : Nat := 0xff00ff00ff00ff00

def w240 : Nat := 0xff00ff30ff00ff30

def w241 : Nat := 0xff00fff0ff00fff0

def w242 : Nat := 0xff030000ff030000

def w243 : Nat := 0xff030300ff030300

def w244 : Nat := 0xff03ff00ff03ff00

def w245 : Nat := 0xff0cff0cff0cff0c

def w246 : Nat := 0xff0f0000ff0f0000

def w247 : Nat := 0xff0f0f00ff0f0f00

def w248 : Nat := 0xff0f0f0cff0f0f0c

def w249 : Nat := 0xff0fcc00ff0fcc00

def w250 : Nat := 0xff0fcc0cff0fcc0c

def w251 : Nat := 0xff0fcf0cff0fcf0c

def w252 : Nat := 0xff0ff000ff0ff000

def w253 : Nat := 0xff0fff00ff0fff00

def w254 : Nat := 0xff0fff0cff0fff0c

def w255 : Nat := 0xff0ffff0ff0ffff0

def w256 : Nat := 0xff303030ff303030

def w257 : Nat := 0xff30ff30ff30ff30

def w258 : Nat := 0xff33ff00ff33ff00

def w259 : Nat := 0xff44fff4ff44fff4

def w260 : Nat := 0xffc0fff0ffc0fff0

def w261 : Nat := 0xffcc0000ffcc0000

def w262 : Nat := 0xffcc0f0cffcc0f0c

def w263 : Nat := 0xffccccccffcccccc

def w264 : Nat := 0xffcccfccffcccfcc

def w265 : Nat := 0xffccf0c0ffccf0c0

def w266 : Nat := 0xffccffccffccffcc

def w267 : Nat := 0xffccfffcffccfffc

def w268 : Nat := 0xffcf0000ffcf0000

def w269 : Nat := 0xffcfccccffcfcccc

def w270 : Nat := 0xffcfcfccffcfcfcc

def w271 : Nat := 0xffcfffccffcfffcc

def w272 : Nat := 0xfff0ccc0fff0ccc0

def w273 : Nat := 0xfff0f0f0fff0f0f0

def w274 : Nat := 0xfff0fcf0fff0fcf0

def w275 : Nat := 0xfff0ff00fff0ff00

def w276 : Nat := 0xfff0ffc0fff0ffc0

def w277 : Nat := 0xfff0fff0fff0fff0

def w278 : Nat := 0xfff4fff4fff4fff4

def w279 : Nat := 0xfffcfcfcfffcfcfc

def w280 : Nat := 0xfffcfffcfffcfffc

def w281 : Nat := 0xffff0000ffff0000

def w282 : Nat := 0xffff0030ffff0030

def w283 : Nat := 0xffff00f0ffff00f0

def w284 : Nat := 0xffff00f4ffff00f4

def w285 : Nat := 0xffff00fcffff00fc

def w286 : Nat := 0xffff0300ffff0300

def w287 : Nat := 0xffff0b00ffff0b00

def w288 : Nat := 0xffff0f00ffff0f00

def w289 : Nat := 0xffff0f0cffff0f0c

def w290 : Nat := 0xffff0f3cffff0f3c

def w291 : Nat := 0xffff3030ffff3030

def w292 : Nat := 0xffff3300ffff3300

def w293 : Nat := 0xffffc0f0ffffc0f0

def w294 : Nat := 0xffffccccffffcccc

def w295 : Nat := 0xffffccfcffffccfc

def w296 : Nat := 0xffffcf00ffffcf00

def w297 : Nat := 0xffffcfccffffcfcc

def w298 : Nat := 0xfffff0f0fffff0f0

def w299 : Nat := 0xfffff3f0fffff3f0

def w300 : Nat := 0xfffff4f4fffff4f4

def w301 : Nat := 0xfffff8f8fffff8f8

def w302 : Nat := 0xfffffcfcfffffcfc

def w303 : Nat := 0xffffff00ffffff00

def w304 : Nat := 0xffffffccffffffcc

def w305 : Nat := 0xfffffff0fffffff0

def w306 : Nat := 0xfffffff8fffffff8

def w307 : Nat := 0xffffffff00000000

def n9_T : Nat := 0x7474747474747474
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[2,4,5,6],[0,1,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,16,32,64]
def n9_QM : List Nat := [1,2,8,0x80]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 15 4 4 16 0x1111 0xffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d2_0 : List (List Nat) := [[w118,w141,w182]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2_0 : LevelN true n9_T 2 n9_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n9_cfg (LevelN_nil true n9_T 1) rfl rfl (by decide +kernel)
def n9_d2 : List (List Nat) := n9_d2_0
theorem n9_l2 : LevelN true n9_T 2 n9_d2 := n9_l2_0
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 1 = n9_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 3 :=
  lowSearch n9_B n9_l2 (by decide +kernel)

def n16_T : Nat := 0x7e7e7e7e7e7e7e7e
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,4,8,16,32,64]
def n16_QM : List Nat := [1,0x80]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 3 6 2 4 0x555 0xfff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d2_0 : List (List Nat) := [[w111,w164,w182],[w118,w141,w192],[w116,w141,w182]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2_0 : LevelN true n16_T 2 n16_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n16_cfg (LevelN_nil true n16_T 1) rfl rfl (by decide +kernel)
def n16_d2 : List (List Nat) := n16_d2_0
theorem n16_l2 : LevelN true n16_T 2 n16_d2 := n16_l2_0
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 3 = n16_d2.length := by decide +kernel
def n16_d3_0 : List (List Nat) := [[w111,w118,w141,w182],[w118,w141,w164,w182],[w43,w118,w141,w182]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 :=
  levelStep_fast (nl := 3) (nx := n16_x2) (hintWords 16 16 [0xb400]) n16_cfg n16_l2 n16_len2 rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 3 = n16_d3.length := by decide +kernel
def n16_d4_0 : List (List Nat) := [[w118,w141,w182]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 :=
  levelStep_fast (nl := 3) (nx := n16_x3) (hintWords 32 12 [0x8a1497088359420]) n16_cfg n16_l3 n16_len3 rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 :=
  lowSearch n16_B n16_l4 (by decide +kernel)

def n19_T : Nat := 0x7676767676767676
def n19_R : List Nat := [0,1,2]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[],[0]],[1,2,4,5,6],[0,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,16,32,64]
def n19_QM : List Nat := [1,8,0x80]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 7 5 3 8 0x1249 0x7fff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d1_0 : List (List Nat) := [[w118,w162]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l1_0 : LevelN true n19_T 1 n19_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n19_cfg (LevelN_nil true n19_T 0) rfl rfl (by decide +kernel)
def n19_d1 : List (List Nat) := n19_d1_0
theorem n19_l1 : LevelN true n19_T 1 n19_d1 := n19_l1_0
def n19_x1 := toC16 n19_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len1 : 1 = n19_d1.length := by decide +kernel
def n19_d2_0 : List (List Nat) := [[w118,w141,w216],[w70,w118,w141]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2_0 : LevelN true n19_T 2 n19_d2_0 :=
  levelStep_fast (nl := 1) (nx := n19_x1) (hintWords 2 64 [1]) n19_cfg n19_l1 n19_len1 rfl (by decide +kernel)
def n19_d2 : List (List Nat) := n19_d2_0
theorem n19_l2 : LevelN true n19_T 2 n19_d2 := n19_l2_0
def n19_x2 := toC16 n19_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len2 : 2 = n19_d2.length := by decide +kernel
def n19_d3_0 : List (List Nat) := [[w118,w141,w182]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 :=
  levelStep_fast (nl := 2) (nx := n19_x2) (hintWords 4 32 [0x6c]) n19_cfg n19_l2 n19_len2 rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 :=
  lowSearch n19_B n19_l3 (by decide +kernel)

def n21_T : Nat := 0x3776377637763776
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n21_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s1 : SliceProp true n21_R n21_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n21_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s2 : SliceProp true n21_R n21_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n21_B n19_B n19_L (by decide +kernel)
def n21_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0xf0f,4,[0,1,3],false),(0xff,4,[0,1,2],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n21_s0
  · exact n21_s1
  · exact n21_s2
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(1,[]),(1,[(1,1,2)]),(2,[(1,1,2)]),(2,[]),(0,[(2,0,2),(1,1,3)]),(0,[(2,0,2),(2,1,3)]),(0,[(2,0,1),(1,2,3)]),(0,[(3,0,1),(1,2,3)]),(1,[(3,1,2),(1,0,3)]),(0,[(3,0,2),(1,1,3)]),(1,[(3,1,2)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[],[2]],[1,2,4,5,6,8,9,10,12,13],[0,3,7,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,4,16,32,64,0x100,0x200,0x400,0x1000,0x2000]
def n21_QM : List Nat := [1,8,0x80,0x800,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 21 21 63 10 6 64 0x41041041041041 0xfffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d3_0 : List (List Nat) := [[w21,w141,w209,w239],[w129,w141,w182,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0x24b]) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_d3 : List (List Nat) := n21_d3_0
theorem n21_l3 : LevelN true n21_T 3 n21_d3 := n21_l3_0
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 2 = n21_d3.length := by decide +kernel
def n21_d4_0 : List (List Nat) := [[w21,w118,w141,w182,w266],[w118,w141,w182,w239,w280],[w26,w118,w141,w182,w239],[w21,w118,w141,w189,w239],[w118,w141,w182,w189,w239],[w118,w141,w182,w245],[w14,w118,w141,w182,w239],[w21,w118,w141,w171,w239],[w21,w118,w141,w182,w277],[w118,w139,w141,w182,w239],[w82,w118,w141,w182,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 :=
  levelStep_fast (nl := 2) (nx := n21_x3) (hintWords 32 12 [0x741d08420f72c0b,0x148cc168aaab]) n21_cfg n21_l3 n21_len3 rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 11 = n21_d4.length := by decide +kernel
def n21_d5_0 : List (List Nat) := [[w118,w141,w182,w228,w239],[w21,w118,w141,w182,w239],[w118,w141,w182,w239,w277]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5_0 : LevelN true n21_T 5 n21_d5_0 :=
  levelStep_fast (nl := 11) (nx := n21_x4) (hintWords 64 10 [0x28a041040040041,0x58d30a8022832a0,0x60a10d006180357,0x18615528a71b959,0x1c735d34d54d186,0x74da0a1c01c01c7,0x24d28a28a7db59e,0xa20d]) n21_cfg n21_l4 n21_len4 rfl (by decide +kernel)
def n21_d5 : List (List Nat) := n21_d5_0
theorem n21_l5 : LevelN true n21_T 5 n21_d5 := n21_l5_0
def n21_x5 := toC16 n21_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len5 : 3 = n21_d5.length := by decide +kernel
def n21_d6_0 : List (List Nat) := [[w118,w141,w182,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l6_0 : LevelN true n21_T 6 n21_d6_0 :=
  levelStep_fast (nl := 3) (nx := n21_x5) (hintWords 32 12 [0,0x6db0d566aa00000,0x6aaea]) n21_cfg n21_l5 n21_len5 rfl (by decide +kernel)
def n21_d6 : List (List Nat) := n21_d6_0
theorem n21_l6 : LevelN true n21_T 6 n21_d6 := n21_l6_0
def n21_x6 := toC16 n21_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len6 : 1 = n21_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 7 :=
  lowSearch n21_B n21_l6 (by decide +kernel)

def n23_T : Nat := 0x1554155415541554
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n23_B n16_B n16_L (by decide +kernel)
def n23_Z : List SliceD := [(0x5555,5,[1,2,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[2,4,6,8,10,12],[0,1,3,5,7,9,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [4,16,64,0x100,0x400,0x1000]
def n23_QM : List Nat := [1,2,8,32,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 13 13 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d5_0 : List (List Nat) := [[w118,w141,w182,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_0 : LevelN true n23_T 5 n23_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0,0xcba98765432100]) n23_cfg (LevelN_nil true n23_T 4) rfl rfl (by decide +kernel)
def n23_d5 : List (List Nat) := n23_d5_0
theorem n23_l5 : LevelN true n23_T 5 n23_d5 := n23_l5_0
def n23_x5 := toC16 n23_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len5 : 1 = n23_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 6 :=
  lowSearch n23_B n23_l5 (by decide +kernel)

def n24_T : Nat := 0x7774777477747774
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n24_B n9_B n9_L (by decide +kernel)
def n24_Z : List SliceD := [(0xf0f,3,[0,1,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[2,4,5,6,8,9,10,12,13,14],[0,1,3,7,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n24_QM : List Nat := [1,2,8,0x80,0x800,0x8000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d3_0 : List (List Nat) := [[w118,w141,w182,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 :=
  lowSearch n24_B n24_l3 (by decide +kernel)

def n26_T : Nat := 0x3734373437343734
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n26_B n19_B n19_L (by decide +kernel)
def n26_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[2,4,5,8,9,10,12,13],[0,1,3,6,7,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [4,16,32,0x100,0x200,0x400,0x1000,0x2000]
def n26_QM : List Nat := [1,2,8,64,0x80,0x800,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d4_0 : List (List Nat) := [[w118,w141,w182,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 1 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 :=
  lowSearch n26_B n26_l4 (by decide +kernel)

def n28_T : Nat := 0xf8c8f8c8f8c8f8c8
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[3,6,7,11,12,13,14,15],[0,1,2,4,5,8,9,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,64,0x80,0x800,0x1000,0x2000,0x4000,0x8000]
def n28_QM : List Nat := [1,2,4,16,32,0x100,0x200,0x400]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d3_0 : List (List Nat) := [[w118,w141,w182,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 1 = n28_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 4 :=
  lowSearch n28_B n28_l3 (by decide +kernel)

def n29_T : Nat := 0x737373407373734
def n29_R : List Nat := [0,1,2,3,4]
def n29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0x55555555,7,[1,2,3,4],false) :=
  mkSlice (w := 0) n29_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s1 : SliceProp true n29_R n29_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n29_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s2 : SliceProp true n29_R n29_T (0x11111111,5,[2,3,4],false) :=
  mkSlice (w := 0) n29_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s3 : SliceProp true n29_R n29_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n29_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s4 : SliceProp true n29_R n29_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n29_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s5 : SliceProp true n29_R n29_T (0xff00ff00,4,[0,1,2,4],true) :=
  mkSlice (w := 8) n29_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s6 : SliceProp true n29_R n29_T (0xffff,5,[0,1,2,3],false) :=
  mkSlice (w := 0) n29_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s7 : SliceProp true n29_R n29_T (0xffff0000,4,[0,1,2,3],true) :=
  mkSlice (w := 16) n29_B n28_B n28_L (by decide +kernel)
def n29_Z : List SliceD := [(0x55555555,7,[1,2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x11111111,5,[2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0xff00ff00,4,[0,1,2,4],true),(0xffff,5,[0,1,2,3],false),(0xffff0000,4,[0,1,2,3],true)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n29_s0
  · exact n29_s1
  · exact n29_s2
  · exact n29_s3
  · exact n29_s4
  · exact n29_s5
  · exact n29_s6
  · exact n29_s7
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(1,[]),(2,[]),(1,[(2,1,2)]),(1,[(0,1,3)]),(1,[(3,1,2)]),(1,[(1,1,2)]),(1,[(0,1,2)]),(4,[(3,0,1)]),(2,[(0,0,1)]),(6,[(3,0,1)]),(1,[(0,1,2),(1,1,2)]),(2,[(1,0,1)]),(0,[(2,1,2),(1,3,4)]),(0,[(2,1,3),(1,2,4)]),(0,[(2,1,3),(2,0,4)]),(1,[(2,1,3)]),(2,[(2,0,2)]),(1,[(2,1,3),(1,2,4)]),(0,[(2,1,3),(2,2,4)]),(1,[(2,1,2),(1,3,4)]),(2,[(2,0,1),(1,2,3)]),(1,[(2,1,3),(2,2,4)]),(2,[(2,0,2),(2,1,3)]),(0,[(3,1,2),(1,3,4)]),(2,[(3,0,1)]),(0,[(2,1,2),(2,3,4)]),(1,[(3,1,2),(1,3,4)]),(2,[(3,0,1),(1,2,3)]),(0,[(3,1,3),(2,2,4)]),(1,[(3,1,3),(2,2,4)]),(2,[(3,0,2),(2,1,3)]),(1,[(0,2,3)]),(2,[(0,1,2)]),(0,[(0,2,3),(1,2,3)]),(1,[(0,2,3),(1,2,3)]),(1,[(1,2,3),(0,2,3)]),(2,[(1,1,2),(0,1,2)]),(2,[(0,1,2),(1,1,2)]),(1,[(1,2,3)]),(2,[(1,1,2)]),(0,[(3,1,3),(1,2,4)]),(1,[(2,2,3)]),(2,[(2,1,2)]),(1,[(2,2,3),(1,1,4)]),(1,[(3,2,3),(2,1,4)]),(3,[]),(0,[(1,0,1),(0,0,1)]),(0,[(3,0,1),(1,0,1)]),(1,[(3,0,1),(1,0,1)]),(1,[(1,0,1)]),(2,[(0,0,1),(1,0,1)]),(4,[(1,0,2)]),(0,[(0,0,2),(1,1,4)]),(2,[(2,0,1),(2,2,3)]),(0,[(3,1,2),(1,0,4)]),(0,[(2,0,2),(1,1,4)]),(0,[(1,0,2),(3,1,4)]),(0,[(2,0,3),(1,1,4)]),(6,[(1,0,2)]),(0,[(1,0,1),(0,2,4)]),(0,[(1,0,1),(1,2,4)]),(0,[(1,0,1),(3,3,4)]),(0,[(3,0,2),(3,1,4)]),(0,[(0,2,3),(1,0,4)]),(0,[(2,0,2),(2,1,4)]),(1,[(3,0,1)]),(1,[(1,0,2)]),(1,[(1,0,2),(3,0,2)]),(0,[(0,0,1),(1,0,3)]),(1,[(3,0,3),(1,0,3)]),(0,[(3,0,2),(1,0,2)]),(1,[(3,0,2),(1,0,2)]),(0,[(1,0,2),(2,1,2)]),(2,[(1,0,2)]),(0,[(1,0,2),(0,0,1)]),(0,[(0,0,1),(1,3,4)]),(0,[(1,0,3),(0,1,3)]),(2,[(2,0,2),(1,1,3)]),(0,[(2,0,1),(1,3,4)]),(2,[(3,0,2),(1,1,3)]),(0,[(2,0,1),(1,2,4)]),(0,[(1,0,2),(0,1,4)]),(0,[(0,0,2),(1,3,4)]),(2,[(2,1,2),(1,0,3)]),(2,[(3,1,2),(2,0,3)]),(0,[(2,0,2),(1,3,4)]),(0,[(2,0,3),(1,2,4)]),(1,[(1,0,3)]),(2,[(1,0,1),(0,0,1)]),(0,[(1,0,3),(2,1,2)]),(0,[(1,0,2),(0,1,3)]),(0,[(1,0,2),(2,1,4)]),(0,[(1,0,3),(3,1,4)]),(0,[(1,0,3),(0,1,4)]),(0,[(1,0,2),(2,0,1)]),(0,[(1,0,3),(0,0,1)]),(0,[(3,0,2),(1,1,4)]),(0,[(2,0,1),(2,2,4)]),(1,[(3,0,2)]),(1,[(3,0,3)]),(0,[(3,0,3),(2,1,4)]),(0,[(2,0,2),(2,3,4)]),(0,[(3,0,3),(0,1,3)]),(0,[(3,0,2),(0,1,4)]),(2,[(2,0,1)]),(0,[(3,0,2),(0,0,1)]),(0,[(3,0,2),(2,0,1)]),(0,[(3,0,2),(2,1,3)]),(0,[(3,0,2),(0,1,3)]),(0,[(1,1,2),(2,1,2)]),(4,[(1,0,2),(1,2,3)]),(6,[(1,0,2),(1,2,3)]),(6,[(1,2,3),(1,0,2)]),(0,[(1,2,3),(2,1,2)]),(3,[(1,2,3)]),(0,[(3,2,3),(1,1,4)]),(0,[(2,2,3),(1,1,4)]),(0,[(3,2,3),(2,1,4)]),(0,[(1,2,3),(0,1,3)]),(0,[(3,2,3),(0,1,3)]),(4,[(1,2,3),(1,0,2)]),(6,[(2,0,2)]),(0,[(0,1,3),(3,2,4)]),(1,[(2,0,1)]),(0,[(1,0,1),(3,0,1)]),(0,[(3,0,1),(2,0,1)]),(4,[]),(5,[]),(0,[(1,1,2),(2,0,4)]),(2,[(0,0,2)]),(7,[]),(6,[(3,2,3)]),(6,[]),(0,[(0,0,2),(3,1,4)]),(4,[(3,2,3)]),(0,[(1,0,1),(3,2,4)]),(0,[(1,0,2),(1,1,4)]),(0,[(1,1,2),(3,0,4)]),(0,[(1,0,1),(0,3,4)]),(0,[(2,1,3),(1,0,4)]),(0,[(3,0,1),(3,3,4)]),(0,[(1,1,3),(2,0,4)]),(0,[(1,0,1),(1,3,4)]),(1,[(0,0,1)]),(0,[(3,0,1),(1,2,4)]),(0,[(3,0,1),(2,2,4)]),(0,[(0,0,1),(3,2,4)]),(0,[(3,0,1),(3,2,4)]),(0,[(3,0,1),(1,3,4)]),(0,[(1,0,3),(2,1,4)]),(0,[(1,0,2),(3,0,2)]),(1,[(0,0,1),(1,2,4)]),(1,[(2,0,1),(1,2,4)]),(1,[(2,0,2)]),(1,[(0,0,3),(1,2,4)]),(1,[(2,0,3),(1,2,4)]),(0,[(0,1,2),(1,0,2)]),(0,[(1,0,2),(0,1,2)]),(0,[(0,1,2),(3,0,2)]),(6,[(1,1,3)]),(4,[(1,1,3)]),(0,[(1,0,3),(1,1,3)]),(0,[(1,1,3),(1,0,3)]),(0,[(1,1,3),(3,0,3)]),(0,[(1,0,3),(1,1,4)]),(0,[(1,0,3),(3,1,3)]),(4,[(1,2,3)]),(0,[(1,0,3),(2,1,3)]),(0,[(3,0,3),(1,0,3)]),(6,[(1,2,3)]),(0,[(2,1,3),(1,0,3)]),(0,[(2,1,3),(3,0,3)]),(0,[(1,0,2),(3,1,2)]),(0,[(1,0,2),(1,1,2)]),(0,[(3,1,2),(1,0,2)]),(0,[(3,1,2),(3,0,2)]),(0,[(0,1,2),(1,0,4)]),(0,[(0,0,1),(1,2,4)]),(2,[(3,0,1),(2,2,3)]),(2,[(3,1,2),(1,0,3)]),(1,[(1,1,3)]),(0,[(0,2,3),(1,0,3)]),(0,[(1,0,3),(0,2,3)]),(0,[(0,2,3),(3,0,3)]),(0,[(1,0,3),(2,2,3)]),(2,[(3,1,2)]),(0,[(1,0,3),(1,2,3)]),(0,[(1,2,3),(1,0,3)]),(0,[(1,2,3),(3,0,3)]),(0,[(1,0,3),(1,2,4)]),(6,[(3,1,3)]),(0,[(1,0,3),(3,2,3)]),(0,[(1,0,3),(2,2,4)]),(0,[(1,0,2),(2,2,3)]),(0,[(1,0,2),(1,2,3)]),(0,[(2,2,3),(1,0,2)]),(0,[(2,2,3),(3,0,2)]),(0,[(2,2,3),(1,0,3)]),(0,[(2,2,3),(3,0,3)]),(0,[(1,0,3),(0,2,4)]),(0,[(1,0,3),(3,2,4)]),(0,[(1,2,3),(1,0,4)]),(0,[(1,0,2),(1,3,4)]),(0,[(1,2,3),(3,0,4)]),(0,[(1,0,2),(3,3,4)]),(0,[(1,0,2),(0,2,3)]),(0,[(1,0,2),(0,3,4)]),(0,[(2,2,3),(1,0,4)]),(0,[(3,0,2),(3,3,4)]),(0,[(1,2,3),(2,0,4)]),(0,[(0,1,2),(1,0,3)]),(0,[(1,0,3),(0,1,2)]),(0,[(0,1,2),(3,0,3)]),(0,[(1,0,3),(3,1,2)]),(0,[(1,1,2),(1,0,3)]),(0,[(1,0,3),(1,1,2)]),(0,[(1,1,2),(3,0,3)]),(0,[(1,0,2),(2,1,3)]),(0,[(1,0,2),(1,1,3)]),(0,[(2,1,3),(1,0,2)]),(0,[(2,1,3),(3,0,2)]),(0,[(3,1,2),(1,0,3)]),(0,[(3,1,2),(3,0,3)]),(0,[(1,0,3),(0,0,2)]),(0,[(1,0,3),(2,0,2)]),(0,[(1,0,2),(2,0,3)]),(0,[(1,0,2),(0,0,3)]),(4,[(2,0,2)]),(1,[(2,0,1),(2,2,4)]),(2,[(1,0,2),(0,0,2)]),(0,[(2,0,1),(2,3,4)]),(4,[(3,1,3),(1,2,4)]),(0,[(3,0,3),(0,1,4)]),(0,[(0,0,1),(0,3,4)]),(0,[(0,0,1),(2,3,4)]),(0,[(3,0,3),(1,2,4)]),(4,[(3,1,3)]),(0,[(3,0,3),(3,2,4)]),(0,[(0,0,3),(3,2,4)]),(0,[(1,1,2),(3,0,2)]),(0,[(1,1,2),(1,0,2)]),(0,[(3,0,2),(1,1,2)]),(0,[(3,0,2),(3,1,2)]),(0,[(3,0,3),(2,1,3)]),(1,[(3,1,3),(1,2,4)]),(0,[(1,2,3),(3,0,2)]),(0,[(1,2,3),(1,0,2)]),(0,[(3,0,2),(1,2,3)]),(0,[(3,0,2),(2,2,3)]),(0,[(3,0,3),(2,2,3)]),(0,[(3,0,3),(0,2,3)]),(0,[(3,0,2),(2,1,4)]),(6,[(3,1,3),(1,2,4)]),(2,[(2,1,2),(2,0,3)]),(0,[(3,0,2),(1,3,4)]),(0,[(3,0,2),(2,3,4)]),(0,[(3,0,2),(0,0,3)]),(0,[(3,0,2),(2,0,3)]),(0,[(3,0,2),(0,3,4)]),(0,[(0,1,3),(3,0,2)]),(0,[(0,1,3),(1,0,2)]),(0,[(3,0,2),(3,1,3)]),(0,[(1,1,3),(3,0,2)]),(0,[(1,1,3),(1,0,2)]),(0,[(3,0,2),(1,1,3)]),(0,[(3,0,3),(3,1,2)]),(0,[(3,0,3),(1,1,2)]),(0,[(3,0,3),(0,1,2)]),(0,[(0,1,3),(1,2,4)]),(0,[(1,2,3),(0,1,4)]),(0,[(1,2,3),(2,1,4)]),(0,[(1,1,2),(0,3,4)]),(0,[(3,1,3),(3,2,4)]),(0,[(0,1,2),(1,1,2)]),(0,[(1,1,2),(0,1,2)]),(0,[(0,1,2),(3,1,2)]),(0,[(3,1,2),(2,3,4)]),(0,[(0,1,2),(1,2,3)]),(0,[(1,2,3),(0,1,2)]),(0,[(0,1,2),(2,2,3)]),(0,[(1,1,2),(0,0,4)]),(0,[(1,1,3),(2,1,3)]),(0,[(1,1,3),(0,1,3)]),(0,[(2,1,3),(1,1,3)]),(0,[(2,1,3),(3,1,3)]),(0,[(0,2,3),(1,1,4)]),(0,[(1,2,3),(1,1,4)]),(0,[(3,1,2),(3,3,4)]),(0,[(3,1,2),(0,3,4)]),(0,[(0,2,3),(1,1,3)]),(0,[(0,2,3),(3,1,3)]),(0,[(1,1,3),(2,2,3)]),(0,[(1,1,3),(0,2,3)]),(0,[(2,2,3),(1,1,3)]),(0,[(2,2,3),(3,1,3)]),(0,[(1,1,3),(3,2,4)]),(0,[(1,2,3),(3,1,4)]),(0,[(1,1,2),(3,3,4)]),(0,[(1,1,2),(0,2,3)]),(0,[(2,1,3),(3,2,3)]),(0,[(3,1,3),(2,1,3)]),(0,[(3,1,3),(0,1,3)]),(0,[(1,2,3),(2,1,3)]),(0,[(2,1,3),(1,2,3)]),(0,[(3,2,3),(2,1,3)]),(0,[(3,1,3),(0,2,3)]),(0,[(1,1,3),(0,2,4)]),(0,[(0,2,3),(2,1,4)]),(0,[(0,1,2),(0,3,4)]),(0,[(0,1,2),(3,3,4)]),(0,[(1,2,3),(0,2,3)]),(0,[(1,2,3),(0,0,4)]),(0,[(0,1,2),(1,3,4)]),(0,[(3,0,3),(2,2,4)]),(0,[(0,1,2),(2,3,4)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[3]],[2,4,5,8,9,10,12,13,16,17,18,20,21,24,25,26],[0,1,3,6,7,11,14,15,19,22,23,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [4,16,32,0x100,0x200,0x400,0x1000,0x2000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x2000000,0x4000000]
def n29_QM : List Nat := [1,2,8,64,0x80,0x800,0x4000,0x8000,0x80000,0x400000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 340 340 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d1_0 : List (List Nat) := [[w206,w270],[w207,w269],[w208,w263]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l1_0 : LevelN true n29_T 1 n29_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n29_cfg (LevelN_nil true n29_T 0) rfl rfl (by decide +kernel)
def n29_d1 : List (List Nat) := n29_d1_0
theorem n29_l1 : LevelN true n29_T 1 n29_d1 := n29_l1_0
def n29_x1 := toC16 n29_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len1 : 3 = n29_d1.length := by decide +kernel
def n29_d2_0 : List (List Nat) := [[w210,w228,w303],[w206,w264,w298],[w206,w263,w305],[w48,w206,w269],[w206,w264,w301],[w41,w206,w269],[w206,w264,w297],[w3,w206,w269],[w111,w182,w270],[w110,w182,w269],[w112,w182,w269],[w111,w183,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_0 : LevelN true n29_T 2 n29_d2_0 :=
  levelStep_fast (nl := 3) (nx := n29_x1) (hintWords 512 7 [0x2ab55aa556a954]) n29_cfg n29_l1 n29_len1 rfl (by decide +kernel)
def n29_d2_1 : List (List Nat) := [[w156,w206,w246],[w141,w206,w247],[w56,w206,w263],[w206,w263,w306],[w42,w206,w263],[w19,w206,w263],[w114,w182,w263],[w111,w188,w263],[w159,w206,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_1 : LevelN true n29_T 2 n29_d2_1 :=
  levelStep_fast (nl := 3) (nx := n29_x1) (hintWords 512 7 [0x55aad56aa552a954,0x154]) n29_cfg n29_l1 n29_len1 rfl (by decide +kernel)
def n29_d2 : List (List Nat) := (n29_d2_0 ++ n29_d2_1)
theorem n29_l2 : LevelN true n29_T 2 n29_d2 := (LevelN_append n29_l2_0 n29_l2_1)
def n29_x2 := toC16 n29_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len2 : 21 = n29_d2.length := by decide +kernel
def n29_d3_0 : List (List Nat) := [[w86,w91,w182,w232],[w95,w141,w182,w253],[w91,w141,w182,w247],[w97,w141,w182,w303],[w216,w228,w239,w269],[w210,w228,w239,w281],[w216,w228,w263,w303],[w141,w182,w211,w288],[w182,w216,w224,w294],[w141,w184,w211,w281],[w134,w182,w239,w294],[w216,w223,w239,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 :=
  levelStep_fast (nl := 21) (nx := n29_x2) (hintWords 512 7 [0x6daa0faa84e]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3_1 : List (List Nat) := [[w135,w182,w239,w294],[w216,w222,w277,w294],[w141,w182,w211,w289],[w141,w185,w211,w281],[w82,w216,w222,w281],[w141,w182,w210,w303],[w85,w182,w216,w263],[w118,w141,w182,w243],[w36,w118,w182,w263],[w107,w182,w230,w266],[w118,w141,w182,w248],[w101,w182,w224,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_1 : LevelN true n29_T 3 n29_d3_1 :=
  levelStep_fast (nl := 21) (nx := n29_x2) (hintWords 512 7 [0x2a871]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3_2 : List (List Nat) := [[w24,w55,w118,w141],[w38,w118,w182,w266],[w23,w57,w118,w141],[w20,w52,w118,w141],[w118,w141,w183,w250],[w118,w141,w182,w251],[w6,w66,w118,w141],[w118,w141,w173,w290],[w40,w182,w230,w266],[w118,w141,w174,w289],[w16,w57,w118,w141],[w60,w141,w206,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_2 : LevelN true n29_T 3 n29_d3_2 :=
  levelStep_fast (nl := 21) (nx := n29_x2) (hintWords 256 8 [0xcb]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3_3 : List (List Nat) := [[w62,w141,w206,w239],[w141,w206,w235,w298],[w111,w182,w264,w298],[w206,w239,w263,w298],[w111,w182,w263,w305],[w86,w118,w182,w263],[w24,w141,w206,w281],[w141,w206,w232,w305],[w78,w118,w141,w182],[w113,w182,w264,w281],[w6,w206,w264,w281],[w182,w206,w239,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_3 : LevelN true n29_T 3 n29_d3_3 :=
  levelStep_fast (nl := 21) (nx := n29_x2) (hintWords 512 7 [0x5545f56ab55aab55,0x2af6a]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3_4 : List (List Nat) := [[w206,w239,w269],[w48,w111,w182,w269],[w111,w182,w264,w297],[w3,w111,w182,w269],[w118,w141,w182,w270],[w118,w141,w183,w269],[w111,w156,w182,w246],[w111,w141,w182,w247],[w48,w141,w206,w246],[w113,w157,w182,w239],[w6,w157,w206,w239],[w113,w141,w182,w253]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_4 : LevelN true n29_T 3 n29_d3_4 :=
  levelStep_fast (nl := 21) (nx := n29_x2) (hintWords 512 7 [0x56aaf5caddbeb36d,0x582bf5cadd7ebd72,0x5d6af61b0572c35c]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3_5 : List (List Nat) := [[w6,w141,w206,w253],[w156,w206,w239,w297],[w110,w157,w182,w281],[w121,w157,w182,w281],[w67,w157,w206,w281],[w10,w157,w206,w239],[w79,w118,w146,w182],[w10,w141,w206,w253],[w79,w118,w141,w179],[w85,w105,w182,w263],[w182,w206,w263,w303],[w206,w263,w303]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_5 : LevelN true n29_T 3 n29_d3_5 :=
  levelStep_fast (nl := 21) (nx := n29_x2) (hintWords 512 7 [0x592c762ab0f86961,0x2ca3d]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3_6 : List (List Nat) := [[w56,w111,w182,w263],[w19,w111,w182,w263],[w85,w131,w182,w263],[w118,w182,w197,w263],[w118,w141,w188,w263],[w115,w141,w182,w303],[w23,w141,w206,w303],[w85,w118,w154,w182],[w85,w118,w141,w172],[w111,w159,w182,w232],[w56,w141,w206,w232],[w33,w141,w206,w303]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_6 : LevelN true n29_T 3 n29_d3_6 :=
  levelStep_fast (nl := 21) (nx := n29_x2) (hintWords 512 7 [0x586cf65b3d9ac55c,0x162b0da2b968]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3_7 : List (List Nat) := [[w159,w206,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_7 : LevelN true n29_T 3 n29_d3_7 :=
  levelStep_fast (nl := 21) (nx := n29_x2) (hintWords 512 7 [0x168]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3 : List (List Nat) := (((n29_d3_0 ++ n29_d3_1) ++ (n29_d3_2 ++ n29_d3_3)) ++ ((n29_d3_4 ++ n29_d3_5) ++ (n29_d3_6 ++ n29_d3_7)))
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := (LevelN_append (LevelN_append (LevelN_append n29_l3_0 n29_l3_1) (LevelN_append n29_l3_2 n29_l3_3)) (LevelN_append (LevelN_append n29_l3_4 n29_l3_5) (LevelN_append n29_l3_6 n29_l3_7)))
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 85 = n29_d3.length := by decide +kernel
def n29_d4_0 : List (List Nat) := [[w141,w182,w203,w239,w283],[w141,w182,w203,w235,w281],[w141,w182,w203,w239,w288],[w141,w170,w182,w203,w281],[w141,w182,w203,w239,w284],[w141,w182,w203,w234,w281],[w141,w182,w203,w239,w287],[w141,w182,w199,w203,w281],[w141,w182,w203,w232,w303],[w141,w182,w200,w277,w281],[w141,w182,w200,w281,w303],[w60,w91,w141,w182,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 2 64 []) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_1 : List (List Nat) := [[w62,w91,w141,w182,w239],[w95,w141,w182,w239,w298],[w91,w141,w182,w235,w298],[w24,w91,w141,w182,w281],[w91,w141,w182,w232,w305],[w86,w91,w182,w239,w281],[w95,w141,w182,w241,w281],[w95,w141,w182,w235,w281],[w95,w141,w182,w259,w281],[w95,w123,w141,w182,w281],[w95,w141,w182,w239,w300],[w48,w96,w141,w182,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_1 : LevelN true n29_T 4 n29_d4_1 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x6aaa954]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_2 : List (List Nat) := [[w95,w141,w182,w239,w303],[w10,w96,w141,w182,w281],[w92,w141,w182,w239,w281],[w48,w91,w141,w182,w246],[w6,w91,w141,w182,w253],[w10,w91,w141,w182,w253],[w97,w141,w182,w239,w281],[w23,w91,w141,w182,w303],[w56,w91,w141,w182,w232],[w33,w91,w141,w182,w303],[w141,w182,w202,w239,w281],[w141,w182,w201,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_2 : LevelN true n29_T 4 n29_d4_2 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x55aad57abd5aab56]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_3 : List (List Nat) := [[w141,w166,w216,w280,w281],[w82,w216,w228,w239,w281],[w141,w216,w228,w239,w283],[w141,w216,w228,w235,w281],[w156,w216,w228,w239,w281],[w141,w216,w228,w239,w288],[w141,w170,w216,w228,w281],[w141,w182,w216,w239,w285],[w141,w216,w219,w280,w281],[w141,w216,w228,w239,w285],[w141,w216,w228,w233,w281],[w141,w216,w228,w239,w286]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_3 : LevelN true n29_T 4 n29_d4_3 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0xdc604f15eb44a4b,0x682fd68b45a35]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_4 : List (List Nat) := [[w141,w216,w221,w228,w281],[w216,w228,w239,w263,w281],[w141,w216,w228,w232,w303],[w141,w216,w229,w239,w281],[w141,w216,w220,w239,w281],[w70,w141,w216,w239,w288],[w70,w141,w170,w216,w281],[w70,w141,w216,w239,w296],[w69,w70,w141,w216,w281],[w70,w141,w216,w232,w303],[w72,w141,w216,w239,w281],[w136,w182,w239,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_4 : LevelN true n29_T 4 n29_d4_4 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x755aad564b037,0xbc5d]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_5 : List (List Nat) := [[w75,w182,w211,w266,w281],[w82,w182,w216,w266,w281],[w141,w182,w211,w277,w281],[w144,w182,w216,w239,w294],[w141,w182,w216,w241,w294],[w141,w182,w216,w235,w294],[w141,w182,w216,w253,w294],[w141,w170,w182,w216,w294],[w48,w141,w182,w211,w281],[w141,w182,w216,w239,w289],[w141,w182,w211,w281,w303],[w10,w141,w182,w211,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_5 : LevelN true n29_T 4 n29_d4_5 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x6c0d02f330a4c65b,0x15d1a56c6f5c]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_6 : List (List Nat) := [[w141,w182,w216,w232,w304],[w85,w182,w216,w239,w294],[w141,w184,w216,w266,w281],[w141,w168,w216,w239,w294],[w146,w182,w216,w239,w294],[w141,w184,w216,w239,w294],[w141,w168,w216,w266,w281],[w141,w182,w215,w239,w281],[w141,w185,w216,w239,w281],[w182,w216,w222,w239,w294],[w141,w166,w216,w277,w294],[w141,w182,w216,w239,w295]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_6 : LevelN true n29_T 4 n29_d4_6 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x580db5fae9b2bc3e,0xb4976110d84d86d]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_7 : List (List Nat) := [[w141,w182,w216,w239,w250],[w141,w182,w216,w239,w297],[w141,w175,w182,w216,w281],[w141,w173,w216,w280,w281],[w141,w182,w211,w280,w281],[w141,w182,w216,w240,w294],[w141,w182,w216,w237,w294],[w141,w182,w216,w254,w294],[w141,w169,w182,w216,w294],[w52,w141,w182,w211,w281],[w73,w182,w211,w266,w281],[w141,w182,w211,w281,w304]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_7 : LevelN true n29_T 4 n29_d4_7 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x1a05e66258dc684e,0xb65bb10deb9b7]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_8 : List (List Nat) := [[w11,w141,w182,w211,w281],[w141,w182,w216,w236,w304],[w141,w182,w215,w239,w294],[w141,w183,w216,w239,w294],[w141,w174,w216,w266,w281],[w141,w182,w212,w266,w281],[w141,w185,w216,w266,w281],[w141,w167,w216,w239,w294],[w136,w141,w182,w239,w298],[w136,w141,w182,w239,w303],[w75,w141,w182,w216,w283],[w75,w141,w182,w216,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_8 : LevelN true n29_T 4 n29_d4_8 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x1b0c66d361e07d63,0x1b6bf63]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_9 : List (List Nat) := [[w75,w141,w191,w216,w281],[w75,w141,w168,w216,w281],[w136,w141,w182,w196,w239],[w75,w141,w182,w216,w293],[w75,w89,w141,w182,w216],[w136,w141,w182,w239,w258],[w75,w141,w216,w231,w281],[w68,w75,w141,w216,w281],[w75,w141,w176,w216,w298],[w77,w141,w182,w216,w281],[w90,w141,w182,w216,w281],[w141,w216,w222,w277,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_9 : LevelN true n29_T 4 n29_d4_9 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x1c6c364]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_10 : List (List Nat) := [[w82,w141,w166,w216,w281],[w60,w141,w216,w239,w298],[w141,w166,w216,w281,w305],[w12,w141,w166,w216,w281],[w49,w141,w216,w239,w281],[w62,w141,w182,w216,w239],[w24,w141,w182,w216,w281],[w141,w182,w216,w232,w305],[w48,w141,w216,w241,w281],[w76,w141,w182,w216,w281],[w141,w182,w216,w239,w269],[w6,w29,w48,w141,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_10 : LevelN true n29_T 4 n29_d4_10 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x22d12894421d0f64,0x2210e4eac2210e89,0x8b]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_11 : List (List Nat) := [[w6,w141,w191,w216,w239],[w10,w141,w182,w216,w253],[w79,w141,w182,w216,w281],[w141,w182,w216,w224,w281],[w141,w182,w210,w239,w281],[w141,w182,w216,w263,w303],[w85,w141,w182,w216,w232],[w56,w141,w182,w216,w232],[w33,w141,w182,w216,w303],[w134,w141,w182,w239,w281],[w135,w141,w182,w239,w281],[w71,w141,w216,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_11 : LevelN true n29_T 4 n29_d4_11 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x56acb59ae0dd1691,0x22d168bb3596cc3e,0xb0002bdb3]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_12 : List (List Nat) := [[w141,w216,w223,w239,w281],[w102,w141,w182,w239,w285],[w102,w141,w182,w233,w281],[w102,w141,w182,w239,w286],[w102,w141,w182,w221,w281],[w61,w118,w141,w182,w239],[w118,w182,w228,w239,w269],[w9,w118,w141,w182,w253],[w39,w118,w141,w182,w239],[w28,w118,w141,w182,w281],[w34,w118,w141,w182,w242],[w9,w118,w141,w182,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_12 : LevelN true n29_T 4 n29_d4_12 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x59ece9f27560db5f]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_13 : List (List Nat) := [[w118,w182,w228,w263,w303],[w27,w118,w141,w182,w303],[w36,w118,w141,w182,w232],[w122,w141,w182,w239,w296],[w69,w122,w141,w182,w281],[w17,w118,w141,w182,w281],[w118,w141,w158,w182,w232],[w75,w182,w205,w266,w281],[w141,w173,w205,w239,w281],[w52,w141,w205,w239,w281],[w107,w141,w182,w266,w288],[w107,w141,w182,w190,w266]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_13 : LevelN true n29_T 4 n29_d4_13 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x5a2cf67b425c7d5a,0x2d28b]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_14 : List (List Nat) := [[w107,w141,w182,w239,w289],[w107,w141,w182,w186,w239],[w75,w118,w182,w266,w289],[w75,w118,w182,w186,w266],[w118,w182,w193,w239,w294],[w118,w141,w166,w182,w289],[w64,w118,w141,w182,w239],[w82,w129,w182,w266,w281],[w12,w118,w141,w173,w281],[w93,w144,w182,w239,w294],[w118,w144,w182,w267,w294],[w74,w118,w144,w182,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_14 : LevelN true n29_T 4 n29_d4_14 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 128 9 [0x66]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_15 : List (List Nat) := [[w52,w118,w141,w182,w246],[w6,w118,w141,w182,w254],[w25,w118,w141,w182,w281],[w118,w141,w182,w249,w253],[w118,w182,w224,w294],[w10,w118,w141,w173,w298],[w118,w141,w173,w184,w281],[w40,w141,w182,w239,w289],[w40,w141,w182,w186,w239],[w52,w118,w141,w232,w298],[w6,w29,w52,w118,w141],[w63,w118,w141,w182,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_15 : LevelN true n29_T 4 n29_d4_15 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0xded6371bd72d56a,0x383c11a32c69be]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_16 : List (List Nat) := [[w52,w118,w141,w168,w281],[w118,w182,w222,w294,w303],[w85,w118,w166,w182,w294],[w62,w118,w141,w182,w266],[w24,w118,w141,w182,w294],[w118,w141,w182,w250,w303],[w10,w118,w141,w182,w250],[w6,w85,w118,w182,w266],[w6,w118,w153,w182,w266],[w23,w118,w141,w182,w304],[w57,w118,w141,w182,w232],[w85,w131,w182,w239,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_16 : LevelN true n29_T 4 n29_d4_16 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x5bad56cb6f0b8497,0x2dd6a]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_17 : List (List Nat) := [[w118,w182,w223,w239,w294],[w94,w146,w182,w239,w294],[w141,w173,w205,w266,w281],[w52,w141,w205,w266,w281],[w107,w141,w182,w266,w289],[w107,w141,w182,w186,w266],[w141,w182,w204,w239,w294],[w107,w182,w225,w266,w281],[w108,w141,w182,w266,w281],[w107,w141,w182,w262,w281],[w107,w141,w175,w182,w281],[w100,w182,w222,w239,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_17 : LevelN true n29_T 4 n29_d4_17 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x2d35f]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_18 : List (List Nat) := [[w118,w182,w222,w277,w294],[w118,w182,w222,w294,w304],[w60,w118,w141,w182,w266],[w64,w118,w141,w182,w266],[w118,w141,w182,w250,w277],[w11,w118,w141,w173,w298],[w52,w118,w141,w261,w298],[w20,w118,w141,w182,w266],[w119,w141,w182,w267,w281],[w119,w141,w182,w262,w281],[w118,w141,w182,w250,w304],[w3,w118,w141,w182,w250]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_18 : LevelN true n29_T 4 n29_d4_18 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x19adf6fb6f097361,0x2e02f]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_19 : List (List Nat) := [[w103,w141,w182,w239,w250],[w48,w118,w141,w182,w250],[w118,w141,w182,w250,w254],[w6,w118,w141,w173,w304],[w3,w22,w55,w118,w141],[w6,w118,w141,w182,w271],[w6,w118,w141,w187,w266],[w141,w173,w213,w280,w281],[w118,w141,w173,w182,w289],[w58,w118,w141,w182,w239],[w58,w118,w141,w178,w239],[w13,w118,w141,w173,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_19 : LevelN true n29_T 4 n29_d4_19 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x7178dc7e25cae24e,0x3904b]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_20 : List (List Nat) := [[w59,w118,w141,w182,w239],[w118,w141,w173,w185,w281],[w18,w118,w141,w182,w281],[w52,w118,w141,w182,w268],[w2,w118,w141,w182,w254],[w40,w141,w182,w266,w289],[w40,w141,w182,w186,w266],[w118,w141,w182,w236,w254],[w3,w118,w141,w182,w254],[w104,w141,w182,w254,w294],[w52,w118,w182,w230,w266],[w52,w118,w141,w174,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_20 : LevelN true n29_T 4 n29_d4_20 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x32d97621a5c78dc7,0x5d6e8cb3472ae834]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_21 : List (List Nat) := [[w16,w118,w141,w182,w304],[w57,w118,w141,w182,w236],[w141,w183,w217,w239,w294],[w141,w174,w214,w266,w281],[w118,w141,w182,w195,w246],[w118,w141,w168,w195,w281],[w87,w118,w141,w182,w235],[w75,w120,w141,w182,w283],[w75,w120,w141,w182,w246],[w46,w75,w141,w182,w281],[w77,w125,w141,w182,w281],[w75,w124,w141,w182,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_21 : LevelN true n29_T 4 n29_d4_21 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0xda6ce5dc6edc6]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_22 : List (List Nat) := [[w90,w125,w141,w182,w281],[w88,w118,w141,w182,w196],[w68,w118,w141,w195,w281],[w118,w132,w141,w166,w258],[w75,w141,w163,w182,w293],[w75,w89,w141,w163,w182],[w48,w83,w118,w141,w260],[w60,w75,w118,w141,w182],[w77,w119,w141,w182,w281],[w77,w127,w141,w182,w281],[w74,w119,w141,w182,w281],[w6,w90,w118,w141,w182]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_22 : LevelN true n29_T 4 n29_d4_22 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 256 8 [0x9f9c]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_23 : List (List Nat) := [[w82,w118,w182,w222,w281],[w37,w118,w141,w182,w239],[w85,w118,w182,w222,w281],[w38,w118,w141,w182,w239],[w118,w141,w160,w182,w239],[w60,w118,w141,w182,w255],[w60,w118,w141,w165,w182],[w60,w111,w141,w182,w239],[w65,w118,w141,w182,w239],[w118,w141,w166,w197,w281],[w118,w141,w161,w182,w239],[w62,w111,w141,w182,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_23 : LevelN true n29_T 4 n29_d4_23 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x178805dedb64]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_24 : List (List Nat) := [[w43,w62,w141,w182,w239],[w82,w118,w148,w182,w281],[w82,w118,w141,w182,w246],[w82,w118,w141,w182,w268],[w15,w118,w141,w182,w281],[w82,w118,w182,w263,w281],[w111,w141,w182,w235,w298],[w118,w141,w182,w264,w298],[w24,w118,w141,w182,w298],[w111,w182,w239,w263,w298],[w118,w141,w182,w263,w305],[w118,w141,w150,w182,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_24 : LevelN true n29_T 4 n29_d4_24 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x5f6f97cbddeaf579,0x8b]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_25 : List (List Nat) := [[w24,w111,w141,w182,w281],[w24,w43,w141,w182,w281],[w111,w141,w182,w232,w305],[w43,w141,w182,w232,w305],[w86,w118,w141,w182,w232],[w76,w119,w141,w182,w281],[w10,w120,w141,w182,w246],[w119,w141,w182,w264,w281],[w24,w120,w141,w182,w281],[w76,w118,w144,w182,w281],[w118,w144,w182,w264,w281],[w93,w141,w182,w267,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_25 : LevelN true n29_T 4 n29_d4_25 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0xbc5f7daa5f2ff7e,47]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_26 : List (List Nat) := [[w74,w93,w141,w182,w281],[w74,w118,w141,w182,w302],[w118,w144,w157,w182,w239],[w118,w141,w144,w182,w253],[w118,w144,w153,w182,w239],[w24,w118,w141,w182,w283],[w76,w126,w141,w182,w281],[w10,w117,w141,w182,w246],[w6,w111,w182,w264,w281],[w111,w182,w239,w269],[w106,w141,w182,w264,w281],[w48,w118,w141,w182,w269]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_26 : LevelN true n29_T 4 n29_d4_26 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x13b057a17e070066,0x1389c4e2713b0983,0x6205f87ede179e22,0x185]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_27 : List (List Nat) := [[w118,w141,w182,w264,w297],[w3,w118,w141,w182,w269],[w118,w141,w156,w182,w246],[w118,w141,w182,w247],[w48,w111,w141,w182,w246],[w6,w111,w157,w182,w239],[w118,w141,w182,w247,w253],[w6,w111,w141,w182,w253],[w6,w79,w118,w141,w182],[w24,w117,w141,w182,w281],[w98,w141,w182,w239,w297],[w67,w99,w141,w182,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_27 : LevelN true n29_T 4 n29_d4_27 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x6231587c4ae20b86,0x62b018845a2ead8b,0x63f1ddfc6e17198b,0x6865e03218b]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_28 : List (List Nat) := [[w111,w156,w182,w239,w297],[w67,w111,w157,w182,w281],[w118,w146,w157,w182,w239],[w10,w111,w157,w182,w239],[w10,w79,w118,w141,w182],[w118,w141,w182,w253,w288],[w118,w141,w146,w182,w253],[w10,w111,w141,w182,w253],[w10,w43,w141,w182,w253],[w79,w128,w141,w182,w281],[w3,w79,w118,w141,w182],[w101,w141,w182,w224,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_28 : LevelN true n29_T 4 n29_d4_28 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x65b2b94c98d3cf91,0x2d798cb65f2c9f]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_29 : List (List Nat) := [[w105,w141,w182,w263,w303],[w111,w182,w263,w303],[w85,w118,w182,w263,w303],[w85,w118,w182,w263],[w56,w118,w141,w182,w263],[w19,w118,w141,w182,w263],[w19,w118,w141,w182,w303],[w118,w141,w149,w182,w303],[w118,w141,w182,w247,w303],[w23,w111,w141,w182,w303],[w23,w85,w118,w141,w182],[w23,w56,w118,w141,w303]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_29 : LevelN true n29_T 4 n29_d4_29 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0xf87d9bcd0fb323e,0xf7397c1f0f8403d,0x59ad19f1f6787d9d,0x2e73988b46647a3d,0x68b17a1c022f3ba0,0x180]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4_30 : List (List Nat) := [[w33,w85,w118,w141,w182],[w85,w131,w141,w182,w232],[w118,w141,w182,w197,w232],[w19,w85,w118,w141,w182],[w118,w141,w159,w182,w232],[w56,w118,w141,w182,w247],[w56,w111,w141,w182,w232],[w43,w56,w141,w182,w232],[w118,w141,w154,w182,w303],[w33,w111,w141,w182,w303],[w33,w43,w141,w182,w303],[w111,w159,w182,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_30 : LevelN true n29_T 4 n29_d4_30 :=
  levelStep_fast (nl := 85) (nx := n29_x3) (hintWords 512 7 [0x69749a38067f3da3,0x68d179cd362f4b88,0x69751a7]) n29_cfg n29_l3 n29_len3 rfl (by decide +kernel)
def n29_d4 : List (List Nat) := ((((n29_d4_0 ++ (n29_d4_1 ++ n29_d4_2)) ++ ((n29_d4_3 ++ n29_d4_4) ++ (n29_d4_5 ++ n29_d4_6))) ++ (((n29_d4_7 ++ n29_d4_8) ++ (n29_d4_9 ++ n29_d4_10)) ++ ((n29_d4_11 ++ n29_d4_12) ++ (n29_d4_13 ++ n29_d4_14)))) ++ ((((n29_d4_15 ++ n29_d4_16) ++ (n29_d4_17 ++ n29_d4_18)) ++ ((n29_d4_19 ++ n29_d4_20) ++ (n29_d4_21 ++ n29_d4_22))) ++ (((n29_d4_23 ++ n29_d4_24) ++ (n29_d4_25 ++ n29_d4_26)) ++ ((n29_d4_27 ++ n29_d4_28) ++ (n29_d4_29 ++ n29_d4_30)))))
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n29_l4_0 (LevelN_append n29_l4_1 n29_l4_2)) (LevelN_append (LevelN_append n29_l4_3 n29_l4_4) (LevelN_append n29_l4_5 n29_l4_6))) (LevelN_append (LevelN_append (LevelN_append n29_l4_7 n29_l4_8) (LevelN_append n29_l4_9 n29_l4_10)) (LevelN_append (LevelN_append n29_l4_11 n29_l4_12) (LevelN_append n29_l4_13 n29_l4_14)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n29_l4_15 n29_l4_16) (LevelN_append n29_l4_17 n29_l4_18)) (LevelN_append (LevelN_append n29_l4_19 n29_l4_20) (LevelN_append n29_l4_21 n29_l4_22))) (LevelN_append (LevelN_append (LevelN_append n29_l4_23 n29_l4_24) (LevelN_append n29_l4_25 n29_l4_26)) (LevelN_append (LevelN_append n29_l4_27 n29_l4_28) (LevelN_append n29_l4_29 n29_l4_30)))))
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 372 = n29_d4.length := by decide +kernel
def n29_d5_0 : List (List Nat) := [[w141,w166,w182,w203,w239,w281],[w141,w182,w203,w239,w277,w281],[w6,w141,w182,w203,w239,w281],[w48,w141,w182,w203,w239,w281],[w141,w182,w198,w203,w239,w281],[w141,w182,w203,w239,w278,w281],[w8,w141,w182,w203,w239,w281],[w44,w141,w182,w203,w239,w281],[w141,w182,w203,w232,w239,w281],[w141,w182,w203,w239,w281,w303],[w10,w141,w182,w203,w239,w281],[w141,w182,w200,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0xb2d56556c80701b,0xb3d5a07959b301d,0x8421000005715c,0x815d01c0608421,0x815e0801f]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_1 : List (List Nat) := [[w91,w141,w182,w239,w275,w281],[w91,w141,w166,w182,w277,w281],[w91,w141,w166,w182,w281,w303],[w6,w91,w141,w182,w239,w298],[w91,w141,w182,w232,w239,w298],[w10,w91,w141,w182,w239,w298],[w91,w141,w182,w239,w281,w305],[w12,w91,w141,w182,w239,w281],[w6,w95,w141,w182,w239,w281],[w95,w141,w182,w239,w281],[w6,w91,w141,w182,w241,w281],[w91,w141,w182,w239,w241,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_1 : LevelN true n29_T 5 n29_d5_1 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0xb502057ad308d5d,0x9564b5c0058961,0x59827099645941a,0x1c060000058567,0xa4290a16a5a568,0xb856cb7d610a429,0x2b0a966]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_2 : List (List Nat) := [[w91,w141,w182,w239,w283],[w0,w91,w141,w182,w239,w281],[w6,w91,w141,w182,w235,w281],[w91,w141,w182,w235,w281],[w6,w54,w91,w141,w182,w239],[w6,w91,w141,w182,w239,w303],[w6,w29,w91,w141,w182,w239],[w91,w141,w182,w239,w253,w281],[w91,w141,w182,w239,w288],[w91,w141,w170,w182,w281],[w10,w54,w91,w141,w182,w239],[w91,w141,w182,w239,w273,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_2 : LevelN true n29_T 5 n29_d5_2 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0xb02c0b15409425,0xb42d0b42d0b02c,0xb967094260656e,0xb9550ac2b58826,0xbc2f0b82e0b82e,0x8020b8d620bc2f,0x816c5c2e3b7d5f,0x5c422082e1b5c30,0xcc33558300c032,0xd0340d0330cc33,0xd6e5082e408034,0xd83655c360d835,0x580370dc370dc36,0x171]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_3 : List (List Nat) := [[w23,w91,w141,w182,w239,w281],[w91,w141,w182,w232,w303],[w91,w141,w180,w182,w239,w281],[w56,w91,w141,w182,w239,w281],[w91,w141,w182,w184,w239,w281],[w91,w141,w168,w182,w239,w281],[w70,w216,w228,w239,w281],[w141,w166,w216,w228,w239,w281],[w141,w216,w228,w239,w277,w281],[w6,w141,w216,w228,w239,w281],[w48,w141,w216,w228,w239,w281],[w141,w182,w216,w239,w280,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_3 : LevelN true n29_T 5 n29_d5_3 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0xe9730c82b06572,0xec3c0f03b5703a,0x803e0f83d0f43b,0x5d9750817459173,0xd4445d03010419,0x11c1a0984506577,0x34211244801808,0xbb84d1300e5e578,0xbc97d1417c04d7b,0x144005e02404031]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_4 : List (List Nat) := [[w9,w141,w182,w216,w239,w281],[w141,w216,w219,w228,w239,w281],[w141,w216,w228,w239,w280,w281],[w9,w141,w216,w228,w239,w281],[w34,w141,w216,w228,w239,w281],[w141,w216,w228,w232,w239,w281],[w141,w216,w228,w239,w281,w303],[w10,w141,w216,w228,w239,w281],[w141,w182,w216,w239,w257,w281],[w70,w141,w216,w239,w277,w281],[w48,w70,w141,w216,w239,w281],[w70,w141,w216,w239,w257,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_4 : LevelN true n29_T 5 n29_d5_4 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x600540a44cbcc52,0xbd5801280615579,0x60c061297c15982,0x618150698515ef8,0x11817bf18761816,0x46bf98913059]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_5 : List (List Nat) := [[w70,w141,w155,w216,w239,w281],[w70,w141,w216,w232,w239,w281],[w70,w141,w216,w239,w281,w303],[w10,w70,w141,w216,w239,w281],[w75,w182,w216,w266,w281],[w141,w166,w182,w216,w266,w281],[w141,w182,w216,w239,w294,w298],[w6,w141,w182,w216,w239,w294],[w48,w141,w182,w216,w266,w281],[w52,w141,w182,w216,w239,w281],[w141,w182,w211,w239,w266,w281],[w141,w182,w211,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_5 : LevelN true n29_T 5 n29_d5_5 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x1198e6358dc018b,0xb031704c1705c,0x84606405f17c01,0xc1846c14625e061,0x19d956506564c64,0x1980c70bc2829,0x18c3114d991a451,0x1c050842114590,0x84210846a,0x66d9a16c5b66192]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_6 : List (List Nat) := [[w141,w182,w216,w232,w239,w294],[w141,w182,w216,w239,w294,w303],[w10,w141,w182,w216,w266,w281],[w10,w141,w182,w216,w239,w294],[w141,w182,w216,w239,w281,w304],[w11,w141,w182,w216,w239,w281],[w141,w166,w182,w216,w239,w294],[w141,w182,w216,w239,w277,w294],[w6,w141,w182,w216,w266,w281],[w48,w141,w182,w216,w239,w294],[w141,w173,w182,w216,w266,w281],[w141,w182,w216,w239,w294,w302]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_6 : LevelN true n29_T 5 n29_d5_6 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x1330e6744067039,0x6819b10f136786b,0x68c4010c6ec59a1,0x10c6f119a467019,0x91a61c821069a5,0x6a429c731b1cda6,0x189ab1d0210c71e,0x7500f20c7f05]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_7 : List (List Nat) := [[w2,w141,w182,w216,w239,w294],[w52,w141,w182,w216,w266,w281],[w141,w182,w211,w266,w281],[w141,w182,w216,w236,w239,w294],[w141,w182,w216,w239,w294,w304],[w3,w141,w182,w216,w239,w294],[w11,w141,w182,w216,w266,w281],[w141,w182,w195,w216,w239,w281],[w136,w141,w182,w239,w281],[w141,w182,w216,w239,w258,w281],[w75,w141,w182,w216,w277,w281],[w6,w83,w141,w182,w216,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_7 : LevelN true n29_T 5 n29_d5_7 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x4296b9ad1d993,0x85b10c724c8c51,0x6c87718c5b18c21,0x4010842164021,0x6d1b31445b6c5ac,0x6db27674406d439,0x1c32c6dda06d470,0x6d043cbdba10f2d,0x1c051e8001e44c,0xa4291f07c00000,0xa58f14c290a429,0x14c536f4536f07d,0xccf321ff301307e]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_8 : List (List Nat) := [[w75,w141,w182,w216,w281,w303],[w10,w83,w141,w182,w216,w239],[w75,w141,w182,w195,w216,w281],[w75,w133,w141,w182,w216,w281],[w75,w137,w141,w182,w281],[w75,w141,w182,w216,w281,w292],[w75,w141,w151,w182,w216,w281],[w75,w141,w176,w182,w216,w281],[w75,w141,w182,w216,w281,w298],[w6,w75,w141,w182,w216,w281],[w48,w83,w141,w182,w216,w239],[w141,w182,w216,w222,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_8 : LevelN true n29_T 5 n29_d5_8 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0xcd84ccd73413331,0x1e5c470c8000879,0x13336c0c811307b,0x80220c8213339,0x133392048120481,0x725c87208471dc6,0x844614f3e2144c,0x1c6a72c066944c,1]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_9 : List (List Nat) := [[w141,w182,w216,w239,w275,w281],[w141,w166,w216,w277,w281],[w141,w166,w216,w239,w281,w298],[w141,w166,w182,w216,w281,w303],[w82,w141,w182,w216,w239,w281],[w48,w141,w216,w239,w281,w298],[w141,w182,w216,w232,w239,w298],[w10,w141,w182,w216,w239,w298],[w141,w182,w216,w239,w281,w305],[w12,w141,w182,w216,w239,w281],[w141,w144,w182,w216,w239,w281],[w141,w182,w216,w239,w241,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_9 : LevelN true n29_T 5 n29_d5_9 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x7317808c4b131cb,0xd044c2184ccf1a6,0xd108773dce2204c,0x22f451308a73887,0x5e40201479021ce,0x21c872305373191,0x21c25119d3d1887,0x73c26235d3d09ce,0x1c7d019930a446,0x239d4118041331b]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_10 : List (List Nat) := [[w141,w182,w216,w239,w283],[w141,w182,w216,w235,w281],[w6,w48,w141,w216,w239,w281],[w6,w141,w182,w216,w239,w303],[w6,w29,w141,w182,w216,w239],[w141,w156,w182,w216,w239,w281],[w141,w182,w216,w239,w253,w281],[w141,w182,w216,w239,w288],[w141,w170,w182,w216,w281],[w10,w54,w141,w182,w216,w239],[w141,w182,w216,w239,w263,w281],[w141,w182,w216,w239,w273,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_10 : LevelN true n29_T 5 n29_d5_10 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x6fb080b02d1197a,0x21c8709425d25a7,0xb82f1197bd2046,0xac2bccd951334a,0x751d01304c11846,0x22c301308f75c53,0x5f1d77604c24346,0x4510140813031,0x5f4327645314da9,0x6a44cc28330d189,0xcc8b130300c34e,0x5f84c76f4d13033,0x1305365c360dd8a,0x7445314c350d44c,0x130396174b76446,0xddd0041977053]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_11 : List (List Nat) := [[w141,w182,w216,w232,w303],[w85,w141,w182,w216,w239,w281],[w56,w141,w182,w216,w239,w281],[w141,w146,w182,w216,w239,w281],[w141,w182,w184,w216,w239,w281],[w141,w184,w216,w239,w281],[w141,w168,w216,w239,w281],[w70,w102,w182,w228,w239,w281],[w102,w141,w182,w219,w239,w281],[w102,w141,w182,w239,w280,w281],[w9,w102,w141,w182,w239,w281],[w34,w102,w141,w182,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_11 : LevelN true n29_T 5 n29_d5_11 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x131dd0ec3e63586,0x22c4c0e83a7799c,0x7804c0f03c77dd3,0x677110100278419,0x1304377c30105de,0x4197884661da0,0x78d870d74c13004,0xcd1a11319e1106c,0x11044d304c00000,0x1146d119e42244c,0x24c9214d9f705a2,0x1240614c5311846,0xd71e7155e6d6457]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_12 : List (List Nat) := [[w118,w141,w166,w182,w280,w281],[w82,w118,w182,w228,w239,w281],[w118,w141,w182,w228,w239,w283],[w118,w141,w182,w228,w235,w281],[w118,w156,w182,w228,w239,w281],[w118,w141,w182,w228,w239,w288],[w118,w141,w170,w182,w228,w281],[w9,w54,w118,w141,w182,w239],[w118,w141,w182,w219,w280,w281],[w118,w141,w182,w232,w239,w302],[w118,w141,w182,w228,w239,w285],[w118,w141,w182,w228,w233,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_12 : LevelN true n29_T 5 n29_d5_12 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x957a5e400d7578,0x26f5e0b82b5ec2c,0xc17d0004f5f09c,0xd8355fb5f25c33,0xd8760601eb27de9,0xbd827942d60498,0xd889bd79e6]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_13 : List (List Nat) := [[w9,w35,w118,w141,w182,w239],[w118,w141,w182,w239,w285],[w9,w29,w118,w141,w182,w239],[w118,w141,w182,w228,w239,w286],[w118,w141,w182,w221,w228,w281],[w118,w182,w228,w239,w263,w281],[w118,w141,w182,w239,w279,w281],[w27,w118,w141,w182,w239,w281],[w118,w141,w182,w228,w232,w303],[w118,w141,w182,w226,w239,w281],[w36,w118,w141,w182,w239,w281],[w118,w141,w182,w229,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_13 : LevelN true n29_T 5 n29_d5_13 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x5fc2d0b5efd89ec,0xd842d0b42d0b42d,0xd8c9779c3460c97,0x25c58615e80dd84,0xbc19001f027497,0x7c03b0e9867c44e,0x197c8987c497,0x640061df20d068,55]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_14 : List (List Nat) := [[w118,w141,w182,w220,w239,w281],[w122,w141,w182,w239,w257,w281],[w122,w141,w155,w182,w239,w281],[w118,w141,w182,w232,w239,w291],[w118,w141,w182,w239,w282],[w2,w29,w118,w141,w182,w239],[w70,w118,w141,w182,w239,w296],[w69,w70,w118,w141,w182,w281],[w70,w118,w141,w182,w239,w288],[w70,w118,w141,w170,w182,w281],[w118,w141,w182,w239,w256,w281],[w70,w118,w141,w182,w232,w303]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_14 : LevelN true n29_T 5 n29_d5_14 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x26369da1f319988,0xb42d0b4460b42d,0xd1f325f690b42d,0x630377d18b22c97,0xd98922c970c033,0x22c970e83b62835,0x18d7d898]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_15 : List (List Nat) := [[w118,w141,w158,w182,w239,w281],[w72,w118,w141,w182,w239,w281],[w141,w182,w205,w239,w266,w281],[w75,w107,w182,w266,w281],[w107,w141,w166,w182,w266,w281],[w48,w107,w141,w182,w266,w281],[w107,w141,w173,w182,w239,w281],[w52,w107,w141,w182,w239,w281],[w107,w141,w182,w232,w266,w281],[w10,w107,w141,w182,w266,w281],[w107,w141,w182,w239,w261,w281],[w11,w107,w141,w182,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_15 : LevelN true n29_T 5 n29_d5_15 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 512 7 [0x7e3ef8e1bfd86868,0x55eaf5780003f9,0x7e8b6012f97cc1f7,0x14530b0fc14403fb,0x2cd31f9feff16200,0x16898]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_16 : List (List Nat) := [[w75,w118,w173,w182,w266,w281],[w52,w75,w118,w182,w266,w281],[w75,w118,w176,w182,w266,w281],[w75,w118,w182,w266,w281,w298],[w6,w75,w118,w182,w266,w281],[w48,w83,w118,w182,w239,w294],[w75,w118,w182,w261,w266,w281],[w11,w75,w118,w182,w266,w281],[w118,w141,w182,w239,w275,w294],[w52,w118,w141,w166,w182,w281],[w118,w141,w166,w182,w281,w304],[w11,w118,w141,w166,w182,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_16 : LevelN true n29_T 5 n29_d5_16 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x7fdfe1805f17c60,0x17c6017c6025f74,0x37dd8b980469]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_17 : List (List Nat) := [[w82,w118,w182,w266,w281],[w118,w141,w173,w277,w281],[w12,w118,w141,w182,w266,w281],[w118,w144,w182,w239,w294],[w118,w141,w182,w239,w241,w294],[w118,w141,w182,w241,w294],[w118,w141,w182,w235,w294],[w6,w55,w118,w141,w182,w239],[w6,w30,w118,w141,w182,w239],[w118,w141,w182,w239,w253,w294],[w118,w141,w182,w253,w294],[w118,w141,w170,w182,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_17 : LevelN true n29_T 5 n29_d5_17 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x91910045f09203,0x12c4b2609826024,0x12c4b12c4b1c446,0x810668109826046,0x26c290a59381429,0x26c9b3040381e06,0x26c661999419866,0x26c9b3086619866,0x26c2f0bd950bc2f,0xdf09b2702f0bc2f,0xdfa09df1e92e4b9,0x1a0681389f27cb9,0x1a068db8681a196,0x27e0b22c8b27468,0xdbc370dd970dc37,0xdc370de0c2e437,0x9d]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_18 : List (List Nat) := [[w118,w141,w173,w239,w281,w298],[w118,w141,w173,w182,w281,w303],[w10,w118,w141,w173,w182,w281],[w118,w141,w182,w239,w266,w289],[w118,w141,w169,w182,w281,w294],[w40,w52,w141,w182,w239,w281],[w52,w118,w141,w182,w239,w289],[w118,w141,w182,w239,w289],[w52,w118,w141,w182,w186,w239],[w52,w118,w141,w239,w281,w298],[w6,w52,w118,w141,w239,w281],[w52,w118,w141,w182,w232,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_18 : LevelN true n29_T 5 n29_d5_18 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x2608b2709d2620d,0x7f9fc0d20d83837,0xc400dccb8dc437,0x83c348420f2c5f9,0x664340d0cb80434,0xd0340d09b0d034,0x32c9b26f7d80434,0x26211330cb0d210,0x21126c2f8489d]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_19 : List (List Nat) := [[w10,w55,w118,w141,w182,w239],[w118,w182,w222,w239,w281,w294],[w53,w118,w141,w182,w239,w281],[w118,w141,w166,w182,w294,w303],[w118,w141,w182,w232,w266,w298],[w10,w118,w141,w182,w266,w298],[w118,w141,w182,w239,w265,w281],[w118,w141,w182,w239,w250,w281],[w6,w118,w141,w182,w266,w303],[w6,w29,w118,w141,w182,w266],[w118,w141,w175,w182,w239,w281],[w10,w54,w118,w141,w182,w266]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_19 : LevelN true n29_T 5 n29_d5_19 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x25c9de1898e2213,0x6819000972e615,0x8478b25e16854cb,0x1a8342d2638c,0x683286a191a019,0xe3b8c22e1b0d38d,0x262170683584a1c]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_20 : List (List Nat) := [[w11,w54,w118,w141,w182,w239],[w118,w141,w182,w239,w273,w294],[w23,w118,w141,w182,w239,w294],[w118,w141,w182,w232,w304],[w85,w118,w182,w239,w294],[w118,w141,w180,w182,w239,w294],[w56,w118,w141,w182,w239,w294],[w118,w141,w182,w184,w266,w281],[w118,w141,w168,w182,w239,w294],[w118,w146,w182,w239,w294],[w118,w141,w182,w184,w239,w294],[w118,w141,w168,w182,w266,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_20 : LevelN true n29_T 5 n29_d5_20 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x1382f00c7026202,0xf83e6703e0fa1d,0x2e4980f83d0f498,0x87c982e61e2621d,0x67403304d710040,0x26f8f8589b10040,0x27c341a0031c09b,0x67c031c0378399e,0x10da08844319a20,0x304032e44326c43,0xdda126cb9e40b9,0x214199a20045b]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_21 : List (List Nat) := [[w57,w118,w141,w182,w239,w281],[w118,w141,w182,w185,w239,w281],[w141,w182,w205,w266,w281],[w107,w141,w173,w182,w266,w281],[w52,w107,w141,w182,w266,w281],[w107,w141,w176,w182,w266,w281],[w107,w141,w182,w266,w281,w298],[w6,w107,w141,w182,w266,w281],[w48,w109,w141,w182,w239,w294],[w107,w141,w182,w261,w266,w281],[w11,w107,w141,w182,w266,w281],[w118,w182,w222,w239,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_21 : LevelN true n29_T 5 n29_d5_21 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x6921e0d06806400,0x91f71ec0100435,0x6238885b14424,0x144988885100401,0x16f9a88e2589001,0x8a49816e2806a27,0x842169498e789b,0x84b98b39b0862b,0xb98b49d2e4b9]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_22 : List (List Nat) := [[w53,w118,w141,w182,w266,w281],[w118,w141,w166,w182,w277,w294],[w118,w141,w166,w182,w294,w304],[w6,w118,w141,w182,w266,w298],[w118,w141,w173,w266,w281,w298],[w52,w118,w141,w266,w281,w298],[w118,w141,w182,w236,w277,w294],[w11,w118,w141,w182,w266,w298],[w118,w141,w182,w239,w272,w294],[w1,w118,w141,w182,w266,w281],[w6,w119,w141,w182,w266,w281],[w5,w118,w141,w182,w266,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_22 : LevelN true n29_T 5 n29_d5_22 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x698cb25c1a16c01,0xe8cb985a2de8a2c,0x8c8cc26231007a4,0xd2310b49be9fa6,0x45b0a6358d001,47]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_23 : List (List Nat) := [[w6,w118,w141,w182,w267,w281],[w118,w141,w182,w239,w295],[w6,w118,w141,w182,w262,w281],[w118,w141,w182,w239,w250,w294],[w118,w141,w182,w239,w250],[w6,w118,w141,w173,w266,w281],[w6,w52,w118,w141,w266,w281],[w6,w54,w118,w141,w182,w266],[w6,w118,w141,w182,w266,w304],[w3,w22,w118,w141,w182,w294],[w118,w141,w182,w239,w297],[w118,w141,w175,w182,w266,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_23 : LevelN true n29_T 5 n29_d5_23 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x69c2d0b42f19a34,0xb42d0b49b0b42d,0x1982f8d49b26c9b,0x1a39d1387000fa4,0x139a81384e8de36,0x1384e1384e8e04e,0x2606d8de3a8e630,0xeb62eec0b82623b,0xe9e3b86c34eaa3d,0xd0348f237ecb90,0xd03426c340d1a9,0x26cb9ec4b926c34,0x8a837]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_24 : List (List Nat) := [[w118,w141,w175,w182,w281],[w11,w54,w118,w141,w182,w266],[w141,w173,w182,w213,w266,w281],[w52,w118,w141,w173,w182,w281],[w118,w141,w182,w239,w276,w294],[w118,w141,w173,w182,w280,w281],[w118,w141,w173,w280,w281],[w118,w141,w173,w182,w281,w304],[w11,w118,w141,w173,w182,w281],[w118,w141,w182,w236,w239,w302],[w13,w118,w141,w182,w266,w281],[w118,w141,w182,w239,w240,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_24 : LevelN true n29_T 5 n29_d5_24 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0xdc370ddaa0dc37,0x2622f2e0b80dc37,0x9004b0063f00421,0x8fc4b12fb512dab,0x12c9812c9812c71,0x2e24326098ed84b,0x8c6450dc988efb8,0x90c6626fba]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_25 : List (List Nat) := [[w118,w141,w182,w240,w294],[w118,w141,w182,w237,w294],[w2,w55,w118,w141,w182,w239],[w2,w30,w118,w141,w182,w239],[w40,w52,w141,w182,w266,w281],[w52,w118,w141,w182,w266,w289],[w118,w141,w182,w239,w254,w294],[w118,w141,w182,w254,w294],[w52,w118,w141,w182,w186,w266],[w118,w141,w169,w182,w294],[w52,w118,w141,w182,w261,w281],[w3,w55,w118,w141,w182,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_25 : LevelN true n29_T 5 n29_d5_25 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x26c66199ad19866,0x26c9b26c6619866,0x26c2f0bdae0bc2f,0xeec9b26c2f0bc2f,0xeea48eee412e4b9,0x925b188c31004b9,0xccb902490d24a,0x1a06813a4c92c70,0xe6068934681a1af,0x923b4dc8681a068,0x93834928cb9323a,0xddb00dcb90dc37,0xde0c2e437e6437,0xbcb92e7730dc37,0x8f24cf0e448cbbf]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_26 : List (List Nat) := [[w118,w141,w182,w239,w274,w294],[w16,w118,w141,w182,w266,w281],[w118,w141,w182,w236,w304],[w118,w141,w181,w182,w239,w294],[w57,w118,w141,w182,w239,w294],[w118,w141,w182,w183,w239,w294],[w118,w141,w183,w239,w294],[w118,w141,w174,w182,w266,w281],[w118,w141,w174,w266,w281],[w118,w141,w182,w185,w266,w281],[w118,w141,w167,w182,w239,w294],[w141,w182,w195,w218,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_26 : LevelN true n29_T 5 n29_d5_26 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0xfa501382f0045b,0xf49b0f83e6d43e,0x26fc42e49b0f83d,0xc031c09b2e651,0x1b1b7944341a070,0x1b037ec8b900c70,0x1b09b1b06c9486c,0x2e7b22e49b1b06c,0x1986d6e00116c9b,0x1b6531b46d93c98,0x1b46d2606d2606d,0x915ba2e0b893c98,0x6a206ec031c037,0xfd0004c3f066]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_27 : List (List Nat) := [[w6,w118,w141,w182,w196,w239],[w118,w141,w166,w196,w239,w281],[w48,w118,w141,w196,w239,w281],[w10,w118,w141,w182,w196,w239],[w118,w141,w182,w239,w293],[w48,w118,w132,w141,w239,w281],[w118,w132,w141,w182,w239,w303],[w118,w141,w166,w182,w258,w281],[w50,w118,w141,w182,w239,w281],[w6,w118,w141,w182,w239,w258],[w118,w141,w143,w182,w239,w298],[w75,w118,w141,w182,w281,w305]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_27 : LevelN true n29_T 5 n29_d5_27 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x33100403c83fcfe,0xb5000b7c94009d,0xb42d0b42d1182d,0x270982749b2fc2d,0x1a1052708b0d097,0x10bf0d10527030,0xbf]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_28 : List (List Nat) := [[w12,w75,w118,w141,w182,w281],[w6,w87,w118,w141,w182,w239],[w6,w83,w119,w141,w182,w239],[w6,w83,w118,w141,w182,w241],[w75,w118,w141,w182,w281,w283],[w75,w118,w141,w182,w283],[w0,w75,w118,w141,w182,w281],[w6,w83,w118,w141,w182,w235],[w75,w118,w141,w182,w246],[w118,w141,w182,w193,w239,w281],[w75,w118,w141,w182,w275,w281],[w75,w118,w141,w176,w182,w303]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_28 : LevelN true n29_T 5 n29_d5_28 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0xf2c04958fe01066,0xb4bf0bc66f2fcc,0xb5be0b42d0b4bf,0xb4021ec660b42d,0x1389f1982ff3256,0x27cd727e541389f,0x1384e139bf1384e,0x22c9706a0000019,0x9f]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_29 : List (List Nat) := [[w118,w140,w141,w182,w239,w281],[w12,w83,w118,w141,w182,w239],[w77,w118,w141,w182,w239,w281],[w75,w118,w141,w182,w241,w281],[w6,w75,w118,w141,w182,w303],[w6,w29,w75,w118,w141,w182],[w90,w118,w141,w182,w239,w281],[w75,w118,w141,w182,w253,w281],[w118,w141,w145,w182,w239,w303],[w75,w118,w141,w180,w182,w281],[w56,w75,w118,w141,w182,w281],[w75,w118,w141,w182,w191,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_29 : LevelN true n29_T 5 n29_d5_29 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 512 7 [0x9834000c9983466,0x692ebf1a25c4c2a,0x27c830d4fa7c9c41,0x1a0047b020f49c9f,0x65f013e34]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_30 : List (List Nat) := [[w75,w118,w141,w168,w182,w281],[w45,w75,w141,w182,w281],[w75,w125,w141,w176,w182,w281],[w75,w125,w141,w182,w281,w298],[w6,w75,w125,w141,w182,w281],[w48,w83,w130,w141,w182,w239],[w118,w132,w141,w182,w196,w239],[w118,w138,w141,w182,w196,w239],[w75,w141,w182,w195,w218,w281],[w75,w118,w141,w176,w195,w281],[w48,w83,w118,w141,w196,w239],[w75,w118,w141,w182,w281,w299]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_30 : LevelN true n29_T 5 n29_d5_30 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x9c10087b95466,0x3f0791ec0200802,0x1ec310c4fc3f05b,0xf425b1ec9796a59,0xb7d2974043f89d,0x25c023f33613100,0xbf400cc27515]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_31 : List (List Nat) := [[w7,w75,w118,w141,w182,w281],[w118,w132,w141,w182,w239,w258],[w75,w133,w141,w163,w182,w281],[w75,w118,w133,w141,w182,w293],[w75,w118,w141,w182,w281,w293],[w75,w118,w141,w182,w293],[w4,w75,w118,w141,w182,w281],[w75,w89,w118,w133,w141,w182],[w75,w89,w118,w141,w182],[w75,w118,w133,w141,w176,w281],[w48,w83,w118,w132,w141,w239],[w75,w118,w141,w176,w182,w292]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_31 : LevelN true n29_T 5 n29_d5_31 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0xd1051b0021ec66,0xb6609866000a5f,0x2fc2d2fd16f584e,0xb42d70c2d0b42d,0x87b19bd62fc2d,0x35c4e9842df442d,0xf444e27c4e27c9f,0x7104e1384e1389f,0x9889c27516f4c4e,0x9ff4c97]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_32 : List (List Nat) := [[w6,w75,w118,w141,w182,w292],[w75,w118,w141,w177,w182,w281],[w50,w83,w118,w141,w182,w239],[w75,w118,w141,w182,w231,w281],[w68,w75,w118,w141,w182,w281],[w6,w75,w118,w141,w151,w182],[w75,w118,w141,w182,w194,w281],[w75,w118,w141,w176,w182,w298],[w75,w118,w141,w152,w182,w281],[w6,w75,w118,w141,w182,w298],[w6,w77,w118,w141,w182,w281],[w75,w77,w118,w141,w182,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_32 : LevelN true n29_T 5 n29_d5_32 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x1a0340087b0d097,0x87b198cb7189c,0x1ef742fc9771e5e,0x8bf0b66372002,0x19a5a454669902f,0x87b]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_33 : List (List Nat) := [[w77,w118,w141,w182,w281],[w6,w74,w118,w141,w182,w281],[w6,w75,w119,w141,w182,w281],[w6,w54,w75,w118,w141,w182],[w75,w90,w118,w141,w182,w281],[w90,w118,w141,w182,w281],[w100,w141,w182,w222,w239,w281],[w118,w141,w182,w222,w277,w281],[w118,w141,w182,w222,w281,w303],[w81,w118,w141,w182,w239,w281],[w82,w118,w141,w166,w182,w281],[w60,w118,w141,w182,w239,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_33 : LevelN true n29_T 5 n29_d5_33 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x198661986619a65,0x4551519866199c9,0x99a642fc2f99866,0x1a25c99c9f98c02,0x35c681a04e27c9f,0x1a068728681a09f,0x8ac200026735c68,0xf74718b26872c5b,0x19f7c9d9aa15,0x9a1cc12fdd26002,0x734bf]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_34 : List (List Nat) := [[w60,w118,w141,w182,w239],[w118,w141,w166,w182,w281,w305],[w12,w118,w141,w166,w182,w281],[w49,w118,w141,w182,w239,w281],[w118,w141,w182,w239,w252,w281],[w118,w141,w166,w182,w253,w281],[w85,w118,w141,w166,w182,w281],[w62,w118,w141,w182,w239,w303],[w62,w118,w141,w182,w239],[w56,w118,w141,w166,w182,w281],[w6,w84,w118,w141,w182,w239],[w82,w129,w141,w182,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_34 : LevelN true n29_T 5 n29_d5_34 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x57e6f9ba6d9a66c,0x2fdce98e2e11846,0x4b426309cf30be4,0x4343227c41309d0,0x9aa71f7c9f27c41,0x2766b9c89741616,0x85e74745609cc9f,0x27c971048b27c9f,0x80c7b003eafa404]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_35 : List (List Nat) := [[w2,w84,w118,w141,w182,w239],[w82,w118,w141,w182,w232,w281],[w10,w84,w118,w141,w182,w239],[w118,w141,w144,w182,w239,w298],[w118,w141,w182,w235,w298],[w6,w31,w118,w141,w182,w239],[w118,w141,w182,w232,w277,w298],[w6,w29,w118,w141,w182,w277],[w12,w54,w118,w141,w182,w239],[w118,w141,w182,w239,w263,w298],[w24,w118,w141,w182,w277,w281],[w24,w118,w141,w182,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_35 : LevelN true n29_T 5 n29_d5_35 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x26e78facfefa404,0x9e8042ffe90b679,0x26cbf9ec4611962,0x2fcbf2fc9c27fea,0x273f02fff09f0bf,0x11bed2fe7d26270,0x9e27f260c2fb27e,0xa05d258e8030898,0x30a7c30a18]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_36 : List (List Nat) := [[w118,w141,w182,w232,w305],[w118,w141,w146,w182,w239,w298],[w86,w118,w141,w182,w239,w281],[w118,w141,w147,w182,w239,w281],[w119,w141,w144,w182,w239,w281],[w119,w141,w182,w239,w241,w281],[w119,w141,w182,w241,w281],[w119,w141,w182,w235,w239,w281],[w119,w141,w182,w235,w281],[w6,w29,w119,w141,w182,w239],[w118,w141,w144,w182,w241,w281],[w118,w141,w144,w182,w235,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_36 : LevelN true n29_T 5 n29_d5_36 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x2fe7ea0dd359282,0x2609f22cbfa1098,0x190b4bf260bf,0xa109b2616501002,0xa4041989b06400,0x312668d09b09c13,0xa1634098260a866,0x26c3322088f2c9b,0xa1c2b0ac2e0bffa,0x26c4611bcc26e66,0xa242a09bfaff3fa,0xb82b1982f1989b,0xbc9b0bc6626e8a]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_37 : List (List Nat) := [[w93,w141,w144,w182,w239,w281],[w118,w141,w144,w182,w267,w281],[w74,w118,w141,w144,w182,w281],[w118,w141,w144,w182,w239,w302],[w48,w118,w141,w148,w182,w281],[w118,w141,w144,w182,w239,w303],[w10,w118,w141,w148,w182,w281],[w118,w141,w182,w235,w241,w281],[w6,w29,w118,w141,w182,w241],[w6,w76,w118,w141,w182,w281],[w76,w118,w141,w182,w239,w281],[w48,w118,w141,w182,w241,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_37 : LevelN true n29_T 5 n29_d5_37 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 2048 5 [0x7c518a2d02800,0x2f40ca2545866,0x28c05e19945066,0x28d7d20bd46a07,0x9c806f8201004,0x9d4ff0101a097,0x9780a25c5f89b,0x2890cca1417866,0x660040000c866,0x3a83084d898]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_38 : List (List Nat) := [[w76,w118,w141,w182,w241,w281],[w76,w118,w141,w182,w281],[w118,w141,w142,w182,w239,w281],[w6,w29,w118,w141,w182,w235],[w6,w118,w141,w182,w264,w281],[w118,w141,w182,w239,w269],[w48,w118,w141,w182,w246],[w6,w29,w48,w118,w141,w182],[w6,w118,w141,w157,w182,w239],[w6,w118,w141,w182,w239,w253],[w6,w118,w141,w182,w253],[w6,w85,w118,w141,w182,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_38 : LevelN true n29_T 5 n29_d5_38 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 2048 5 [0x665242601302a,0x1d50cc19833098,0x1900019833066,0x2d0041984d898,0x28780efe85f804,0x2f0cc0bd4502f,0x29509c1394a27b,0x4e09c7582704e,0x4e09c138f540a,0x40c52efbc4e84e,0xc213e27d4d299,0x9f13ea6c4e09f,0x29708c118b7a9c,0x1d71163085f89c,0x23d53b0393628e,0x8b11627c4f89f,0x9f13a27445a8f,0x29f536a784588b,0x2a047a22c45970,0x86c82834]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_39 : List (List Nat) := [[w6,w56,w118,w141,w182,w239],[w6,w32,w118,w141,w182,w239],[w6,w118,w141,w153,w182,w239],[w6,w118,w141,w182,w191,w239],[w98,w141,w156,w182,w239,w281],[w118,w141,w156,w182,w239,w297],[w67,w118,w141,w157,w182,w281],[w10,w118,w141,w157,w182,w239],[w79,w118,w141,w182,w239,w281],[w48,w118,w141,w182,w253,w281],[w10,w118,w141,w182,w253],[w79,w118,w141,w182,w253,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_39 : LevelN true n29_T 5 n29_d5_39 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 2048 5 [0x4157f82744fa70,0xb97e6a405fc05,0x4f3b02fc96a1c,0x41754416c10000,0x105172a881a2a4,0x6817032c5c834,0x371aea8c1baa5,0x19130a9d392a6,0x9809c1a001000,0x9f13aaa5540d7,0x9f11627c4faaa,0x2ac3b25c55589d,0x9d08243554098,0x55035c4c09f]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_40 : List (List Nat) := [[w79,w118,w141,w182,w281],[w56,w118,w141,w182,w239,w288],[w118,w141,w182,w224,w281],[w48,w118,w141,w153,w182,w281],[w105,w141,w182,w239,w263,w281],[w51,w118,w141,w182,w239,w281],[w118,w141,w182,w263,w303],[w80,w118,w141,w182,w239,w281],[w118,w141,w149,w182,w239,w281],[w23,w118,w141,w182,w303],[w85,w118,w141,w182,w232,w303],[w85,w118,w141,w182,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_40 : LevelN true n29_T 5 n29_d5_40 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 2048 5 [0xd70d0260342ad,0x683b41a0342ae,0x2a954035c34068,0x1db06e0dc4f897,0x9706eabc1b837,0x3706e8305c037,0x58139079f341a,0x2b00b608810000,0x370d206400070,0x2b107c0f865867,0x3d07c7741f03e,0x9707a0f8f82b0,0x2b35640f81f03e,0x3e5689f84588b,0x32ad95a83d,0x2b709c0bc0c800,0x97116adc4588b,0x2b811622c45897,0x8b1165cd5ca9b,0x8b11622d5d21d,0x2b607a0e81dabb,0x3e57aaf04c2b2,0x3e3e4af81f098,0x3d07a4155f83d,0x2b320a0f41e9de,0x5744141e83d]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_41 : List (List Nat) := [[w118,w141,w180,w182,w232,w303],[w56,w118,w141,w182,w232,w303],[w56,w118,w141,w182,w232],[w33,w118,w141,w182,w303],[w85,w131,w141,w182,w239,w281],[w118,w141,w182,w197,w239,w281],[w118,w141,w182,w227,w239,w281],[w118,w141,w159,w182,w239,w281],[w94,w141,w146,w182,w239,w281],[w47,w118,w141,w182,w239,w281],[w118,w141,w146,w182,w239,w304],[w71,w118,w141,w182,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_41 : LevelN true n29_T 5 n29_d5_41 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x22c9f22c970e83b,0x7cac0262bb25eb8,0x27e9b27ec12fc98,0xad2c377d74b089f,0xb109f22c9f27c9f,0xb143a25c8b22eb6,0x2bc262c678175,0x66bd87f931f07b,0xaf8ff1ebe59c400,0x1a019002c706400,0x16e2108000b0034,0x3fc341a4190007c,0x190103d414b9,0x1e30dc6c]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5_42 : List (List Nat) := [[w118,w141,w182,w223,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_42 : LevelN true n29_T 5 n29_d5_42 :=
  levelStep_fast (nl := 372) (nx := n29_x4) (hintWords 1024 6 [0x1986d88019001e4]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
def n29_d5 : List (List Nat) := (((((n29_d5_0 ++ n29_d5_1) ++ (n29_d5_2 ++ (n29_d5_3 ++ n29_d5_4))) ++ ((n29_d5_5 ++ n29_d5_6) ++ (n29_d5_7 ++ (n29_d5_8 ++ n29_d5_9)))) ++ (((n29_d5_10 ++ n29_d5_11) ++ (n29_d5_12 ++ (n29_d5_13 ++ n29_d5_14))) ++ ((n29_d5_15 ++ (n29_d5_16 ++ n29_d5_17)) ++ (n29_d5_18 ++ (n29_d5_19 ++ n29_d5_20))))) ++ ((((n29_d5_21 ++ n29_d5_22) ++ (n29_d5_23 ++ (n29_d5_24 ++ n29_d5_25))) ++ ((n29_d5_26 ++ (n29_d5_27 ++ n29_d5_28)) ++ (n29_d5_29 ++ (n29_d5_30 ++ n29_d5_31)))) ++ (((n29_d5_32 ++ n29_d5_33) ++ (n29_d5_34 ++ (n29_d5_35 ++ n29_d5_36))) ++ ((n29_d5_37 ++ (n29_d5_38 ++ n29_d5_39)) ++ (n29_d5_40 ++ (n29_d5_41 ++ n29_d5_42))))))
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n29_l5_0 n29_l5_1) (LevelN_append n29_l5_2 (LevelN_append n29_l5_3 n29_l5_4))) (LevelN_append (LevelN_append n29_l5_5 n29_l5_6) (LevelN_append n29_l5_7 (LevelN_append n29_l5_8 n29_l5_9)))) (LevelN_append (LevelN_append (LevelN_append n29_l5_10 n29_l5_11) (LevelN_append n29_l5_12 (LevelN_append n29_l5_13 n29_l5_14))) (LevelN_append (LevelN_append n29_l5_15 (LevelN_append n29_l5_16 n29_l5_17)) (LevelN_append n29_l5_18 (LevelN_append n29_l5_19 n29_l5_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n29_l5_21 n29_l5_22) (LevelN_append n29_l5_23 (LevelN_append n29_l5_24 n29_l5_25))) (LevelN_append (LevelN_append n29_l5_26 (LevelN_append n29_l5_27 n29_l5_28)) (LevelN_append n29_l5_29 (LevelN_append n29_l5_30 n29_l5_31)))) (LevelN_append (LevelN_append (LevelN_append n29_l5_32 n29_l5_33) (LevelN_append n29_l5_34 (LevelN_append n29_l5_35 n29_l5_36))) (LevelN_append (LevelN_append n29_l5_37 (LevelN_append n29_l5_38 n29_l5_39)) (LevelN_append n29_l5_40 (LevelN_append n29_l5_41 n29_l5_42))))))
def n29_x5 := toC16 n29_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len5 : 505 = n29_d5.length := by decide +kernel
def n29_d6_0 : List (List Nat) := [[w141,w182,w203,w239,w281],[w91,w141,w166,w182,w239,w281],[w91,w141,w182,w239,w277,w281],[w6,w91,w141,w182,w239,w281],[w48,w91,w141,w182,w239,w281],[w91,w141,w182,w232,w239,w281],[w91,w141,w182,w239,w281,w303],[w10,w91,w141,w182,w239,w281],[w141,w182,w216,w228,w239,w281],[w141,w216,w228,w239,w281],[w70,w141,w182,w216,w239,w281],[w70,w141,w216,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_0 : LevelN true n29_T 6 n29_d6_0 :=
  levelStep_fast (nl := 505) (nx := n29_x5) (hintWords 1024 6 [0x681a068060681a,0x68000180600006,0x681a0681a0681a,0x681a0681a0681a,0xd3d555501901c19,0x5635055b4ed3557,0x56b52d455bd4d59,0x37575795d57354,0x655f0801f0640d,0x7c1f5501f0641f,0x68210681f07c1f,0x80210842108421,0x8359080100800f,0x588200802058422,0x781e5540e03820,0x781e0641e0641e,0x6824068240901e,0xd70205842409024,0xd775c03c2004020,0x642259d6608b5e,0x64280a1690a168,0x881a0a42906819,0x5b7655ad6a08011,0x4c1258d6f0816e,0xa0280a02855813,0x88290a4290a428,0x65725c4225c163,0xc431068190741d,0x800d0800e0801a,0x882008174db020,0x741d55c100436e,0xc4310c41d0741d,0x8020da42008031,0x6438570150576f,0xe0380e03806438,0xe4390683906838,0x5e177080390e439,0x802259020d7420,0x5e4220801808017,0xfd5d0581608020,0xfc190fc3f0fc3f,0x10040100400fc19,0xda9621001a1001a,0x5ed6d5997a5c75b,0x60220817908820,0x108420642005c22,0x801a10c4306819,0x8015083760817c,0x108425781705c16,0x10c4310c4210842,0x81765976b08043,0x681a0682208020,0x684a0697e1181a,0x681a118081284a,0x6807018060681a,0xde77860b7a6017f,0x180001800ded81,0x60c4c01c4a01c00,0x14d84df0531337d,0x1284a0184a0684a,0x697e0201a1284a,0x681a0681a0681a,0x181a0681a0681a,0x60180001800,0x1284a1284a1284a,0x619851284a1284a,0xe0587dff7e62380,0x1846e118b62989,0x130050141a0141a,0x11b8514c4c1198c,0x697e1181a06853,0x681a0685a0681a,0x1198d118080201a,0x6b8711b861198e,0x118050685a0197e,0x11b88119901198f,0x1685a1681a16b89,0x681a0681a06808,0x681a0681a0681a,0x1685a1685a1681a,0x64d926445a1685a,0x38c]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6_1 : List (List Nat) := [[w141,w182,w216,w239,w266,w281],[w141,w182,w216,w239,w294],[w75,w141,w182,w216,w239,w281],[w75,w141,w182,w216,w281],[w141,w166,w182,w216,w239,w281],[w141,w182,w216,w239,w277,w281],[w6,w141,w182,w216,w239,w281],[w48,w141,w182,w216,w239,w281],[w141,w182,w216,w232,w239,w281],[w141,w182,w216,w239,w281,w303],[w10,w141,w182,w216,w239,w281],[w102,w141,w182,w228,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_1 : LevelN true n29_T 6 n29_d6_1 :=
  levelStep_fast (nl := 505) (nx := n29_x5) (hintWords 1024 6 [0x16c1a16c1a0681a,0x1301a0681a0685b,0x41a0684c00994,0x11998e438f65401,0x16c5b16d9911983,0x16c1966d9a16c5b,0xe541a0281916c19,0x685a014f9867b96,0x681a0681a06853,0x1c01a1c01a1c01a,0x681a1c0701c070,0x101a0681a0681a,0x68da200c0300f8d,0xe89a869f9f6979d,0xe8c701c0701c070,0x6b1ab1c0701c070,0x6bc4c0044ce9dad,0x64191ec7b1184c,0x241aea47b13019,0x681a14c4cea84c,0x6504c0681a1ec1a,0x8020681a0681a,0x1ec7b133ac6c84c,0xeb84c6d04c1ec7b,0x131b6130016501a,0x1ec7b1ec7b1edb7,0x69ba131b9131b8,0x1ec1a0681a0681a,0x687b1ec7b1ec1a,0x81a0681a0681a,0xeddbd6f1bb00802,0x6fc1a1ec7b1ec7b,0x7c211197f1301a,0x3c4ced1a213195,0x130101300f03c4c,0x1180d03453133b9,0x119c21304c7044c,0x782463580131c3,0x7101a60c1a6cb8f,0x130460380eed5a3,0xeec4c0404c119c1,0xe0001e07bbe,0x14fc0efc4603c10,0x119ca06853725c8,0x44111181114c1a,0x11846f15cb1184c,0x11981048467344c,0x6cd976f5a40a029,0x118537384604c13,0x7441a741cf14c46,0x38000384c0684c,0x1304c0344c00010,0xf34531304c74fcb,0x131980743163982,0x1304c040106f9a5,0x741d739c513046,0xe03964589f384c,0x133951301a7581a,0x75c4c0541514d9c,0x14dc6133bf13046,0x5c4c0643806438,0x131d814c4c0604c,0xe583f101926284c,0x69a006bad675b4,0xef3c870c16059d9,0xfdda119c8119cf,0xfc190fc3f0fc3f,0x14c4c7605313019,0x76c1a1301714c18,0x775dc1304c0684c,0x6442f5c461304c,0x584c0544c10819,0x1319e1084364d8b,0xf244c05c176d59f,0x1304c10842755c7,0x18060180614c4c,0x60184a1284a,0x77c5a77c1a0681a,0x68940681a0681a,0xf6bd978fdb785e0,0xf71e2]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6_2 : List (List Nat) := [[w70,w118,w182,w228,w239,w281],[w118,w141,w166,w182,w228,w239,w281],[w118,w141,w182,w228,w239,w277,w281],[w6,w118,w141,w182,w228,w239,w281],[w48,w118,w141,w182,w228,w239,w281],[w118,w141,w182,w219,w228,w239,w281],[w118,w141,w182,w228,w239,w280,w281],[w118,w141,w182,w239,w280,w281],[w9,w118,w141,w182,w228,w239,w281],[w9,w118,w141,w182,w239,w281],[w34,w118,w141,w182,w228,w239,w281],[w118,w141,w182,w228,w232,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_2 : LevelN true n29_T 6 n29_d6_2 :=
  levelStep_fast (nl := 505) (nx := n29_x5) (hintWords 1024 6 [0x180811c1a25446,0x120485f84612000,0x184a0689677c48,0x25de42041f0357f,0x25de50681e03980,0x128572645513498,0x4d8179fdf26806,0x2781a7a09d26c28,0x60be37a45015c55,0x15185f909707410,0x1558625dec281e0,0x7b0317944a019e1,0x155830905515c98,0x154001540015400,0x260a2090a106498,0x26051261e409024,0x2609d263e6260a0,0x61deff9ca32749b,0x158007c09b78856,0x2ca52900c00056,0x26c97044a614813,0x25c9726c98fa898,0x159840a45629c9b,0x7ac9b0a4290a429,0x91e80184a7c89b,0x78c57623ed7cc55,0x7d43805589fa497,0xf98977ddf625c1a,0x7e09d7b497]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6_3 : List (List Nat) := [[w118,w141,w182,w228,w239,w281,w303],[w10,w118,w141,w182,w228,w239,w281],[w70,w122,w141,w182,w239,w281],[w70,w118,w141,w182,w239,w257,w281],[w118,w141,w182,w239,w257,w281],[w2,w118,w141,w182,w239,w281],[w70,w118,w141,w155,w182,w239,w281],[w70,w118,w141,w182,w239,w277,w281],[w48,w70,w118,w141,w182,w239,w281],[w70,w118,w141,w182,w232,w239,w281],[w70,w118,w141,w182,w239,w281,w303],[w10,w70,w118,w141,w182,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_3 : LevelN true n29_T 6 n29_d6_3 :=
  levelStep_fast (nl := 505) (nx := n29_x5) (hintWords 1024 6 [0x2749825c3f0598a,0x7e1fa260987e49b,0x5d8bfd4977ec97,0x209d26feb25c42,0x2a01a1284600008,0xfd8467f8467f446,0x200802008fdc46,0x68460685a02008,0x7f41a0681a0681a,0x2a58f2a846118a9,0xa9000a963024,0x285502424090a9,0x1644611824090a2,0xfe0462b0102ac0e,0x9d26c9827498,0xa52941929446,0x25c76118a411800,0x25c4611bf926046,0x11829294ad11897,0x118292b8290a4a5,0x2a4aa7fa0126c46,0x7bfc8099011897,0x918d0c44625c0e,0x118970401dffa04,0x11a0625c150e18e,0x6449d7fc97fe097,0x2749825c160fe07,0x64a08118981189b,0x1084625e0925e07,0x64c9d26ffa25c17]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6_4 : List (List Nat) := [[w107,w141,w182,w239,w266,w281],[w75,w118,w182,w266,w281],[w118,w141,w166,w182,w266,w281],[w118,w141,w182,w239,w294,w298],[w6,w118,w141,w182,w239,w294],[w48,w118,w141,w182,w266,w281],[w118,w141,w173,w182,w239,w266,w281],[w118,w141,w173,w182,w239,w281],[w52,w118,w141,w182,w239,w266,w281],[w52,w118,w141,w182,w239,w281],[w118,w141,w166,w182,w239,w281,w294],[w118,w141,w182,w239,w266,w281,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_4 : LevelN true n29_T 6 n29_d6_4 :=
  levelStep_fast (nl := 505) (nx := n29_x5) (hintWords 2048 5 [0x10b682800801,0x10020042d801,0x1a0340680d000,0x1a0401ed05820,0x20d1302610601a,0xb241e2604c20e,0x984222610801a,0xaf13084c4c212,0xaf15e2bc4b8af,0x5f12e25c4b897,0x9712e25c00802,0x5f32817c2f897,0x5f0be17c2f85f,0x5f0be82c2f85f,0x981308502f85f,0x41243085d0b215,0xb513086c4c21a,0x5b12e2d800821,0x19516c0045b001,0x210348305a8b5,0x2112e2dc1081a,0x3112e1844b821,0x1e417025e0a897,0x6217487d0f21d,0x31362ec5d196,0x620c42e8018ba,0xbd0c40684e8bc,0x4683226c3101a,0xbe13611a0d09b,0x9b1722fc5f89d,0x640c406a0d8b9,0x308c2b80d0bd,0xc01801c06009b,0x2913606801803,0x9d0340a457223,0x22544826c5c865,0x1a44c2e44d89b,0x1a0522b85e89b,0xc332e0a461867,0xc40520a44d8c3,0x9b44e26c4d89d,0xc518a0051409b,0x1a0620c40d001,0x9704225c63097,0x9712f08e11097,0x19806231e120b8,0x97190834638c7,0x9c08c11818831,0x20e0d40042d89c,0xc50340685b214,0x461302604c051,0x460d40001086a,0x6a0001a800019,0x719201435046,0x210d408410880,0xd15811810821,0x4615632865021,0x9d08c26c4e810,0x4608c8844c046,0x145c8b42322c,0xb60340686285b,0x20f0a30a51786a,0x981302604c215,0x2310a200000051,0x4f00e0000c851,0x100aa26002857,0x21d1321a434831,0x2331368c84e80d,0x5113a2751a09b,0x31062144cc831,0x21d0620c418851,0x23646a26210098,0xd0061c218a37,0xb981e0691c81f,0x9b12e2745c89b,0x21e1728ee19897,0x22c42e33409097,0x9812e8f51e235,0x23e1362744c097,0x2604d898]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6_5 : List (List Nat) := [[w6,w118,w141,w182,w239,w266,w281],[w48,w118,w141,w182,w239,w281,w294],[w118,w141,w182,w232,w239,w294],[w118,w141,w182,w239,w294,w303],[w10,w118,w141,w182,w266,w281],[w10,w118,w141,w182,w239,w294],[w118,w141,w182,w236,w239,w281,w294],[w118,w141,w182,w239,w281,w304],[w11,w118,w141,w182,w239,w266,w281],[w11,w118,w141,w182,w239,w281],[w107,w141,w182,w266,w281],[w118,w141,w166,w182,w239,w294]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_5 : LevelN true n29_T 6 n29_d6_5 :=
  levelStep_fast (nl := 505) (nx := n29_x5) (hintWords 2048 5 [0x9813025c0085b,0x43808c26023097,0x23608c86014013,0xb913a26d20a40,0x9b12e2745c89b,0x21903a0421d897,0xce87a25e1e0b9,0xcf006338ce039,0x1a81233867803,0x390720e40d039,0x24648a2e44e8d0,0x4303da2e61a8b9,0xb91a42e4688b9,0xd31722e52389b,0x9b1a834cce840,0x401a600c69803,0x400342746a840,0x2481361000d0d6,0x24913709a1ca3b,0x9b12e9284d89b,0x9d1b026c4b897,0x1a1ac1ac2001a,0xda1b40044b8d9,0x1a08610c0d001,0x9788a25d25897,0x431b836c4b839,0xdd4223706e19e,0x3fa45c10c21897,0x9813027521a3d,0x31a23440189d,0xd949a10c5c81a,0xb949c2e40d043,0xb903433c5cc48,0x6e03410c6c8d6,0xde1bc67c218de,0x9d1be10c2189b,0xb947026e1d0b9,0x40b1c026c5c8b9,0xd803406867c13,0x971362e44d8e1,0x1c4680200e2,0xe2000388000e2,0xd608038c0c898,0x9843c26072040,0x461301184dc17,0xb948e2e05ca50,0x981ca260708b8,0xe71cc0680d0da,0x9813086d098e5,0xe51ca0004c098,0xb1d23a006000,0x1708c26d28846,0xb81d41bc37843,0x431ca3884c015,0x43086394729a1,0x2441370850f843,0x11702604c0b8,0x100216c00801,0x5b0b69482d85b,0x5b0020040085b,0x1a03416c2d85b,0x20b0f60680d01a,0x1a0340680d01a,0x2541302612981a,0x2598a295d2b255,0x211d62612d098,0x30e02e476003,0xeb3443b0018ec,0xb904206a270eb,0x210340840d25b,0xb981e3b410821,0x9b1723b85c872,0xb91729762a8b9,0x2e52f0b9]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6_6 : List (List Nat) := [[w118,w141,w182,w239,w277,w294],[w6,w118,w141,w182,w266,w281],[w48,w118,w141,w182,w239,w294],[w118,w141,w173,w182,w266,w281],[w118,w141,w182,w239,w294,w302],[w2,w118,w141,w182,w239,w294],[w52,w118,w141,w182,w266,w281],[w118,w141,w182,w236,w239,w294],[w118,w141,w182,w239,w294,w304],[w3,w118,w141,w182,w239,w294],[w11,w118,w141,w182,w266,w281],[w118,w141,w182,w195,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_6 : LevelN true n29_T 6 n29_d6_6 :=
  levelStep_fast (nl := 505) (nx := n29_x5) (hintWords 2048 5 [0x31de68c120ef,0x44f1de3c0018f0,0x1a04806812024,0xb94bb04078824,0x4591723b85cc58,0x45c4c51603945a,0x18bc26c4da64,0xf21e416c79266,0x2905206800801,0x2684ce1cc5c01a,0x4644d426231098,0x291e83cd2fc65,0xf54ae3d07a1a4,0x26e4da0a414a18,0x2701709bd2f8b8,0x31dc3b801c6a,0xb90340c41881a,0xb91723b05c8f0,0x46c1722e53909b,0xf634a0c47b46d,0xf70620c52c0f6,0xb98d02e45ca19,0x10421aa370b9,0x6a00216d3b06a,0x6a0d469835001,0x210ee08431a53,0x2142808410821,0x514ee1d04c021,0x27917099e388b8,0x2604ee2613d098,0x6217a9f13da6d,0x31362f45e9a7,0xbd0062f4018bd,0x620c41883809b,0x47283226c3109b,0x7513626e3989b,0x9b17226d3e89b,0x31362ba3b8b9,0xae15c1c05709b,0x22305226c01803,0x27f1362e43b09b,0x28117226c4da80,0x1a80522b85e89b,0x2905226c570ae,0x28213626c4d829,0x10a2a0c4d89b,0x5b0a2a1028801,0x630620c43b801,0xb80d49dc50898,0x2884cb2023fa85,0x1a9062146410b8,0x3106295028851,0x2770620c50a831,0x26e4c22623d898,0x1ab0723824228a,0xe0006380018e0,0xf90723e2290e0,0x4130720e41c839,0x262173219460b9,0xd917320d3e8b9,0x28e1362e4708b9,0x1ac0803585c8b9,0xd600626c6b0d6,0x9b1ac00c6b003,0x9b08010020070,0x4694bc9204d840,0x9b136a3c4dc74,0xb951c26c5ca90,0xb91b226c7089b,0xd90e03645c803,0x4317200c018d9,0x2925222e45ca4d,0xb991b2305c8b9,0x431b23585c8e0,0x431363646c9ad,0x27117226c21843,0xb91722e54589b,0x11ca3940089b,0x2671f610c218fa,0xe717123d32a95,0x1ae08639471898,0x21b086968728e5,0x2638f89f021843,0xb81302605c275,0xf26bc12079,0x790000654b879,0x50480903c800,0x7904828803855,0x9712e15c12024,0x49212f2444b897,0xe0f41e812493,0x9b13a27807c91,0x92825c4e89b]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6_7 : List (List Nat) := [[w118,w132,w141,w182,w239,w281],[w118,w141,w182,w239,w258,w281],[w75,w118,w141,w182,w277,w281],[w6,w83,w118,w141,w182,w239],[w75,w118,w141,w176,w182,w239,w281],[w75,w118,w141,w182,w239,w281,w298],[w6,w75,w118,w141,w182,w239,w281],[w48,w83,w118,w141,w182,w239,w281],[w75,w118,w141,w182,w281,w303],[w10,w83,w118,w141,w182,w239],[w75,w125,w141,w182,w281],[w75,w118,w141,w182,w195,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_7 : LevelN true n29_T 6 n29_d6_7 :=
  levelStep_fast (nl := 505) (nx := n29_x5) (hintWords 2048 5 [0x321183e800,0x290fa1f40007d,0xa51480143e846,0x4612e4044e807,0x9708c11a4a898,0x1302411881097,0x2905240c81829,0x460fa0a414829,0x9d13a1184ea9d,0x1b10804104ea9e,0x10400041000104,0xa1c402420040,0x9853e410200e4,0x9d5401184c046,0x9d20a274832a1,0x7e0802748289d,0x10702e4140b07e,0x9721225c84097,0xc212f26c40846,0x22146c81210a,0x240344280110a,0x10b0480901201a,0xd7548a8c6b897,0x10c54c010312a5,0x40084308607c,0x9d0340a41481a,0x4a2942a9c8287f,0x9d94a41555ca3,0x9d53030c4e8c4,0x1b30523104eaa1,0x110380a4148c4,0x49213a25e53097,0x20f62764c046,0x971aeab84ba16,0xbf0243346baaf,0x4a912e26c4b8bf,0x2a312e2fc5fa17,0x4656425e55097,0x2b312e0083d897,0x9b0260a04baaa,0x9756aad10c09d,0x4b020a2744bcaf,0x29a0200744e905,0x1054322704ba9d,0x10f12e4384b89c,0x9712e25e4b897,0x1109623484e897,0x110004440da040,0x1a08010088002,0x2b455e1000d040,0x111574aa951ab9,0x11200810082897,0x4308606802112,0x4b520b2d08281a,0x9d1be27489905,0x10520a2754d8de,0x1b508637c8289d,0x4ae20a10c218df,0x9703400801002,0x9712e25c4b85b,0x212e25c4b897,0x20040083d802,0x2bd0f61ec3d87b,0x7b0f61ec3d87b,0x1a0340680d01a,0x1a0340680d01a,0x97974b015fabe,0x9712e0904b879,0x4bb2292ec4b897,0x1b60481e65e097,0x7b5881e401079,0x240f20083c802,0x2410609041024,0x2c512e15c12024,0xd7590b1c6bcbf]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6_8 : List (List Nat) := [[w75,w118,w133,w141,w182,w281],[w75,w118,w141,w182,w281,w292],[w75,w118,w141,w151,w182,w281],[w75,w118,w141,w176,w182,w281],[w75,w118,w141,w182,w281,w298],[w6,w75,w118,w141,w182,w281],[w48,w83,w118,w141,w182,w239],[w118,w141,w182,w222,w239,w281],[w118,w141,w182,w239,w275,w281],[w118,w141,w166,w182,w277,w281],[w118,w141,w166,w182,w239,w281,w298],[w48,w118,w141,w176,w182,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_8 : LevelN true n29_T 6 n29_d6_8 :=
  levelStep_fast (nl := 505) (nx := n29_x5) (hintWords 2048 5 [0x979761e48a097,0x9712f2ec4b881,0x2ca2280084bcc2,0x1140044500107b,0x822286dc40914,0x8012e20c40881,0x2ce59ab31658d7,0x81102b406bacf,0x97996b4440881,0x4c212e1004b917,0xd712e25c4b897,0x1b908045c6b918,0x11700445c01117,0x11a08046420040,0x2c75aab5169840,0x9712e3a667ace,0xd722e3484b918,0x971ae25c4bcbc,0x1180043488c097,0x1192306e88c002,0xd21a43488d0d2,0x975b035d6b8d7,0x11c57cb646b91b,0x975b425c8ea16,0xd75a6b45628d7,0xd710a0084d085,0x850042140107b,0x1a134068429bb,0x841ae2684d09a,0xd71aeb6c8f0d7,0x12042e47d5f8d7,0x9758e25c5f8bf,0x12137818890adc,0x6224200890802,0x620341880d062,0x11e1aeb746badb,0x2de12eb74420d7,0x975c2b39702df,0x7b108b8801097,0x1a00400842084,0x851ae06814829,0x2181eab0090add,0x291eab656a0f4,0xd70520a47a9bd,0x10520a35d71add,0x9d20a4166f4dd,0x42444880209d,0x1050340c41881a,0xf758249082923,0x1055a4b187b219,0xf737c0c47b89c,0x4dc20a41418831,0xc937e08464905,0x19200064800,0x46042065730c9,0x210420844b880,0x25b4720844b897,0xac00c1a810821,0x210a825d73807,0x5712e02800801,0x2e813a26c4d89d,0x12538058092897,0x9824a00092800,0x2e90342600d2ae,0x12608c1184ea1c,0x9d1260409380e,0x1702c4a04e89d,0x12b12e58495129,0x12a2547042312a,0x1e409612c4bae7,0x8612f3512eaea,0xc212f39672097,0xcd5dcbb44b92c,0x4e817e2fce1012,0x4ea9d225d768bf,0x9c12e0400e89d,0x9c]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6_9 : List (List Nat) := [[w118,w141,w166,w182,w281,w303],[w82,w118,w141,w182,w239,w277,w281],[w82,w118,w141,w182,w239,w281],[w6,w118,w141,w182,w239,w298],[w118,w141,w182,w239,w277,w281,w298],[w6,w118,w141,w182,w239,w277,w281],[w48,w118,w141,w182,w239,w281,w298],[w118,w141,w182,w232,w239,w298],[w10,w118,w141,w182,w239,w298],[w118,w141,w182,w238,w239,w281,w298],[w118,w141,w182,w239,w281,w305],[w12,w118,w141,w182,w239,w277,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_9 : LevelN true n29_T 6 n29_d6_9 :=
  levelStep_fast (nl := 505) (nx := n29_x5) (hintWords 2048 5 [0x1c325e25cb112e,0x4a847625d7412e,0x9711425d7921e,0x9713a25c4b897,0x2ed11622e76cec,0xe03c25c982f5,0x981304c423108,0xa25ee00277824,0x28851019,0x570f20202a898,0xa900400812005,0x9b13a024564f1,0x1c40482884e89b,0x98048090f28a2,0x2404809012220,0x469e6be677aea,0x13313a1197d932,0x2fc17e118230bf,0x16326800009013,0x9b5ba97c9a046,0x2fd1362749aaf6,0x9b13a2604bafe,0x1e2524e09b936,0x2ff9d225c4c00e,0x13913a26c4e89b,0xbf38a2309c137,0x1c62c84ea7c897,0xbf4782fd8093a,0x2fe08c2fe791ed,0x13c17e2749d8bf,0x9b17f3f27d8bf,0xbf60a2fc5fb04,0xbf08c2fc5f8bf,0x9b17e2fc5f93d,0x13e38e5949f025,0xbf5f426c5fa3d,0xbf17e2749fcf8,0x14017e4f44d8bf,0x16626e25c4d8bf,0x26e0009b9c8,0x49c136a8c4c137,0x2ed60c0684c01a,0x9828226e73098,0xc217ec10610bf,0x981305084c140,0x981313d894143,0x98]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6_10 : List (List Nat) := [[w12,w118,w141,w182,w239,w281],[w6,w119,w141,w182,w239,w281],[w6,w118,w141,w144,w182,w239,w281],[w118,w141,w144,w182,w239,w281],[w6,w118,w141,w182,w239,w241,w281],[w6,w118,w141,w182,w241,w281],[w118,w141,w182,w239,w241,w281],[w118,w141,w182,w239,w283],[w0,w118,w141,w182,w239,w281],[w6,w118,w141,w182,w235,w239,w281],[w6,w118,w141,w182,w235,w281],[w118,w141,w182,w235,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_10 : LevelN true n29_T 6 n29_d6_10 :=
  levelStep_fast (nl := 505) (nx := n29_x5) (hintWords 2048 5 [0x1a000508a1000,0x8d0260684db07,0x2613605c08938,0x9802a30893826,0x14239259ca1137,0x2ee56226d52222,0x98184c004dcf6,0x2604c61098,0x5305211984029,0x30a6121182301c,0x46618c2c23046,0x130260a0148cd,0x5354c26d71266,0x30d13614c23046,0x2708c0a452308,0x28026bed87b0e,0xc4136b853409b,0x148000148a4,0x19620290000a4,0x2908c294521ca,0x9b0520a414846,0x60fa0a414a23,0x9862225c80807,0x9712ec484c462,0x290ac29d8980b,0x315a1abec02004,0x4608c09984d0f,0x9b63026c15b17,0x30a04c11813144,0x6604c09813026,0xc21841982330e,0x9b08c0ad8b82b,0x26804c118b5026,0x46184a9c4db19,0x2663026c61046,0x2604c098e596b,0x4c00013026,0x2b30cc26033026,0x2246340684c01a,0x31b08c260234a1,0x12702024c0708e,0xc213626061046,0x250305089b815,0x16c04a09412825,0x2504a73012825,0x2504a09412825,0x2d04a09412825,0x9805a118169e6,0x2d5522fc16c1e,0x516a2a0b53489b,0x4617e0944c0bf,0x9817f4505f89b,0x12708c0004c0bf,0x49c93819,0x460341198f01a,0x4604c09823126,0x462da49c12825,0x4a3136aa84c127,0x31712e09815b0b,0x9b28826c5f846,0x30c05611815b1f,0x2f0560ac1582b,0x9c1380bc2330f,0x9b08c0998b826,0x2b08c5b815afc,0x9c55626d70b20,0x31f13627023046,0x2b0560ac1582b,0x2b39a0ac1596f,0x2b0560ac1582b,0x2b0560ac1582b,0x2f08c0bcf382f,0x9712e0be8d097,0x9c05e8984d82f,0x9712e25c4bca5,0x9c056bf04d89c,0x9712e25c4bd1b,0x4b897]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6_11 : List (List Nat) := [[w6,w48,w118,w141,w182,w239,w281],[w6,w54,w118,w141,w182,w239],[w6,w118,w141,w182,w239,w303],[w6,w29,w118,w141,w182,w239],[w118,w141,w156,w182,w239,w281],[w118,w141,w182,w239,w253,w281],[w118,w141,w182,w239,w288],[w118,w141,w170,w182,w281],[w48,w54,w118,w141,w182,w239,w281],[w10,w54,w118,w141,w182,w239],[w118,w141,w182,w239,w263,w281],[w118,w141,w182,w239,w273,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_11 : LevelN true n29_T 6 n29_d6_11 :=
  levelStep_fast (nl := 505) (nx := n29_x5) (hintWords 2048 5 [0x976360400eaef,0x466467384e89b,0x50d28a1197609d,0x4613e5184e846,0x9d64946c4f846,0x32664a2749a09d,0x462e04d44e89d,0x147136b8d37935,0x9711e2744db15,0x9712e25c4d89b,0x14806025c4d89b,0x2b4480520e7971,0x9b11622d9389b,0x9d28826d9409b,0x14961b3f04eb29,0x9712027500d0f,0x32a12e25d8fb18,0x14813a2759589d,0x241288740b9144,0x4f09ec8d7fab5,0x4f0000c42784f,0x32c09e00027800,0x970ae13ce8819,0x310620c4189e8,0x50620c44b897,0x3115402028855,0x8012e02800801,0x9b4e426d9689d,0x51d12e2744ed27,0x1d22e610694097,0x4108210420841,0x6808200020800,0x98034adc34098,0x2f113a8a59801a,0x13701acc44c098,0x12964a274a080f,0x9d13a2744f89d,0x9d13acc84e89f,0x1713e05819032,0x300600c018093,0x1d30600c0ba030,0x300600c018030,0x300600c018030,0x2040687a41a030,0x9706908c4b834,0x344e426c1a097,0x9712e25e96d2c,0x9b9d40c28f897,0x9712e25d9a89b,0x3506b4ac4b897,0x352ea0d41a835,0x3506a0d41a835,0x3506a0d41a9d4,0x9706e0d41a835,0x3712e25c1bb36,0x9d06e8141b9ea,0x9713a2741ba2b,0x9712e25c4b897,0x9d13a2744b897,0x1292705049c835,0x9f12ecc44ed2a,0x9fa60bd04e89f,0x32f29427c2309f,0x9f13a4f84e89d,0x17627e27c4fb32,0x9f13e90c9f9d5,0x580b01602c51c,0x58000160eb039,0x3380b00002c000,0x390720e4fa819,0x9723625c4b839,0x9d13a0e41c839,0x463ec1184bcfa,0x11c027580b39,0xa12e3a400839,0x9712ece84e897,0xc00600c1c8e7,0x1d72ee4d88309d,0x1360004d800136,0x1a3ec0684bc3e,0x9712e27522b3b,0x14b13a2744b939,0x1225003c9c00e,0x94813]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6_12 : List (List Nat) := [[w23,w118,w141,w182,w239,w281],[w118,w141,w182,w232,w303],[w85,w118,w141,w182,w239,w281,w303],[w85,w118,w141,w182,w239,w281],[w118,w141,w180,w182,w239,w281,w303],[w118,w141,w180,w182,w239,w281],[w56,w118,w141,w182,w239,w281,w303],[w56,w118,w141,w182,w239,w281],[w118,w141,w146,w182,w239,w281],[w118,w141,w182,w184,w239,w281],[w118,w141,w168,w182,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_12 : LevelN true n29_T 6 n29_d6_12 :=
  levelStep_fast (nl := 505) (nx := n29_x5) (hintWords 2048 5 [0x14c03253023000,0x33c0340000014c,0x14e29a25c0d046,0x2b12e03c07046,0x130241184982b,0x1782980c81909d,0x24612f0fca6046,0x9712e1184b89d,0x9713a2742309d,0x3a12e25d9e89d,0x1790740e81d03a,0x3a0747601d03a,0x14f29e53ca783a,0x3e0740e81d03a,0x9707a81c1f1f8,0x3e12e25c1eb3a,0x33f67c0f923898,0x33d12e25c4b897,0x98608261a0097,0x34312e25da1341,0xd513a4380b03f,0x98136260a8097,0x20a35d9f040,0xe41c806472344,0x461c426000000,0x2080118fd345,0x920c35c82002,0x10522e01002040,0x1d9080390058e9,0x40882260200e4,0x4049026c20040,0x3279d748179040,0xd720acfc6b905,0x8f13a4bc0b03f,0x98136260a0897,0x2f4499a0046,0x12600006423126,0x1a24c11893000,0x2b98841180d346,0xd24e11a59249,0x15102204049925,0x9b08c2600a14e,0x8f12e4bc4e846,0x9813026c4c126,0x14100027c4e341,0x1fa68e06800141,0x52e0204dc4c01a,0xd5ea4a420841,0x1380600c19a814,0x1da2f650408cee,0x4b3494aea21941,0x4ee1314844c2f5,0x9c13e26d9409b,0x431d02704fb42,0x1d000074000,0xe83b6065a40e8,0x4308610c4b8e9,0x24d13610c4b897,0x3493f611821843,0x100210ca9046,0x34a01646c4b80a,0x400810c728e2,0x97a60c1691897,0x17c11a2e04b897,0x8d11a774ee08d,0x6c11a00046800,0x34b0347ec0d06c,0x1389689384ba4b,0x97a4825c4b897,0x3506a25c4d89b,0x1127203e9200e,0xc212e050a1137,0x4611c000be88e,0x8e00023800019,0x8e11c7782308e,0x6d08c069a601a,0x9d498af12786d,0x2608c0344989d,0x14d02011893826,0x9808c54c09812,0x9d13a27423046,0x9d]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6 : List (List Nat) := (((n29_d6_0 ++ (n29_d6_1 ++ n29_d6_2)) ++ (n29_d6_3 ++ (n29_d6_4 ++ n29_d6_5))) ++ ((n29_d6_6 ++ (n29_d6_7 ++ n29_d6_8)) ++ ((n29_d6_9 ++ n29_d6_10) ++ (n29_d6_11 ++ n29_d6_12))))
theorem n29_l6 : LevelN true n29_T 6 n29_d6 := (LevelN_append (LevelN_append (LevelN_append n29_l6_0 (LevelN_append n29_l6_1 n29_l6_2)) (LevelN_append n29_l6_3 (LevelN_append n29_l6_4 n29_l6_5))) (LevelN_append (LevelN_append n29_l6_6 (LevelN_append n29_l6_7 n29_l6_8)) (LevelN_append (LevelN_append n29_l6_9 n29_l6_10) (LevelN_append n29_l6_11 n29_l6_12))))
def n29_x6 := toC16 n29_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len6 : 155 = n29_d6.length := by decide +kernel
def n29_d7_0 : List (List Nat) := [[w91,w141,w182,w239,w281],[w141,w182,w216,w239,w281],[w118,w141,w182,w228,w239,w281],[w70,w118,w141,w182,w239,w281],[w118,w141,w182,w239,w266,w281],[w118,w141,w182,w239,w294],[w75,w118,w141,w182,w239,w281],[w75,w118,w141,w182,w281],[w118,w141,w166,w182,w239,w281],[w118,w141,w182,w239,w277,w281],[w6,w118,w141,w182,w239,w281],[w48,w118,w141,w182,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l7_0 : LevelN true n29_T 7 n29_d7_0 :=
  levelStep_fast (nl := 155) (nx := n29_x6) (hintWords 1024 6 [0x550190640000000,0x64190641906419,0x64190641906419,0x681a0681906419,0x681a0681a0681a,0x681a0681a0681a,0x7c1587c9565541a,0x56d5a565f355df1,0x5781a5755c069f6,0x64190641a0655f,0x5881a7f16006819,0x7f41a585fb06963,0x5956400000001fe,0x80966801ff59e01,0x64190641906419,0x8156a5a56806419,0x68060180601806,0x195d5700601806,0x18000180601806,0x18000180601800,0x1806018195ac06,0x68060180601806,0x5b01a0681a0681a,0x681a0696c0201a,0x681a0681a0681a,0x68070681a0681a,0x826085c20a5b96d,0x5cd7225d7182d6f,0x2760c25d768420f,0x276115d57483a0d,0x8851795e177,0x2008064085e808,0x5b01a0000002008,0x25c460141a06806,0x25d7e860465f17b,0x5f44685e1627446,0x20080200827619,0x578080200806808,0x2008020080215f,0x20080200802008,0x696c0681a06808,0x681a0681a0681a,0x681a0681a0681a,0x600465fc460681a,0x6098186c4686846,0x4010040187983,0x5600040106801,0x4010040100401,0x10040100401,0x10040100001,0x4010658400401,0x681a0681a00401,0x681a0681a0681a,0x25c020698525c1a,0x681a0681a0681a,0x88c988889861897,0x5cc9862d8a62497,0x63e296358c86098,0x25c1a0281a8b190,0x2619425e2e2622d,0x661972609d8c630,0xc0300c9d26199,0x5840300c1a00c03,0xc0300c0300c03,0xc0300c0300c03,0x681a0681a06a35,0x681a0681a0681a,0x67a386719b88004,0x691a38f5a16823a,0x25c0200002905a5,0x8020080206402,0x25c0125c1a00000,0x25c9725da725c97,0x25c970241a06a43,0x2749725c9791097,0x68020080200802,0x8020096200802,0x8020080200802,0x8020080200802,0x681a0681a0681a,0x681a614970681a,0x681a0681a0681a,0x25daa25c9725c1a,0x6b9ad6b09725e46,0x25db025c9725e4a,0x6c80200a4c25c97,0x5850680200802,0x6d4976d0976cc97,0x802008026d897,0x9630080206802,0x8020080200802,0x681a0681a0681a,0x6e1b70681a0681a,0x340d0340d955b9,0x340d0000d5540d,0xd0000d06497,0x35640340d0340d,0x340d0340d0340d,0x68210340d0340d,0x25c97068216ec97,0x25c21118215b421,0x6382125c9708586,0x25c9794a470859b,0x25c970409725c0f,0x2749725c9795c97,0x25c9725c976f497,0x25e5a119be11897,0x389725c9770097,0x39560380e0380e,0x380e0380e5940e,0x38000380e0380e,0x380e038000380e,0x916e0900e0380e,0x25c24888980917f,0x91732601a091aa,0x6722a091c27041a,0x25dbd25e5392024,0x409725c9797898,0x26261715c496497,0x25c98988979780f,0x728982766498c98,0x1327498731cb,0x4c130641373413,0x68290000004c13,0x68295f44673dce,0x74097118112749d,0x755d411a6e749d1,0x49c326dd725dd6,0x55c1304c1304c13,0x4c1304d6604c13,0x4c1304c1304c13,0x118295bc2904c13,0x6e5ae0a59d64029,0x6ac9d0a58826c29,0x2749d7604671446,0x2749d7649d70c9b,0x41db2749b7689b,0x40100401004000,0x25ddc25c1a0c400,0x389725c1a0c497,0x25c9725c0d25c97,0x25c9725dde9e097,0x40100427a27497,0x59c100415804010,0x40100401004010,0xc4100401004010,0x624970c5800c570,0x679910c49725c31,0x25c9725dba6bc31,0x719bf25e7425c97,0x25c9725c97781d8,0x9f097]) n29_cfg n29_l6 n29_len6 rfl (by decide +kernel)
def n29_d7_1 : List (List Nat) := [[w118,w141,w182,w232,w239,w281],[w118,w141,w182,w239,w281,w303],[w10,w118,w141,w182,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l7_1 : LevelN true n29_T 7 n29_d7_1 :=
  levelStep_fast (nl := 155) (nx := n29_x6) (hintWords 1024 6 [0x564150541505415,0x54150556805415,0x150541500015,0x54150541505415,0x5dc390541505415,0x788970683960439,0x25c3925c9706839,0x2743925c970e62d,0x25c972749d0e592,0x25c977909778c97,0x25c9725e6225c97,0x2749d275c72749d,0x609725c1725c97,0x25c977949d25c97,0x58160581625c97,0x59690581656816,0x58160581605816,0x160581605816,0x58160001605816,0x26040608405e040,0x26c406c0971022e,0x684092c9d10193,0x79de60684065c98,0x25e752609870097,0x275da26c9b96c9d,0x75098728987a5e8,0x7949d25c977adea,0x609d2749d25c97,0x1725c1725c9d,0x1705c1705c17,0x25c977b09706843,0x7b49725c9706843,0x25c97a249725c97,0x5c170589725c15,0x5c1756c1705c17,0x5c1705c1705d6a,0x5c1705c1705c17,0x25c4360c435e443,0x26c4325c9710d94,0x25c976c49d10d95,0x26c9d25e7625c97,0x25c977849d26dc8,0x9d25c9725c97]) n29_cfg n29_l6 n29_len6 rfl (by decide +kernel)
def n29_d7 : List (List Nat) := (n29_d7_0 ++ n29_d7_1)
theorem n29_l7 : LevelN true n29_T 7 n29_d7 := (LevelN_append n29_l7_0 n29_l7_1)
def n29_x7 := toC16 n29_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len7 : 15 = n29_d7.length := by decide +kernel
def n29_d8_0 : List (List Nat) := [[w118,w141,w182,w239,w281]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l8_0 : LevelN true n29_T 8 n29_d8_0 :=
  levelStep_fast (nl := 15) (nx := n29_x7) (hintWords 512 7 [0x2a800000000000,0x2aa00,0x680000000000000,0x6ad1580d55c3556,0x5a43559b386ab75a,0x5b2d75fb6d76b96a,0x2e362b0d82dd5e]) n29_cfg n29_l7 n29_len7 rfl (by decide +kernel)
def n29_d8 : List (List Nat) := n29_d8_0
theorem n29_l8 : LevelN true n29_T 8 n29_d8 := n29_l8_0
def n29_x8 := toC16 n29_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len8 : 1 = n29_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 9 :=
  lowSearch n29_B n29_l8 (by decide +kernel)

def n56_T : Nat := 0x557f5f3f5f7f5f30
def n56_R : List Nat := [0,1,2,3,4,5]
def n56_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,0,4),(3,0,8),(4,0,16),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0xaaaaaaaaaaaaaaaa,9,[1,2,3,4,5],false) :=
  mkSlice (w := 1) n56_B n29_B n29_L (by decide +kernel)
def n56_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,9,[1,2,3,4,5],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n56_s0
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,0,4)]),(0,[(2,0,4)]),(0,[(1,1,4)]),(0,[(3,1,4)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,0,4)]),(0,[(3,0,4)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,1,4)]),(0,[(2,1,4)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(0,2,4)]),(0,[(3,2,4)]),(0,[(0,3,4)]),(0,[(3,3,4)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[4,5,8,9,11,12,14,16,19,21,22,25,27,32,34,35],[0,1,2,3,6,13,15,23,29,31,38,39,45,55,57,59])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [16,32,0x100,0x200,0x800,0x1000,0x4000,0x10000,0x80000,0x200000,0x400000,0x2000000,0x8000000,0x100000000,0x400000000,0x800000000]
def n56_QM : List Nat := [1,2,4,8,64,0x2000,0x8000,0x800000,0x20000000,0x80000000,0x4000000000,0x8000000000,0x200000000000,0x80000000000000,0x200000000000000,0x800000000000000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 41 41 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d9_0 : List (List Nat) := [[w118,w141,w182,w239,w281,w307]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l9_0 : LevelN true n56_T 9 n56_d9_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0,0,0x8240f041000000,0x5955134841030d1,0x71b699606185157,0x2088871e181f79d,0x30b2e528a909263,0xa0e38d36798c]) n56_cfg (LevelN_nil true n56_T 8) rfl rfl (by decide +kernel)
def n56_d9 : List (List Nat) := n56_d9_0
theorem n56_l9 : LevelN true n56_T 9 n56_d9 := n56_l9_0
def n56_x9 := toC16 n56_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len9 : 1 = n56_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 10 :=
  lowSearch n56_B n56_l9 (by decide +kernel)


def raw : Nat := 6160747541055889200
def wit : Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.not, [7]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 8]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [16, 15]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n56_T) (V := 12) (p0 := 4) (p1 := 6) (p2 := 14) (p3 := 15)
    (by decide +kernel) (by decide +kernel) n56_B n56_L h hlt

end PEqualNP.Outside.V_meta_127142__k12

theorem PEqualNP.Outside.V_meta_127142__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6160747541055889200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6160747541055889200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127142__k12.upper, PEqualNP.Outside.V_meta_127142__k12.lower⟩
