import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130032__k12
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18374966859414961920
def w4 : Nat := 6124988953138320640
def w5 : Nat := 13889313184910721216
def w6 : Nat := 17216961135462248174
def w7 : Nat := 18398892232440938240
def w8 : Nat := 18446462603027742720
def w9 : Nat := 6148820867675914240
def w10 : Nat := 18374403900871474942
def w11 : Nat := 1157442765409226768
def w12 : Nat := 18085043209519168250
def w13 : Nat := 5787213827046133840
def w14 : Nat := 71776119077928960
def w15 : Nat := 14699973487531969536
def w16 : Nat := 6872211557990727680
def w17 : Nat := 11574427654092267680
def w18 : Nat := 3674993371882992384
def w19 : Nat := 13522676909374845696
def w20 : Nat := 17723336826295808240
def w21 : Nat := 17216698429492559872
def w22 : Nat := 795460421947099914
def w23 : Nat := 18441733603515577088
def w24 : Nat := 14766965554206919918
def w25 : Nat := 17216923606038006988
def w26 : Nat := 18422817605466914560
def w27 : Nat := 6144317044709195724
def w28 : Nat := 15987159432502824140
def w29 : Nat := 18432388630850633676
def w30 : Nat := 1229764173535182848
def w31 : Nat := 3679778446488187648
def w32 : Nat := 723401728380766730
def w33 : Nat := 18229723555195321596
def w34 : Nat := 12297641735351828480
def w35 : Nat := 17510262536618963712
def w36 : Nat := 13522827173100698538
def w37 : Nat := 9847833801217706154
def w38 : Nat := 17361654726817545468
def w39 : Nat := 18374742559042843392
def w40 : Nat := 18374123533996261376
def w41 : Nat := 17433980550169882864
def w42 : Nat := 2459565876494606882
def w43 : Nat := 8594125124872206148
def w44 : Nat := 14902075604643794638
def w45 : Nat := 17723071912712929280
def w46 : Nat := 18446727516610621680
def w47 : Nat := 1083695196212432650
def w48 : Nat := 18422818335611355050
def w49 : Nat := 18422537230001766400
def w50 : Nat := 18441902704967994572
def w51 : Nat := 47851476196393130
def w52 : Nat := 18441958780061024204
def w53 : Nat := 1225035174023017216
def w54 : Nat := 3684563521093382912
def w55 : Nat := 15982430432990658508
def w56 : Nat := 1083695153262759680
def w57 : Nat := 18229445395933298688
def w58 : Nat := 18432107379212156928
def w59 : Nat := 6148909172203540560
def w60 : Nat := 23925373025976320
def w61 : Nat := 11574515958619894000
def w62 : Nat := 17363048856022282480
def w63 : Nat := 18442240478376099840
def w64 : Nat := 1085086035472220160
def w65 : Nat := 6144129543616877892
def w66 : Nat := 18432332555757604044
def w67 : Nat := 1085099281151364108
def w68 : Nat := 18446687779573189836
def w69 : Nat := 18432163454305186560
def w70 : Nat := 14974412466062085324
def w71 : Nat := 17216886076613765802
def w72 : Nat := 17723341241522189556
def w73 : Nat := 6148895926524396612
def w74 : Nat := 11574445314997792944
def w75 : Nat := 18442521884633399280
def w76 : Nat := 723407225938906890
def w77 : Nat := 11574515615022510240
def w78 : Nat := 12297922840961417130
def w79 : Nat := 18413248040372076424
def w80 : Nat := 8574984534393648896
def w81 : Nat := 868082074056920076
def w82 : Nat := 225176545447116
def w83 : Nat := 1012762419733073422
def w84 : Nat := 15986934255957377024
def w85 : Nat := 17651002172490708212
def w86 : Nat := 18394107449893519172
def w87 : Nat := 13474975696904305408
def w88 : Nat := 4919131752989213764
def w89 : Nat := 361695345157406720
def w90 : Nat := 1080880403494997760
def w91 : Nat := 17207390840222969548
def w92 : Nat := 12249977906276641280
def w93 : Nat := 3684563667122271010
def w94 : Nat := 280375465148160
def w95 : Nat := 14719114078010526788
def w96 : Nat := 18398611856975790080
def w97 : Nat := 15982393049595305420
def w98 : Nat := 17721934948970067440
def w99 : Nat := 4919281870686178508
def w100 : Nat := 6125175870115086080
def w101 : Nat := 1085097073538173450
def w102 : Nat := 6076574518398440532
def w103 : Nat := 14757170082422194176
def w104 : Nat := 3689292520605548544
def w105 : Nat := 217017207094444032
def w106 : Nat := 12587190073825341102
def w107 : Nat := 18378344610675883788
def w108 : Nat := 17197820544983690922
def w109 : Nat := 18226345803934399728
def w110 : Nat := 18374686483949813760
def w111 : Nat := 12288259087233755784
def w112 : Nat := 12316969972951591662
def w113 : Nat := 17577817561837401072
def w114 : Nat := 18229710309516177648
def w115 : Nat := 18432387754677305088
def w116 : Nat := 3675217672255110912
def w117 : Nat := 12297791853048793224
def w118 : Nat := 12297904441321516782
def w119 : Nat := 12297679264776069666
def w120 : Nat := 18374967735588290508
def w121 : Nat := 6147507294877799760
def w122 : Nat := 3688504376926679856
def w123 : Nat := 12297818344407081120
def w124 : Nat := 12659524727630441130
def w125 : Nat := 18422724877122972330
def w126 : Nat := 57646071807790284
def w127 : Nat := 18442505391958978800
def w128 : Nat := 12297828652328593920
def w129 : Nat := 6148914326164296960
def w130 : Nat := 14757394382794312704
def w131 : Nat := 3689348595698578176
def w132 : Nat := 1085102528146640640
def w133 : Nat := 12297642465496268970
def w134 : Nat := 17361657973812822000
def w135 : Nat := 9838263505978427528
def w136 : Nat := 18446650250148948650
def w137 : Nat := 187647121205930
def w138 : Nat := 57421771435671756
def w139 : Nat := 18446742978492890880
def w140 : Nat := 10304393179985645312
def w141 : Nat := 8102099357864587376
def w142 : Nat := 9259542123273814144
def w143 : Nat := 18446639212082995360
def w144 : Nat := 17361376567555522560
def w145 : Nat := 13527556026583976072
def w146 : Nat := 17072280789786094828
def w147 : Nat := 15914838024376868060
def w148 : Nat := 3689330050029789730
def w149 : Nat := 14757432788391882478
def w150 : Nat := 17361588498421825728
def w151 : Nat := 18229670572478745804
def w152 : Nat := 17578605705516269760
def w153 : Nat := 13527593556008217258
def w154 : Nat := 17361623820232876256
def w155 : Nat := 18216212550151634124
def w156 : Nat := 18446740556131335372
def w157 : Nat := 1152654100211371212
def w158 : Nat := 17524614461899665408
def w159 : Nat := 230528005979701248
def w160 : Nat := 6148908828606156800
def w161 : Nat := 18446726485818470400
def w162 : Nat := 3689345297163694080
def w163 : Nat := 14987923264947342540
def w164 : Nat := 18446612720724707464
def w165 : Nat := 8608349214746279936
def w166 : Nat := 18446725308997431022
def w167 : Nat := 262705969688302
def w168 : Nat := 18446500132451983906
def w169 : Nat := 18446537661876225092
def w170 : Nat := 13527405908887011328
def w171 : Nat := 18446550907555369040
def w172 : Nat := 18446674533894045888
def w173 : Nat := 3746713415867891712
def w174 : Nat := 11719107999768421026
def w175 : Nat := 18446463479201071308
def w176 : Nat := 17578393774649966592
def w177 : Nat := 264913582878960
def w178 : Nat := 37529424241186
def w179 : Nat := 17294086455919964160
def w180 : Nat := 52982716575792
def w181 : Nat := 9838301035402668714
def w182 : Nat := 922126094231669964
def w183 : Nat := 1152640029898506240
def w184 : Nat := 12320347724212513530
def w185 : Nat := 11577242446809702570
def w186 : Nat := 12321754755499010730
def w187 : Nat := 3472328296227680304
def w188 : Nat := 67555025218437360
def w189 : Nat := 18420003542893920160
def w190 : Nat := 3472469583471882416
def w191 : Nat := 3472480621537835706
def w192 : Nat := 15046738289414422720
def w193 : Nat := 15408433634571829440
def w194 : Nat := 3038287259199220266
def w195 : Nat := 18429010879589711808
def w196 : Nat := 12259548201515919906
def w197 : Nat := 2459715994191571626
def w198 : Nat := 12258985242972432928
def w199 : Nat := 2315037856128608938
def w200 : Nat := 18442520853841248000
def w201 : Nat := 17361640450346250240
def w202 : Nat := 281251638476748
def w203 : Nat := 15046755950319947984
def w204 : Nat := 12731870419501494448
def w205 : Nat := 6845575888801652480
def w206 : Nat := 14468034567615334600
def w207 : Nat := 3617008641903833650
def w208 : Nat := 14178673876263027908
def w209 : Nat := 18446473641093696010
def w210 : Nat := 6196671613727866880
def w211 : Nat := 17339123139398922400
def w212 : Nat := 17316604797659443280
def w213 : Nat := 9857404096456984780
def w214 : Nat := 11596945995831746800
def w215 : Nat := 17361553176610775200
def w216 : Nat := 14757245141270676548
def w217 : Nat := 17361464872083148880
def w218 : Nat := 9838338564826909900
def w219 : Nat := 16927600444109941482
def w220 : Nat := 4539697694678990592
def w221 : Nat := 14974187289516638208
def w222 : Nat := 18388477864458649392
def w223 : Nat := 18446515585744318512
def w224 : Nat := 17348130476094714048
def w225 : Nat := 17307597460963651632
def w226 : Nat := 3472540227093983472
def w227 : Nat := 17361429550272098352
def w228 : Nat := 12295014589755599520
def w229 : Nat := 14754017507706719424
def w230 : Nat := 281406257299440
def w231 : Nat := 14973571339666640844
def w232 : Nat := 13892690936171643084
def w233 : Nat := 17365598692207165440
def w234 : Nat := 1081144286285725440
def w235 : Nat := 14757382013288497344
def w236 : Nat := 3689345503322124336
def w237 : Nat := 11574438692158220970
def w238 : Nat := 13889326430589865164
def w239 : Nat := 14757451334060670924
def w240 : Nat := 14757170958595522764
def w241 : Nat := 17294087486712115440
def w242 : Nat := 275951648832250
def w243 : Nat := 18374910784321932288
def w244 : Nat := 18446686903399861248
def w245 : Nat := 71776995251257548
def w246 : Nat := 4543075445939912460
def w247 : Nat := 14771525306237779968
def w248 : Nat := 12249978636421081770
def w249 : Nat := 15914838024949530366
def w250 : Nat := 17361641481306831610
def w251 : Nat := 18422818335600213760
def w252 : Nat := 6148914329027608320
def w253 : Nat := 14757395255531667456
def w254 : Nat := 1084258154755919628
def w255 : Nat := 2459565878785256106
def w256 : Nat := 12297829379609722880
def w257 : Nat := 9838263503687778304
def w258 : Nat := 3399706646273765294
def w259 : Nat := 18446744069414584320
def w260 : Nat := 5787213829909445370
def w261 : Nat := 6148820870539182080
def w262 : Nat := 10127624195040084996
def w263 : Nat := 1083695196211777280
def w264 : Nat := 18446743708637331200
def w265 : Nat := 23925373037117440
def w266 : Nat := 18398892232452079360
def w267 : Nat := 12321754752646840320
def w268 : Nat := 11574427651397386240
def w269 : Nat := 14974134298209996748
def w270 : Nat := 18432388630837264128
def w271 : Nat := 18442521884617670400
def w272 : Nat := 18422818700672433920
def w273 : Nat := 18413248040363163392
def w274 : Nat := 8608480058920664832
def w275 : Nat := 18420003542883434240
def w276 : Nat := 10127624195174829068
def w277 : Nat := 6510615558121782010
def w278 : Nat := 1084821113299275532
def w279 : Nat := 12297829382473034240
def w280 : Nat := 14757394966909864960
def w281 : Nat := 3689348741727466240
def w282 : Nat := 17361641137541017600
def w283 : Nat := 1085102571096313600
def w284 : Nat := 15982393050165739468
def w285 : Nat := 6144129546477961164
def w286 : Nat := 18441958923226600772
def w287 : Nat := 17709549861013353924
def w288 : Nat := 6144130127732430284
def w289 : Nat := 6147507297740455920
def w290 : Nat := 18422818332748043520
def w291 : Nat := 13522827170807821056
def w292 : Nat := 12658122847609163520
def w293 : Nat := 2863311530
def w294 : Nat := 2459566460610159274
def w295 : Nat := 18446650250148904960
def w296 : Nat := 14757320200119123968
def w297 : Nat := 3689330050029780992
def w298 : Nat := 1085097073538170880
def w299 : Nat := 71776849222369280
def w300 : Nat := 18085042135777344000
def w301 : Nat := 1083695883407200170
def w302 : Nat := 23925377315372800
def w303 : Nat := 18422818331321958400
def w304 : Nat := 6148820870539225770
def w305 : Nat := 723401731075648170
def w306 : Nat := 17361641477096079360
def w307 : Nat := 12297829744681943040
def w308 : Nat := 18446743562608443136
def w309 : Nat := 33495522245279744
def w310 : Nat := 18394107449902432204
def w311 : Nat := 4919131755279862988
def w312 : Nat := 18446743665687658240
def w313 : Nat := 26740122804224000
def w314 : Nat := 6872316014290272000
def w315 : Nat := 18397485201164926960
def w316 : Nat := 5787213829741015280
def w317 : Nat := 6124988955990490880
def w318 : Nat := 12297828649465282560
def w319 : Nat := 18441958926087684044
def w320 : Nat := 18446518824149660416
def w321 : Nat := 14761955157029617664
def w322 : Nat := 3684563667120042752
def w323 : Nat := 18445336677350178800
def w324 : Nat := 18446479138651836160
def w325 : Nat := 17362783942440058880
def w326 : Nat := 6869413303592881920
def w327 : Nat := 47851476185251840
def w328 : Nat := 723402415575534250
def w329 : Nat := 4557430887737720832
def w330 : Nat := 17362484875276578816
def w331 : Nat := 18446742974197923840
def w332 : Nat := 3689349690056245248
def w333 : Nat := 8608480565726806016
def w334 : Nat := 4919131755852525294
def w335 : Nat := 3327647950551526958
def w336 : Nat := 13527612317570695168
def w337 : Nat := 6872316418017198080
def w338 : Nat := 18445336677350834170
def w339 : Nat := 70369817935872250
def w340 : Nat := 4551519824092217130
def w341 : Nat := 3684563670553788330
def w342 : Nat := 4289396650
def w343 : Nat := 18446743708637265920
def w344 : Nat := 23925377315307520
def w345 : Nat := 14757320200119158920
def w346 : Nat := 9838263506551089834
def w347 : Nat := 6148909175066849520
def w348 : Nat := 15046755950858924272
def w349 : Nat := 18384537154652012288
def w350 : Nat := 18085043209350738160
def w351 : Nat := 15914838024915844348
def w352 : Nat := 18422537229990625280
def w353 : Nat := 281105609588480
def w354 : Nat := 9982943851654580874
def w355 : Nat := 6148895929387699404
def w356 : Nat := 12252792698994076170
def w357 : Nat := 12297652773417781770
def w358 : Nat := 12297828653760249600
def w359 : Nat := 6148914689804861440
def w360 : Nat := 6148915419949301760
def w361 : Nat := 1085103623110656000
def w362 : Nat := 1085102592318504960
def w363 : Nat := 17216961131453612032
def w364 : Nat := 15987178193492639744
def w365 : Nat := 3689348813882916864
def w366 : Nat := 18085043205308416000
def w367 : Nat := 4210752250
def w368 : Nat := 71777214277877760
def w369 : Nat := 18398892593229332480
def w370 : Nat := 17216961134889585868
def w371 : Nat := 2459565875921944576
def w372 : Nat := 18398892597507587840
def w373 : Nat := 14974415773995368448
def w374 : Nat := 18432388626559008768
def w375 : Nat := 17216961134316923562
def w376 : Nat := 13527612320434006698
def w377 : Nat := 18379189044211875840

def s0_T : Nat := 15625477333024561368
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16,128]
def s0_QM : List Nat := [2,4,32]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 17285079119224172512
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(6148914691236517205,3,[2,1,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[5,6,8,9],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [32,64,256,512]
def s1_QM : List Nat := [1,2,8,16]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 8391460049216894068
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,16,32,64]
def s2_QM : List Nat := [1,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 4 2 4 85 255 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 15096296302146802048
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(18374966859414961920,3,[2,1,0],true),(17361641481138401520,3,[0,1,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[7,8,14],[0,3,5,6,9,10])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [128,256,16384]
def s3_QM : List Nat := [1,8,32,64,512,1024]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 2 2 63 3 6 64 4161 262143 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,3,1]]
def s3_d_3 : List (List Nat) := [[w4,w0,w1,w2],[w0,w5,w1,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 4 [12816]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 18326552424675081812
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,4,9],[0,1,3,8])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,16,512]
def s4_QM : List Nat := [1,2,8,256]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 15 3 4 16 273 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 17834526657667463040
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[7,13,14],[1,3,5,6,11])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [128,8192,16384]
def s5_QM : List Nat := [2,8,32,64,2048]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 17618350576968463488
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[7,10,12,13,14],[2,3,5,6,8,9,11])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [128,1024,4096,8192,16384]
def s6_QM : List Nat := [4,8,32,64,256,512,2048]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 127 5 7 128 270549121 34359738367 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 18163294447063858192
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[4,10,12,13,14],[0,5,6,8,9])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [16,1024,4096,8192,16384]
def s7_QM : List Nat := [1,32,64,256,512]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 5 5 32 1082401 33554431 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 8598628793220101972
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,4,8,9,13],[0,1,3,5,11])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,16,256,512,8192]
def s8_QM : List Nat := [1,2,8,32,2048]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 5 5 32 1082401 33554431 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 15564677810327967744
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[11,12,14],[3,6,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2048,4096,16384]
def s9_QM : List Nat := [8,64,256,512,1024,8192]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 63 3 6 64 4161 262143 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 18326272856663785488
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,5,[0,3,4,2],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (6148914691236517205,4,[3,1,2,4],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (23925738098196565,3,[1,4,2],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (1085086035472220160,3,[0,3,1],false) := mkSlice (w := 16) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (3689292520605548544,3,[0,3,2],false) := mkSlice (w := 16) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,5,[0,3,4,2],false),(6148914691236517205,4,[3,1,2,4],false),(23925738098196565,3,[1,4,2],false),(17361641481138401520,4,[4,3,1,0],true),(1085102592571150095,4,[0,3,1,4],false),(1085086035472220160,3,[0,3,1],false),(3689292520605548544,3,[0,3,2],false)]
set_option maxRecDepth 16384 in
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_6
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,3)]),(0,[(1,0,3)]),(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[4,18,20,22,25,26,28,29,31],[0,5,6,9,10,12,16,17,23,24])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,262144,1048576,4194304,33554432,67108864,268435456,536870912,2147483648]
def s10_QM : List Nat := [1,32,64,512,1024,4096,65536,131072,8388608,16777216]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 9 9 1023 9 10 1024 (ofL [1127000493261825,1049601]) (ofL [1152921504606846975,1073741823]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[2,3,5,4,6,9,0,1,10,11,7,12,8,13]]
def s10_d_3 : List (List Nat) := [[w6,w2,w7,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w9,w6,w2,w3,w8],[w0,w6,w10,w3,w8],[w11,w0,w6,w3,w8],[w0,w1,w2,w7,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 1) (nx := s10_x_3) (decHints s10_P 4 [22373]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 4 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w0,w6,w2,w3,w8],[w0,w1,w12,w3,w8],[w13,w0,w1,w3,w8],[w9,w0,w1,w2,w3,w8],[w14,w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 4) (nx := s10_x_4) (decHints s10_P 32 [1378402306844987648,5984053625453945458,10]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 5 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 5) (nx := s10_x_5) (decHints s10_P 34 [3544777213071066368,4774451448614949297,45292338]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 15384531076412134784
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[7,8,10,14,15],[3,5,6,9])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [128,256,1024,16384,32768]
def s11_QM : List Nat := [8,32,64,512]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 15 5 4 16 69905 1048575 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 6633903476450548752
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (18374966859414961920,3,[0,2,1],false) := mkSlice (w := 8) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false),(18374966859414961920,3,[0,2,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,11,14],[0,3,5,6,9,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,2048,16384]
def s12_QM : List Nat := [1,8,32,64,512,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 63 3 6 64 4161 262143 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,3,1]]
def s12_d_3 : List (List Nat) := [[w13,w1,w2,w3],[w0,w15,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 4 [12816]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 3819110759015658752
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[8,10,13],[0,5,9,11,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [256,1024,8192]
def s13_QM : List Nat := [1,32,512,2048,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 63 3 6 64 4161 262143 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 16092346634760060928
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,5,[2,1,3,4],false) := mkSlice (w := 1) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (18446462603027742720,5,[3,2,1,0],true) := mkSlice (w := 16) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (18374966859414961920,4,[0,2,1,4],false) := mkSlice (w := 8) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (71777214294589695,4,[1,0,2,4],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,5,[2,1,3,4],false),(18446462603027742720,5,[3,2,1,0],true),(14757395258967641292,5,[0,2,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(18374966859414961920,4,[0,2,1,4],false),(71777214294589695,4,[1,0,2,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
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
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,3)]),(2,[(0,0,1)]),(3,[]),(4,[(0,0,1)]),(2,[]),(5,[]),(4,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[15,16,17,20,22,26,27],[1,4,7,11,13,14,18,19,21])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [32768,65536,131072,1048576,4194304,67108864,134217728]
def s14_QM : List Nat := [2,16,128,2048,8192,16384,262144,524288,2097152]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 9 9 511 7 9 512 18049651735527937 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[5,0,3,6,2,7,1,9,8,4]]
def s14_d_4 : List (List Nat) := [[w16,w17,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 1 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w17,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 1) (nx := s14_x_4) (decHints s14_P 12 [42409650320913]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 1 = s14_d_5.length := rfl
def s14_d_6 : List (List Nat) := [[w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 1) (nx := s14_x_5) (decHints s14_P 20 [9462691602969858528,87372418]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 16091607007031779152
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[4,6,8,9,10,12],[0,2,5,7,13])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [16,64,256,512,1024,4096]
def s15_QM : List Nat := [1,4,32,128,8192]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 31 6 5 32 34636833 1073741823 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 5998886239397237568
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (18374966859414961920,3,[2,0,1],true) := mkSlice (w := 8) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[2,0,1],true)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[6,9,12],[1,2,4,7,11,13])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,512,4096]
def s16_QM : List Nat := [2,4,16,128,2048,8192]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 2 2 63 3 6 64 4161 262143 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,2,1,3]]
def s16_d_3 : List (List Nat) := [[w13,w1,w2,w3],[w18,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 2 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 2) (nx := s16_x_3) (decHints s16_P 4 [12816]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 17718290136642618112
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,8,12),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (71776119077928960,3,[0,2,1],false) := mkSlice (w := 16) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (1085102592571150095,5,[0,1,4,3],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (1080880403494997760,3,[4,0,1],true) := mkSlice (w := 8) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(3689292520605548544,3,[0,2,3],false),(71776119077928960,3,[0,2,1],false),(361700864190383365,3,[1,4,3],false),(1085102592571150095,5,[0,1,4,3],false),(1080880403494997760,3,[4,0,1],true)]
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
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(3,[(3,0,2)]),(3,[(3,1,3)]),(3,[(1,1,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[8,9,18,21,22,23,24,26,28,29,31],[0,1,2,5,6,7,10,11,12,13,15,16,17,19,20,25,27])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [256,512,262144,2097152,4194304,8388608,16777216,67108864,268435456,536870912,2147483648]
def s17_QM : List Nat := [1,2,4,32,64,128,1024,2048,4096,8192,32768,65536,131072,524288,1048576,33554432,134217728]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 8 8 131071 11 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,127]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,4,1,2,3,5,7,16,19,10,6,9,11,13,14,17],[18,28,8,15,20,21,42,50,91,12,23,26,31,51,77,22],[29,30,35,36,38,39,40,41,45,48,49,63,64,76,87,89],[90,27,32,33,34,37,54,55,56,65,68,75,78,79,88,92],[94,101,133,134,24,25,43,46,47,52,53,58,66,69,70,71],[72,73,74,80,81,82,83,84,86,93,95,97,98,100,105,124],[44,57,59,60,61,62,67,85,96,99,102,103,104,106,107,108],[110,111,112,113,114,115,117,118,119,120,121,122,128,131,135,139],[140,141,144,147,151,152,153,171,109,116,123,125,126,127,129,130],[132,136,137,138,142,143,145,146,148,149,150,154,155,156,157,158],[159,160,161,162,163,164,165,166,167,168,169,170,172,173,174,175],[176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191],[192]]
def s17_d_3 : List (List Nat) := [[w19,w6,w2,w8],[w18,w6,w20,w8],[w18,w9,w21,w2],[w22,w18,w6,w8],[w0,w2,w23,w8],[w24,w20,w3,w8],[w25,w20,w3,w8],[w1,w20,w26,w8],[w27,w25,w2,w8],[w19,w25,w2,w8],[w28,w20,w29,w8],[w30,w18,w20,w8],[w31,w20,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 13 = s17_d_3.length := rfl
def s17_d_4_0 : List (List Nat) := [[w18,w6,w2,w12,w8],[w32,w6,w33,w3,w8],[w32,w18,w6,w2,w8],[w18,w34,w6,w2,w8],[w1,w6,w20,w3,w8],[w18,w9,w6,w2,w8],[w9,w1,w21,w2,w3],[w0,w6,w2,w35,w8],[w18,w0,w6,w2,w8],[w18,w36,w6,w2,w8],[w18,w37,w6,w2,w8],[w18,w0,w24,w2,w8],[w18,w0,w21,w2,w8],[w30,w18,w0,w2,w8],[w0,w6,w38,w3,w8],[w0,w6,w2,w39,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_0 : LevelN true s17_T 4 s17_d_4_0 := levelStep_fast (nl := 13) (nx := s17_x_3) (decHints s17_P 8 [2791778554678139]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_1 : List (List Nat) := [[w0,w1,w2,w40,w3],[w0,w1,w41,w3,w8],[w42,w1,w20,w3,w8],[w18,w43,w0,w2,w8],[w0,w1,w20,w3,w8],[w18,w0,w44,w2,w8],[w0,w1,w45,w3,w46],[w32,w0,w33,w29,w8],[w47,w34,w1,w3,w8],[w1,w20,w3,w48,w8],[w47,w9,w1,w3,w8],[w9,w1,w2,w3,w49],[w47,w18,w0,w1,w8],[w0,w2,w3,w50,w8],[w9,w24,w2,w3,w8],[w51,w1,w20,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_1 : LevelN true s17_T 4 s17_d_4_1 := levelStep_fast (nl := 13) (nx := s17_x_3) (decHints s17_P 2 [11051]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_2 : List (List Nat) := [[w0,w25,w2,w29,w8],[w18,w0,w25,w2,w8],[w9,w25,w2,w3,w8],[w0,w25,w2,w52,w8],[w53,w0,w25,w2,w8],[w9,w1,w2,w26,w8],[w54,w0,w1,w2,w8],[w0,w1,w55,w2,w8],[w34,w1,w20,w3,w8],[w9,w34,w1,w20,w3],[w9,w34,w1,w2,w29],[w18,w9,w34,w1,w2],[w27,w0,w1,w2,w8],[w0,w19,w1,w2,w8],[w34,w25,w2,w29,w8],[w18,w34,w25,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_2 : LevelN true s17_T 4 s17_d_4_2 := levelStep_fast (nl := 13) (nx := s17_x_3) (decHints s17_P 7 [1327641151638331]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_3 : List (List Nat) := [[w34,w1,w2,w52,w8],[w34,w25,w2,w52,w8],[w53,w34,w25,w2,w8],[w56,w34,w1,w3,w8],[w54,w34,w1,w2,w8],[w56,w34,w1,w26,w8],[w34,w1,w55,w2,w8],[w9,w1,w20,w3,w8],[w34,w2,w33,w29,w8],[w34,w1,w2,w57,w3],[w34,w1,w2,w3,w58],[w27,w34,w1,w2,w8],[w34,w1,w2,w58,w29],[w34,w19,w1,w2,w8],[w0,w28,w2,w29,w8],[w59,w1,w20,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_3 : LevelN true s17_T 4 s17_d_4_3 := levelStep_fast (nl := 13) (nx := s17_x_3) (decHints s17_P 7 [20173685943]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_4 : List (List Nat) := [[w0,w1,w20,w29,w8],[w18,w0,w1,w20,w8],[w1,w28,w20,w3,w8],[w9,w28,w2,w29,w8],[w9,w1,w41,w3,w8],[w30,w1,w20,w3,w8],[w30,w18,w9,w2,w8],[w1,w20,w3,w7,w8],[w60,w1,w20,w3,w8],[w9,w1,w20,w29,w8],[w18,w9,w1,w20,w8],[w9,w61,w1,w29,w8],[w18,w9,w61,w1,w8],[w31,w9,w2,w3,w8],[w9,w1,w62,w3,w8],[w9,w2,w33,w29,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_4 : LevelN true s17_T 4 s17_d_4_4 := levelStep_fast (nl := 13) (nx := s17_x_3) (decHints s17_P 10 [11206567450262592267]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_5 : List (List Nat) := [[w9,w1,w2,w3,w63],[w64,w0,w33,w29,w8],[w18,w65,w0,w2,w8],[w0,w2,w66,w29,w8],[w67,w0,w2,w29,w8],[w0,w2,w58,w29,w68],[w0,w2,w38,w29,w8],[w0,w38,w29,w8],[w0,w2,w69,w29,w8],[w0,w2,w69,w8],[w0,w70,w2,w29,w8],[w22,w0,w1,w3,w8],[w22,w18,w0,w1,w8],[w18,w0,w71,w2,w8],[w0,w1,w72,w3,w8],[w73,w1,w72,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_5 : LevelN true s17_T 4 s17_d_4_5 := levelStep_fast (nl := 13) (nx := s17_x_3) (decHints s17_P 3 [111328]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_6 : List (List Nat) := [[w73,w74,w1,w3,w8],[w0,w2,w66,w75,w8],[w76,w0,w1,w3,w8],[w77,w78,w1,w3,w8],[w76,w78,w1,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_6 : LevelN true s17_T 4 s17_d_4_6 := levelStep_fast (nl := 13) (nx := s17_x_3) (decHints s17_P 0 []) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4 : List (List Nat) := ((s17_d_4_0 ++ (s17_d_4_1 ++ s17_d_4_2)) ++ ((s17_d_4_3 ++ s17_d_4_4) ++ (s17_d_4_5 ++ s17_d_4_6)))
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := (LevelN_append (LevelN_append s17_l_4_0 (LevelN_append s17_l_4_1 s17_l_4_2)) (LevelN_append (LevelN_append s17_l_4_3 s17_l_4_4) (LevelN_append s17_l_4_5 s17_l_4_6)))
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 101 = s17_d_4.length := by decide +kernel
def s17_d_5_0 : List (List Nat) := [[w0,w1,w2,w79,w8],[w80,w0,w1,w2,w8],[w1,w6,w2,w12,w3,w8],[w32,w1,w6,w2,w3,w8],[w34,w1,w6,w2,w3,w8],[w9,w1,w6,w2,w3,w8],[w0,w6,w2,w33,w3,w8],[w81,w0,w6,w2,w3,w8],[w0,w15,w6,w2,w3,w8],[w0,w1,w6,w2,w29,w8],[w18,w0,w1,w6,w2,w8],[w18,w0,w6,w2,w3,w8],[w18,w0,w6,w2,w8],[w0,w6,w2,w3,w8,w68],[w82,w0,w6,w2,w3,w8],[w0,w1,w2,w10,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_0 : LevelN true s17_T 5 s17_d_5_0 := levelStep_fast (nl := 101) (nx := s17_x_4) (decHints s17_P 42 [1948100716337837024,1186570136844418736,3106243150307767473,2550846780058523]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_1 : List (List Nat) := [[w83,w0,w1,w2,w3,w8],[w0,w1,w21,w2,w3,w8],[w30,w0,w1,w2,w3,w8],[w0,w1,w6,w2,w3,w8],[w0,w1,w84,w2,w3,w8],[w42,w9,w1,w2,w3,w8],[w42,w0,w1,w2,w29,w8],[w42,w18,w0,w1,w2,w8],[w0,w1,w2,w85,w3,w8],[w0,w1,w85,w3,w8],[w0,w1,w2,w86,w8],[w0,w87,w1,w2,w8],[w88,w0,w2,w33,w3,w8],[w18,w88,w0,w2,w3,w8],[w18,w88,w0,w2,w8],[w9,w1,w2,w12,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_1 : LevelN true s17_T 5 s17_d_5_1 := levelStep_fast (nl := 101) (nx := s17_x_4) (decHints s17_P 33 [552616808131802032,4890928849461735619,57441010085137]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_2 : List (List Nat) := [[w0,w1,w2,w12,w29,w8],[w18,w0,w1,w2,w12,w8],[w89,w0,w1,w2,w3,w8],[w0,w1,w44,w2,w3,w8],[w0,w1,w2,w45,w3,w8],[w32,w9,w1,w2,w3,w8],[w32,w0,w1,w33,w3,w8],[w32,w0,w1,w2,w29,w8],[w32,w18,w0,w1,w2,w8],[w32,w90,w0,w1,w3,w8],[w32,w0,w1,w3,w8,w46],[w0,w1,w91,w2,w3,w8],[w92,w0,w1,w2,w29,w8],[w34,w1,w2,w3,w48,w8],[w9,w1,w2,w3,w48,w8],[w18,w0,w1,w2,w48,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_2 : LevelN true s17_T 5 s17_d_5_2 := levelStep_fast (nl := 101) (nx := s17_x_4) (decHints s17_P 32 [793878641952713595,174351833276095516,10133517651663486258]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_3 : List (List Nat) := [[w93,w0,w1,w2,w3,w8],[w47,w0,w1,w3,w8],[w94,w0,w1,w2,w48,w8],[w0,w1,w2,w3,w49,w8],[w0,w1,w24,w2,w3,w8],[w0,w24,w2,w3,w8],[w0,w95,w2,w3,w8],[w0,w1,w2,w3,w96,w8],[w51,w9,w1,w2,w3,w8],[w51,w18,w0,w1,w2,w8],[w0,w1,w97,w2,w3,w8],[w0,w1,w2,w98,w3,w8],[w4,w0,w1,w2,w29,w8],[w4,w0,w1,w2,w75,w8],[w0,w1,w25,w2,w3,w8],[w0,w25,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_3 : LevelN true s17_T 5 s17_d_5_3 := levelStep_fast (nl := 101) (nx := s17_x_4) (decHints s17_P 47 [781304410371095824,3316929451690887185,14752666488094329283,373711889184785185]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_4 : List (List Nat) := [[w99,w0,w2,w3,w8],[w0,w1,w2,w26,w8],[w100,w0,w1,w2,w8],[w9,w0,w1,w2,w3,w8],[w9,w34,w1,w2,w3,w8],[w9,w34,w1,w2,w3],[w34,w0,w1,w2,w29,w8],[w18,w34,w0,w1,w2,w8],[w34,w1,w25,w2,w3,w8],[w34,w25,w2,w3,w8],[w99,w34,w2,w3,w8],[w34,w1,w2,w3,w26,w8],[w34,w1,w2,w26,w8],[w100,w34,w1,w2,w8],[w9,w1,w2,w3,w8],[w34,w1,w2,w33,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_4 : LevelN true s17_T 5 s17_d_5_4 := levelStep_fast (nl := 101) (nx := s17_x_4) (decHints s17_P 94 [2385798523101517280,13492436242052337906,14036790830862183872,12739609190815822091,16357124273213549569,3683384844297108402,15979653416010854915,3686811139216474877,4171340960828707]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_5 : List (List Nat) := [[w34,w1,w2,w3,w29,w8],[w34,w1,w2,w29,w8],[w18,w34,w1,w2,w8],[w34,w1,w2,w3,w75,w8],[w64,w34,w1,w2,w3,w8],[w101,w0,w1,w2,w3,w8],[w34,w1,w2,w3,w8],[w0,w1,w28,w2,w3,w8],[w9,w0,w1,w20,w3,w8],[w0,w1,w2,w20,w3,w8],[w0,w1,w20,w3,w8],[w9,w61,w0,w1,w3,w8],[w9,w0,w1,w2,w29,w8],[w18,w9,w0,w1,w2,w8],[w9,w1,w28,w2,w3,w8],[w30,w9,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_5 : LevelN true s17_T 5 s17_d_5_5 := levelStep_fast (nl := 101) (nx := s17_x_4) (decHints s17_P 70 [917379575532491250,153719490058780701,2162610741860024525,4752719185316692767,7737735148525628557,2281931613391565299,5967286488344308646,17775675]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_6 : List (List Nat) := [[w9,w1,w2,w20,w3,w8],[w9,w1,w20,w3,w8],[w89,w9,w1,w2,w3,w8],[w9,w61,w1,w3,w8],[w9,w1,w2,w3,w7,w8],[w60,w9,w1,w2,w3,w8],[w9,w1,w2,w33,w3,w8],[w9,w1,w2,w3,w29,w8],[w9,w1,w2,w29,w8],[w18,w9,w1,w2,w8],[w9,w1,w2,w3,w75,w8],[w64,w9,w1,w2,w3,w8],[w102,w0,w1,w2,w3,w8],[w0,w1,w2,w33,w29,w8],[w0,w2,w33,w29,w8],[w18,w0,w1,w2,w33,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_6 : LevelN true s17_T 5 s17_d_5_6 := levelStep_fast (nl := 101) (nx := s17_x_4) (decHints s17_P 71 [18195090117221970421,3697687349576671212,14046763505004179941,4261535798811935,9011394560260383,12598178982457346,17201981286265072,412340246038]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_7 : List (List Nat) := [[w0,w103,w2,w33,w3,w8],[w104,w0,w2,w33,w3,w8],[w64,w0,w1,w33,w3,w8],[w0,w1,w2,w57,w3,w8],[w105,w0,w1,w2,w3,w8],[w0,w106,w1,w2,w3,w8],[w0,w1,w2,w107,w8],[w0,w1,w2,w35,w8],[w81,w0,w2,w29,w8],[w0,w1,w108,w2,w3,w8],[w0,w1,w2,w109,w3,w8],[w18,w0,w1,w2,w8],[w65,w0,w1,w2,w3,w8],[w18,w0,w1,w2,w29,w8],[w18,w0,w2,w29,w8],[w0,w1,w2,w110,w29,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_7 : LevelN true s17_T 5 s17_d_5_7 := levelStep_fast (nl := 101) (nx := s17_x_4) (decHints s17_P 36 [1288182454642069569,15267325958861906656,986607339188388117]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_8 : List (List Nat) := [[w0,w1,w2,w3,w58,w8],[w111,w0,w1,w2,w29,w8],[w65,w0,w1,w2,w29,w8],[w0,w2,w29,w8,w68],[w82,w0,w2,w29,w8],[w64,w0,w1,w2,w29,w8],[w0,w1,w2,w58,w29,w8],[w0,w112,w1,w2,w3,w8],[w0,w1,w2,w29,w8],[w0,w36,w1,w2,w3,w8],[w0,w1,w2,w113,w3,w8],[w18,w0,w1,w2,w75,w8],[w18,w0,w36,w1,w2,w8],[w18,w37,w0,w1,w2,w8],[w18,w0,w1,w2,w113,w8],[w18,w0,w103,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_8 : LevelN true s17_T 5 s17_d_5_8 := levelStep_fast (nl := 101) (nx := s17_x_4) (decHints s17_P 58 [2252066859132264735,4256557200104206,15334777561251249455,4510200487873983,9380892559549719284,207272167556126128]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_9 : List (List Nat) := [[w18,w104,w0,w2,w8],[w64,w18,w0,w1,w2,w8],[w0,w1,w71,w2,w3,w8],[w0,w1,w2,w114,w3,w8],[w0,w1,w2,w115,w8],[w116,w0,w1,w2,w8],[w117,w1,w2,w3,w8],[w73,w0,w1,w2,w3,w8],[w73,w1,w2,w3,w8],[w67,w0,w1,w2,w3,w8],[w0,w118,w1,w2,w3,w8],[w118,w1,w2,w3,w8],[w119,w1,w2,w3,w8],[w0,w1,w2,w38,w3,w8],[w0,w1,w38,w3,w8],[w0,w1,w2,w120,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_9 : LevelN true s17_T 5 s17_d_5_9 := levelStep_fast (nl := 101) (nx := s17_x_4) (decHints s17_P 43 [1154626976169861136,3395153575135941088,16159181407714819919,2243320707787448369,24079]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_10 : List (List Nat) := [[w0,w1,w2,w39,w8],[w121,w0,w1,w2,w3,w8],[w122,w0,w1,w2,w3,w8],[w0,w1,w2,w110,w75,w8],[w0,w1,w2,w3,w63,w8],[w123,w1,w2,w3,w8],[w59,w0,w1,w2,w3,w8],[w59,w1,w2,w3,w8],[w0,w124,w1,w2,w3,w8],[w0,w1,w70,w2,w3,w8],[w0,w1,w2,w3,w125,w8],[w0,w1,w2,w3,w66,w8],[w0,w2,w3,w66,w8],[w126,w0,w2,w3,w8],[w0,w1,w2,w3,w127,w8],[w128,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_10 : LevelN true s17_T 5 s17_d_5_10 := levelStep_fast (nl := 101) (nx := s17_x_4) (decHints s17_P 36 [3527214691277463803,16164579419751457539,15790516541614396145,503452896]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_d_5_11 : List (List Nat) := [[w129,w0,w1,w2,w3,w8],[w129,w1,w2,w3,w8],[w0,w130,w2,w3,w8],[w131,w0,w2,w3,w8],[w132,w0,w1,w3,w8],[w0,w78,w1,w2,w3,w8],[w78,w1,w2,w3,w8],[w133,w1,w2,w3,w8],[w0,w1,w2,w134,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5_11 : LevelN true s17_T 5 s17_d_5_11 := levelStep_fast (nl := 101) (nx := s17_x_4) (decHints s17_P 22 [4558733680671070176,16150756116135883762,1]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_d_5 : List (List Nat) := (((s17_d_5_0 ++ (s17_d_5_1 ++ s17_d_5_2)) ++ (s17_d_5_3 ++ (s17_d_5_4 ++ s17_d_5_5))) ++ ((s17_d_5_6 ++ (s17_d_5_7 ++ s17_d_5_8)) ++ (s17_d_5_9 ++ (s17_d_5_10 ++ s17_d_5_11))))
set_option maxRecDepth 16384 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := (LevelN_append (LevelN_append (LevelN_append s17_l_5_0 (LevelN_append s17_l_5_1 s17_l_5_2)) (LevelN_append s17_l_5_3 (LevelN_append s17_l_5_4 s17_l_5_5))) (LevelN_append (LevelN_append s17_l_5_6 (LevelN_append s17_l_5_7 s17_l_5_8)) (LevelN_append s17_l_5_9 (LevelN_append s17_l_5_10 s17_l_5_11))))
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 185 = s17_d_5.length := by decide +kernel
def s17_d_6_0 : List (List Nat) := [[w135,w0,w1,w2,w3,w8],[w0,w1,w6,w2,w3,w8],[w42,w0,w1,w2,w3,w8],[w88,w0,w1,w2,w3,w8],[w0,w1,w2,w12,w3,w8],[w32,w0,w1,w2,w3,w8],[w92,w0,w1,w2,w3,w8],[w0,w1,w2,w3,w48,w8],[w51,w0,w1,w2,w3,w8],[w4,w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_0 : LevelN true s17_T 6 s17_d_6_0 := levelStep_fast (nl := 185) (nx := s17_x_5) (decHints s17_P 289 [2308007948685934640,10376346545119420427,13022029933942926107,2634886931857251205,5103422854291059217,229801229580051507,288350230548955955,2308606083075181949,12474417638592995452,14056090967698112668,2383025206767713034,2607649119930134531,4914607747615437329,14189946275566043921,2603995527545703615,1360353315597189154,923728241122939185,7129501761572822273,1162227801877770513,4689552263970224175,1284391338582737169,4806172042085798381,17509188391590167074,139809]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_1 : List (List Nat) := [[w34,w0,w1,w2,w3,w8],[w34,w1,w2,w3,w8],[w0,w1,w2,w3,w8,w136],[w137,w0,w1,w2,w3,w8],[w9,w0,w1,w2,w3,w8],[w9,w1,w2,w3,w8],[w0,w1,w2,w33,w3,w8],[w81,w0,w1,w2,w3,w8],[w0,w15,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_1 : LevelN true s17_T 6 s17_d_6_1 := levelStep_fast (nl := 185) (nx := s17_x_5) (decHints s17_P 282 [5904275469827518464,8210679367378027316,17361972706025668851,2373695229731537699,2441973476087529968,17564843591719844639,15133452709300261073,2598295725799513605,16199993221445595648,17509996451501916227,2162291887837405264,3446084949203959299,3607704694727316208,13629542479947377411,1090698149735772701,3670784784180653830,15192035995038995007,7201344125609767874,6430896041078425407,5243230104967905362,4989774965704965135,15272203254263727108,2382972598934044223,4913433722934529871,16151581720816189504,94312001509001393,315044030661746478,527846651261444]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_2 : List (List Nat) := [[w0,w1,w2,w3,w29,w8],[w0,w1,w2,w29,w8],[w138,w0,w1,w2,w3,w8],[w18,w0,w1,w2,w3,w8],[w18,w0,w1,w2,w8],[w0,w103,w1,w2,w3,w8],[w0,w1,w2,w3,w8,w68],[w82,w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_2 : LevelN true s17_T 6 s17_d_6_2 := levelStep_fast (nl := 185) (nx := s17_x_5) (decHints s17_P 277 [3527830410804403727,2886551239376574015,3814550264164213281,6948010792799564032,1118565165158961084,18104196994803172561,9291576327802253507,438562225771532032,3505471836645188848,89517078750434304,6863788384089800990,15911971207312835628,2454603571387179566,17498158146507146482,3413490264989700069,12231808041510633514,17730390657966206156,17293986330314010755,3315501381572364964,17437980573711734516,16182825571950985270,6264511956510575281,17583282217761662704,679910442160620150,896135993852849968,1040085281015858240,1091080374060224]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6_3 : List (List Nat) := [[w104,w0,w1,w2,w3,w8],[w0,w1,w2,w3,w75,w8],[w90,w0,w1,w2,w3,w8],[w0,w1,w2,w3,w8,w46],[w64,w0,w1,w2,w3,w8],[w0,w1,w2,w110,w3,w8],[w0,w1,w2,w3,w8,w139],[w94,w0,w1,w2,w3,w8],[w14,w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6_3 : LevelN true s17_T 6 s17_d_6_3 := levelStep_fast (nl := 185) (nx := s17_x_5) (decHints s17_P 247 [1163128203401759747,2164629577831543520,1819414628133970417,4702114529750878287,81382552554816756,2448903766246952993,915376571233345826,323981542192312368,17529153250476180542,2594147011825744727,17583453994740892177,3998954852537028452,12101745590442852898,199550689582658802,14407067993391501584,1116644280221138688,1265231395781906206,3459766344786907136,9077950051648655,1297619502898356255,1230065585732456768,16]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_d_6 : List (List Nat) := ((s17_d_6_0 ++ s17_d_6_1) ++ (s17_d_6_2 ++ s17_d_6_3))
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := (LevelN_append (LevelN_append s17_l_6_0 s17_l_6_1) (LevelN_append s17_l_6_2 s17_l_6_3))
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 36 = s17_d_6.length := rfl
def s17_d_7 : List (List Nat) := [[w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 36) (nx := s17_x_6) (decHints s17_P 44 [12949023118016973691,5743438323814976376,14251279078628849935,15315695365032235462,12752994353295957066]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 8358808453694649344
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[10,12,13],[2,4,8,9,11,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [1024,4096,8192]
def s18_QM : List Nat := [4,16,256,512,2048,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 63 3 6 64 4161 262143 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 16091502209829732352
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (12249977906276641280,3,[2,1,4],false) := mkSlice (w := 9) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (12297829382473034410,4,[2,1,4,3],false) := mkSlice (w := 1) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (17294086455919964160,3,[0,1,4],false) := mkSlice (w := 12) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(14757395258967641292,5,[0,2,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(12249977906276641280,3,[2,1,4],false),(12297829382473034410,4,[2,1,4,3],false),(3689292520605548544,3,[0,2,3],false),(18446462603027742720,4,[0,1,2,3],false),(17361641481138401520,4,[0,1,3,4],false),(17294086455919964160,3,[0,1,4],false),(13889313184910721216,3,[0,3,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(0,0,1)]),(6,[]),(7,[]),(8,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[15,20,22,24,25,27,28,31],[4,6,7,8,9,11,13,14,16,19,21,23,29])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [32768,1048576,4194304,16777216,33554432,134217728,268435456,2147483648]
def s19_QM : List Nat := [16,64,128,256,512,2048,8192,16384,65536,524288,2097152,8388608,536870912]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 10 10 8191 8 13 8192 (ofL [4504149450301441,2147745824]) (ofL [1152921504606846975,17592186044415]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,7,2,3,8,11,4,12,13,5,10,1,16,6,14,15],[9,17,18]]
def s19_d_3 : List (List Nat) := [[w140,w0,w2,w8],[w141,w17,w3,w8],[w16,w135,w2,w3],[w16,w142,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 4 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w141,w0,w2,w3,w8],[w135,w17,w2,w3,w8],[w16,w0,w1,w2,w3],[w142,w17,w2,w3,w8],[w17,w1,w2,w3,w143],[w16,w17,w1,w2,w3],[w17,w1,w144,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 4) (nx := s19_x_3) (decHints s19_P 8 [2287433050]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 7 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w135,w0,w2,w3,w8],[w17,w0,w1,w2,w3,w8],[w17,w1,w2,w3,w8],[w13,w1,w2,w3,w8],[w34,w0,w1,w2,w3,w8],[w0,w5,w2,w3,w8],[w0,w15,w2,w3,w8],[w0,w1,w144,w2,w3,w8],[w0,w1,w2,w110,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 7) (nx := s19_x_4) (decHints s19_P 69 [8719166117750901504,4689570685641044661,2454799429447823892,2406118474325734930,459844780072124994]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 9 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 9) (nx := s19_x_5) (decHints s19_P 37 [12908205148283723936,5035054267861317939,724007352971553]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 18230003947840338944
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (1085102592571150095,4,[0,3,4,1],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
def s20_Z : List SliceD := [(1085102592571150095,4,[0,3,4,1],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[10,11,12,13,16,18,21],[2,5,8,9])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [1024,2048,4096,8192,65536,262144,2097152]
def s20_QM : List Nat := [4,32,256,512]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 15 7 4 16 17895697 268435455 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 6147416791326917376
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,20,21),(1,8,10),(2,8,12),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,5,[0,2,4,3],false) := mkSlice (w := 0) s21_B s16_B s16_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,5,[0,2,4,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[8,9,22,26,28],[0,1,6,10,11,12,13,18,23,25,27,29])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [256,512,4194304,67108864,268435456]
def s21_QM : List Nat := [1,2,64,1024,2048,4096,8192,262144,8388608,33554432,134217728,536870912]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 4095 5 12 4096 281543712968705 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_5 : List (List Nat) := [[w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [2016]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 8594961836041269312
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (71777214294589695,5,[0,2,1,4],false) := mkSlice (w := 0) s22_B s16_B s16_L (by decide +kernel)
def s22_Z : List SliceD := [(71777214294589695,5,[0,2,1,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[6,12,17,18,24,29,30],[1,2,4,7,8,19,21,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [64,4096,131072,262144,16777216,536870912,1073741824]
def s22_QM : List Nat := [2,4,16,128,256,524288,2097152,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 7 8 256 282578800148737 72057594037927935 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_5 : List (List Nat) := [[w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [1504]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 12678104369610206400
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3674993371882992384,3,[2,0,4],false) := mkSlice (w := 8) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (264913582878960,3,[3,0,1],false) := mkSlice (w := 4) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (3472328296227680304,3,[3,0,4],false) := mkSlice (w := 4) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (280375465148160,3,[2,0,1],false) := mkSlice (w := 8) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(3674993371882992384,3,[2,0,4],false),(361700864190383365,3,[1,3,4],false),(264913582878960,3,[3,0,1],false),(3472328296227680304,3,[3,0,4],false),(23925738098196565,3,[1,2,4],false),(280375465148160,3,[2,0,1],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[],[2]],[6,7,10,11,13,15,16,20,21,22,24,25,26,29,31],[0,2,3,4,5,8,9,12,14,17,18,28,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [64,128,1024,2048,8192,32768,65536,1048576,2097152,4194304,16777216,33554432,67108864,536870912,2147483648]
def s23_QM : List Nat := [1,4,8,16,32,256,512,4096,16384,131072,262144,268435456,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 6 6 8191 15 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,3,2,1,5,4,11,10,16,19,15,26,6,7,9,13],[14,18,20,21,23,25,29,8,12,17,30,34,64,65,24,54],[27,28,31,32,33,35,39,40,41,48,60,62,36,37,52,22],[42,44,45,46,47,49,50,61,63,66,67,72,76,77,81,88],[103,104,125,38,43,145,53,55,56,151,58,153,160,161,123,128],[68,69,70,71,154,148,73,74,167,168,75,78,79,80,124,129],[82,83,84,85,86,87,89,90,185,92,93,188,95,96,97,98],[99,59]]
def s23_d_4_0 : List (List Nat) := [[w17,w6,w2,w3,w68],[w13,w6,w2,w3,w68],[w117,w6,w2,w3,w68],[w73,w6,w2,w3,w68],[w0,w25,w2,w3,w68],[w0,w6,w2,w3,w68],[w0,w145,w2,w3,w68],[w0,w146,w2,w3,w68],[w0,w147,w2,w3,w68],[w148,w0,w2,w3,w68],[w0,w149,w2,w3,w68],[w102,w0,w2,w3,w68],[w0,w150,w33,w3,w68],[w0,w2,w151,w3,w68],[w0,w112,w2,w3,w68],[w112,w2,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4_0 : LevelN true s23_T 4 s23_d_4_0 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_d_4_1 : List (List Nat) := [[w0,w2,w152,w3,w68],[w0,w153,w2,w3,w68],[w0,w1,w154,w3,w68],[w0,w2,w155,w3,w68],[w0,w1,w2,w3,w156],[w157,w0,w1,w2,w3],[w0,w1,w2,w158,w3],[w104,w0,w2,w155,w3],[w0,w2,w155,w3,w156],[w159,w0,w2,w155,w3],[w160,w1,w2,w3,w8],[w160,w1,w2,w3,w161],[w162,w0,w1,w2,w3],[w0,w1,w163,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4_1 : LevelN true s23_T 4 s23_d_4_1 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_d_4 : List (List Nat) := (s23_d_4_0 ++ s23_d_4_1)
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := (LevelN_append s23_l_4_0 s23_l_4_1)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 30 = s23_d_4.length := rfl
def s23_d_5_0 : List (List Nat) := [[w0,w1,w2,w3,w8,w164],[w0,w1,w2,w3,w164],[w165,w0,w1,w2,w3],[w17,w1,w6,w2,w3,w8],[w13,w1,w6,w2,w3,w8],[w0,w1,w6,w2,w3,w68],[w0,w6,w2,w3,w8,w68],[w0,w6,w2,w3,w68],[w82,w0,w6,w2,w3,w8],[w104,w0,w1,w6,w2,w3],[w0,w1,w2,w3,w8,w166],[w167,w0,w1,w2,w3,w8],[w0,w1,w6,w2,w3,w8],[w0,w1,w2,w3,w8,w168],[w42,w0,w1,w2,w3,w68],[w42,w104,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_0 : LevelN true s23_T 5 s23_d_5_0 := levelStep_fast (nl := 30) (nx := s23_x_4) (decHints s23_P 31 [1945592433963904515,2810265115988663595,1711608678]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_1 : List (List Nat) := [[w0,w1,w2,w3,w8,w169],[w0,w1,w2,w3,w169],[w0,w170,w1,w2,w3],[w88,w0,w2,w3,w8,w68],[w88,w0,w2,w3,w68],[w0,w1,w146,w2,w3,w8],[w0,w1,w2,w3,w8,w143],[w17,w0,w1,w2,w3,w68],[w104,w17,w0,w1,w2,w3],[w13,w1,w2,w3,w48,w8],[w0,w1,w147,w2,w3,w8],[w0,w1,w2,w3,w8,w171],[w13,w0,w1,w2,w3,w68],[w104,w13,w0,w1,w2,w3],[w0,w1,w25,w2,w3,w8],[w0,w25,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_1 : LevelN true s23_T 5 s23_d_5_1 := levelStep_fast (nl := 30) (nx := s23_x_4) (decHints s23_P 35 [13668952729173623296,3100078923211361044,2689526276135]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_2 : List (List Nat) := [[w99,w0,w2,w3,w8],[w34,w0,w1,w2,w3,w68],[w0,w1,w2,w3,w136,w68],[w104,w0,w1,w2,w3,w136],[w148,w0,w1,w2,w3,w8],[w0,w1,w149,w2,w3,w8],[w0,w1,w2,w3,w8,w136],[w137,w0,w1,w2,w3,w68],[w137,w104,w0,w1,w2,w3],[w0,w1,w28,w2,w3,w8],[w9,w0,w1,w2,w3,w68],[w0,w1,w2,w3,w8,w172],[w0,w1,w2,w3,w172],[w173,w0,w1,w2,w3],[w102,w0,w1,w2,w3,w8],[w0,w2,w33,w3,w29,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_2 : LevelN true s23_T 5 s23_d_5_2 := levelStep_fast (nl := 30) (nx := s23_x_4) (decHints s23_P 21 [2314859041606207232,65744385]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_3 : List (List Nat) := [[w0,w2,w33,w3,w68],[w0,w112,w1,w2,w3,w8],[w112,w1,w2,w3,w8],[w174,w1,w2,w3,w8],[w0,w1,w2,w3,w175],[w0,w1,w2,w176,w3],[w138,w0,w2,w3,w68],[w0,w1,w71,w2,w3,w8],[w104,w0,w1,w2,w3],[w73,w0,w1,w2,w3,w8],[w104,w0,w1,w2,w3,w68],[w104,w0,w2,w3,w68],[w0,w1,w144,w2,w3,w68],[w177,w0,w1,w2,w3,w68],[w117,w0,w1,w2,w3,w68],[w0,w1,w2,w3,w68,w166]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_3 : LevelN true s23_T 5 s23_d_5_3 := levelStep_fast (nl := 30) (nx := s23_x_4) (decHints s23_P 53 [4646334928734129841,13236079450335076491,1340665467917832200,4372063333386886657,1217]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_4 : List (List Nat) := [[w178,w0,w1,w2,w3,w68],[w73,w0,w1,w2,w3,w68],[w0,w1,w179,w2,w3,w68],[w0,w1,w150,w2,w3,w68],[w180,w0,w1,w2,w3,w68],[w0,w118,w1,w2,w3,w8],[w0,w1,w2,w3,w8,w68],[w0,w1,w2,w3,w68],[w0,w153,w1,w2,w3,w8],[w104,w0,w153,w1,w2,w3],[w104,w181,w0,w1,w2,w3],[w104,w0,w1,w179,w2,w3],[w0,w1,w2,w155,w3,w8],[w0,w2,w155,w3,w8],[w182,w0,w2,w3,w8],[w0,w1,w2,w3,w8,w161]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_4 : LevelN true s23_T 5 s23_d_5_4 := levelStep_fast (nl := 30) (nx := s23_x_4) (decHints s23_P 38 [12722770149815595528,14535842931854565926,14966037412361321254,147004935]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_5 : List (List Nat) := [[w0,w1,w2,w3,w161],[w183,w0,w1,w2,w3],[w0,w1,w179,w75,w8],[w121,w0,w1,w2,w3,w8],[w184,w1,w2,w3,w8],[w185,w1,w2,w3,w8],[w0,w1,w2,w151,w3,w8],[w0,w2,w151,w3,w8],[w126,w0,w2,w3,w8],[w123,w1,w2,w3,w8],[w59,w0,w1,w2,w3,w8],[w59,w1,w2,w3,w8],[w0,w1,w2,w3,w46,w139],[w0,w186,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_5 : LevelN true s23_T 5 s23_d_5_5 := levelStep_fast (nl := 30) (nx := s23_x_4) (decHints s23_P 30 [216176264271149507,1153362478178041891,798]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5 : List (List Nat) := ((s23_d_5_0 ++ (s23_d_5_1 ++ s23_d_5_2)) ++ (s23_d_5_3 ++ (s23_d_5_4 ++ s23_d_5_5)))
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := (LevelN_append (LevelN_append s23_l_5_0 (LevelN_append s23_l_5_1 s23_l_5_2)) (LevelN_append s23_l_5_3 (LevelN_append s23_l_5_4 s23_l_5_5)))
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_5 : 94 = s23_d_5.length := by decide +kernel
def s23_d_6_0 : List (List Nat) := [[w135,w0,w1,w2,w3,w8],[w0,w1,w6,w2,w3,w8],[w42,w0,w1,w2,w3,w8],[w88,w0,w1,w2,w3,w8],[w17,w0,w1,w2,w3,w8],[w0,w1,w2,w12,w3,w8],[w51,w0,w1,w2,w3,w8],[w13,w0,w1,w2,w3,w8],[w34,w0,w1,w2,w3,w8],[w0,w1,w2,w3,w8,w136],[w137,w0,w1,w2,w3,w8],[w9,w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_0 : LevelN true s23_T 6 s23_d_6_0 := levelStep_fast (nl := 94) (nx := s23_x_5) (decHints s23_P 293 [194134033877172272,4251401360429533984,6578592899859960055,13150317987434810,160199944535357107,30127407620108339,4332473513783857168,6629597721784222464,3725100049982763779,1230603904353644819,1153816576067171091,4611738876056179218,4089287153400427296,1384614563982357296,15132986180274191379,9589012956324561,3617160305538506276,1374544600450777634,1370098072691082501,15551548705110754097,9588979046313256,822585596321316]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_1 : List (List Nat) := [[w0,w5,w1,w2,w3,w8],[w0,w1,w2,w33,w3,w8],[w138,w0,w1,w2,w3,w8],[w187,w0,w1,w2,w3,w8],[w0,w103,w1,w2,w3,w8],[w0,w1,w2,w3,w8,w68],[w0,w1,w2,w3,w68],[w82,w0,w1,w2,w3,w8],[w104,w0,w1,w2,w3,w8],[w104,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_1 : LevelN true s23_T 6 s23_d_6_1 := levelStep_fast (nl := 94) (nx := s23_x_5) (decHints s23_P 286 [53389252416635696,1170110384096452850,4868779675685136,15058927746997686277,4746811668168766208,18177618880843747087,1301543591131419392,1288096357765091347,12383491738044653584,4768700144017067196,18239246587624423940,5787162836147974449,13914909745720549856,17734983966542279152,7070979696631665,68328951482419743,17352916654521184512,72339082153230561,2585084169691402030,153423726299448050,3180034093651984448,17443270405787882016,9588987189271586,229591299245259268,13776743526580976,1]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_2 : List (List Nat) := [[w0,w1,w179,w2,w3,w8],[w0,w1,w2,w3,w75,w8],[w188,w0,w1,w2,w3,w8],[w0,w1,w144,w2,w3,w8],[w0,w1,w2,w3,w8,w46],[w177,w0,w1,w2,w3,w8],[w14,w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_2 : LevelN true s23_T 6 s23_d_6_2 := levelStep_fast (nl := 94) (nx := s23_x_5) (decHints s23_P 162 [8282970939489976803,9435921996925829363,1171199898366982447,18278366674350083,54873326841102337,16149978633348371187,1094144013909565457,1230608727813522418,4544764316551819554,2611839371841700115,2450837957504008453,4540210216315199491,2306405967776842501,131074]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6 : List (List Nat) := (s23_d_6_0 ++ (s23_d_6_1 ++ s23_d_6_2))
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := (LevelN_append s23_l_6_0 (LevelN_append s23_l_6_1 s23_l_6_2))
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 29 = s23_d_6.length := rfl
def s23_d_7 : List (List Nat) := [[w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 29) (nx := s23_x_6) (decHints s23_P 42 [13568180638326663963,15666874708209294284,14534483617096784058,7205684322492267187,868576789085850748]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 16127401333204453904
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1229782938247303441,3,[3,4,2],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3674993371882992384,3,[2,0,4],false) := mkSlice (w := 8) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (67555025218437360,3,[4,1,0],true) := mkSlice (w := 4) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (9838263505978427528,3,[2,4,3],false) := mkSlice (w := 3) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (12297641735351828480,3,[2,1,3],false) := mkSlice (w := 17) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(1229782938247303441,3,[3,4,2],false),(3674993371882992384,3,[2,0,4],false),(67555025218437360,3,[4,1,0],true),(9838263505978427528,3,[2,4,3],false),(3689292520605548544,3,[0,2,3],false),(12297641735351828480,3,[2,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[4,9,11,20,22,23,24,25,26,28,31],[0,3,5,6,7,8,10,12,13,15,17,18,19,21,29])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,512,2048,1048576,4194304,8388608,16777216,33554432,67108864,268435456,2147483648]
def s24_QM : List Nat := [1,8,32,64,128,256,1024,4096,8192,32768,131072,262144,524288,2097152,536870912]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 6 6 32767 11 15 32768 (ofL [35185445863425,35185445863425,1073774593]) (ofL [1152921504606846975,1152921504606846975,35184372088831]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[3,2,1,0,4,5,11,12,14,15,6,13,16,17,18,19],[20,52,53,7,8,9,10,25,27,31,36,37,42,46,47,21],[22,23,24,26,28,29,30,32,33,34,35,38,39,40,41,43],[44,45,56,59,61,63,64,65,69,70,71,72,73,97,104,48],[49,50,51,54,55,57,58,60,62,66,67,68,74,75,76,77],[78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93],[94,95,96,98,99,100,101,102,103,105,106,107,108,109,110,111],[112]]
def s24_d_4 : List (List Nat) := [[w187,w0,w2,w189,w8],[w190,w0,w2,w3,w8],[w191,w0,w2,w3,w8],[w0,w192,w2,w3,w8],[w0,w193,w2,w3,w8],[w194,w187,w2,w3,w8],[w187,w0,w2,w195,w8],[w194,w2,w195,w8],[w187,w196,w2,w3,w8],[w197,w187,w2,w3,w8],[w187,w198,w2,w3,w8],[w199,w187,w2,w3,w8],[w187,w0,w2,w200,w8],[w187,w0,w201,w3,w8],[w202,w90,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 4 [8755]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 15 = s24_d_4.length := rfl
def s24_d_5_0 : List (List Nat) := [[w0,w1,w203,w2,w3,w8],[w0,w1,w2,w3,w168],[w0,w1,w84,w2,w3,w8],[w0,w1,w84,w2,w3],[w0,w204,w1,w2,w3,w8],[w0,w1,w2,w189,w8],[w205,w0,w1,w2,w8],[w16,w0,w1,w2,w3,w8],[w17,w1,w2,w3,w8,w136],[w187,w17,w0,w2,w3,w8],[w17,w0,w1,w3,w75,w8],[w188,w17,w0,w1,w3,w8],[w0,w206,w2,w3,w8],[w207,w0,w2,w3,w8],[w0,w44,w2,w3,w8],[w0,w208,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_0 : LevelN true s24_T 5 s24_d_5_0 := levelStep_fast (nl := 15) (nx := s24_x_4) (decHints s24_P 45 [3472275518863192082,11674704220256219139,5101806968496145]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_1 : List (List Nat) := [[w0,w1,w2,w3,w209],[w0,w1,w2,w45,w3,w8],[w0,w1,w2,w45,w3],[w13,w0,w5,w2,w3,w8],[w210,w0,w1,w2,w3,w8],[w90,w0,w1,w2,w48,w8],[w0,w1,w211,w2,w3,w8],[w0,w1,w212,w2,w3,w8],[w0,w1,w2,w3,w96,w8],[w51,w187,w0,w2,w3,w8],[w0,w97,w2,w3,w8],[w213,w0,w2,w3,w8],[w0,w1,w98,w3,w8],[w214,w0,w1,w3,w8],[w187,w34,w0,w2,w3,w8],[w0,w1,w144,w2,w3,w136]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_1 : LevelN true s24_T 5 s24_d_5_1 := levelStep_fast (nl := 15) (nx := s24_x_4) (decHints s24_P 28 [1153220572073943347,299140446687232]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_2 : List (List Nat) := [[w0,w1,w215,w2,w3,w8],[w0,w149,w2,w3,w8],[w0,w216,w2,w3,w8],[w0,w1,w217,w2,w3,w8],[w137,w187,w0,w2,w3,w8],[w0,w28,w2,w3,w8],[w218,w0,w2,w3,w8],[w61,w0,w1,w2,w3,w8],[w9,w0,w5,w2,w3,w8],[w9,w0,w1,w144,w2,w3],[w1,w219,w2,w3,w8],[w194,w1,w2,w3,w8],[w0,w1,w2,w195,w8],[w220,w0,w1,w2,w8],[w187,w0,w5,w2,w3,w8],[w187,w0,w5,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_2 : LevelN true s24_T 5 s24_d_5_2 := levelStep_fast (nl := 15) (nx := s24_x_4) (decHints s24_P 66 [11169642995423129888,1349674720941487104,2603751506343756288,8503325108705849906,35782913]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_3 : List (List Nat) := [[w5,w219,w2,w3,w8],[w194,w5,w2,w3,w8],[w187,w0,w2,w3,w8],[w0,w5,w2,w195,w8],[w220,w0,w5,w2,w8],[w0,w5,w144,w2,w3,w8],[w0,w1,w2,w57,w3,w8],[w0,w5,w2,w3,w8],[w0,w1,w221,w2,w3,w8],[w138,w187,w0,w2,w3,w8],[w187,w0,w103,w2,w3,w8],[w82,w187,w0,w2,w3,w8],[w187,w0,w2,w3,w222,w8],[w187,w0,w2,w3,w8,w223],[w187,w0,w221,w2,w3,w8],[w187,w0,w144,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_3 : LevelN true s24_T 5 s24_d_5_3 := levelStep_fast (nl := 15) (nx := s24_x_4) (decHints s24_P 61 [2477598971533590578,8217700574274265611,153440275595936273,3098506851067822368,315]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_4 : List (List Nat) := [[w177,w187,w0,w2,w3,w8],[w187,w0,w2,w3,w8,w139],[w14,w187,w0,w2,w3,w8],[w90,w0,w1,w2,w29,w8],[w0,w1,w224,w2,w3,w8],[w0,w1,w2,w3,w58,w8],[w0,w1,w2,w3,w58],[w202,w0,w1,w2,w3],[w112,w1,w2,w3,w8],[w196,w1,w2,w3,w8],[w0,w1,w225,w2,w3,w8],[w1,w71,w2,w3,w8],[w197,w1,w2,w3,w8],[w226,w0,w1,w2,w3,w8],[w0,w1,w150,w2,w3,w8],[w0,w1,w227,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_4 : LevelN true s24_T 5 s24_d_5_4 := levelStep_fast (nl := 15) (nx := s24_x_4) (decHints s24_P 47 [2306406105218752843,153265332465720096,1297353507230330915,32]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_5 : List (List Nat) := [[w183,w0,w1,w2,w3,w8],[w228,w1,w2,w3,w8],[w121,w1,w2,w3,w8],[w0,w229,w2,w3,w8],[w122,w0,w2,w3,w8],[w0,w1,w2,w3,w63,w8],[w0,w1,w2,w3,w63],[w230,w0,w1,w2,w3],[w0,w231,w2,w3,w8],[w0,w232,w2,w3,w8],[w0,w1,w2,w233,w3,w8],[w90,w0,w1,w2,w8,w139],[w0,w1,w144,w2,w200,w8],[w0,w1,w2,w200,w8],[w234,w0,w1,w144,w2,w8],[w234,w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_5 : LevelN true s24_T 5 s24_d_5_5 := levelStep_fast (nl := 15) (nx := s24_x_4) (decHints s24_P 37 [1301560087831122194,2382720940076044817,504500795]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_6 : List (List Nat) := [[w0,w235,w2,w3,w8],[w236,w0,w2,w3,w8],[w0,w1,w144,w2,w3,w8],[w124,w1,w2,w3,w8],[w237,w1,w2,w3,w8],[w0,w70,w2,w3,w8],[w0,w238,w2,w3,w8],[w0,w1,w201,w2,w3,w8],[w0,w239,w2,w3,w8],[w0,w240,w2,w3,w8],[w0,w1,w241,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_6 : LevelN true s24_T 5 s24_d_5_6 := levelStep_fast (nl := 15) (nx := s24_x_4) (decHints s24_P 27 [72867938705604898,301408188371531]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5 : List (List Nat) := ((s24_d_5_0 ++ (s24_d_5_1 ++ s24_d_5_2)) ++ ((s24_d_5_3 ++ s24_d_5_4) ++ (s24_d_5_5 ++ s24_d_5_6)))
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := (LevelN_append (LevelN_append s24_l_5_0 (LevelN_append s24_l_5_1 s24_l_5_2)) (LevelN_append (LevelN_append s24_l_5_3 s24_l_5_4) (LevelN_append s24_l_5_5 s24_l_5_6)))
def s24_x_5 := toC16 s24_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_5 : 107 = s24_d_5.length := by decide +kernel
def s24_d_6_0 : List (List Nat) := [[w135,w0,w1,w2,w3,w8],[w0,w1,w6,w2,w3,w8],[w42,w0,w1,w2,w3,w8],[w88,w0,w1,w2,w3,w8],[w17,w0,w1,w2,w3,w8],[w0,w1,w2,w12,w3,w8],[w32,w0,w1,w2,w3,w8],[w13,w0,w1,w2,w3,w8],[w92,w0,w1,w2,w3,w8],[w0,w1,w2,w3,w48,w8],[w51,w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_0 : LevelN true s24_T 6 s24_d_6_0 := levelStep_fast (nl := 107) (nx := s24_x_5) (decHints s24_P 263 [16149943585831133664,216229192247935010,3472310566065811504,627126317378180064,14355443628030384,4616225605605524227,144151541218140224,1156075140499776272,1152968902040883457,93201218477756896,409846468309221633,7787106677307755553,2320726196444279676,14650210756072587280,13925411651957297680,2162010464630936376,360868554434817538,2308870042571378948,16157935516708]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_1 : List (List Nat) := [[w4,w0,w1,w2,w3,w8],[w34,w0,w1,w2,w3,w8],[w0,w1,w2,w3,w8,w136],[w137,w0,w1,w2,w3,w8],[w9,w0,w1,w2,w3,w8],[w0,w5,w1,w2,w3,w8],[w0,w5,w2,w3,w8],[w0,w1,w2,w33,w3,w8],[w81,w0,w1,w2,w3,w8],[w187,w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_1 : LevelN true s24_T 6 s24_d_6_1 := levelStep_fast (nl := 107) (nx := s24_x_5) (decHints s24_P 276 [1063131931929789152,2162009640786787344,1518049525572374545,576736936752840994,3730389017419840,3466930737812471825,3674957229902082770,21724158312317779,13528530335892944,4679805521518144576,2377919446112341795,1171571905919082738,3621529695997881089,2458034192488806415,1090290553832879153,1788458201745781034,1716399304679170324,1369112157021540368,72079670942632402,3318325010313118286,15041190219242044267,12]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_2 : List (List Nat) := [[w187,w0,w2,w3,w8],[w0,w15,w1,w2,w3,w8],[w0,w1,w2,w3,w29,w8],[w138,w0,w1,w2,w3,w8],[w18,w0,w1,w2,w3,w8],[w0,w103,w1,w2,w3,w8],[w0,w1,w2,w3,w8,w68],[w82,w0,w1,w2,w3,w8],[w104,w0,w1,w2,w3,w8],[w0,w1,w179,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_2 : LevelN true s24_T 6 s24_d_6_2 := levelStep_fast (nl := 107) (nx := s24_x_5) (decHints s24_P 243 [76014778660073952,1058363575755542287,1291721455385559291,135425760583283197,10379462798742544,1153237137223720449,297026482581139458,1301929464133972002,1932662450251919857,144397768168055040,2558592154013392914,11669128046734149919,2315978495605346849,50087016326774274,1234587731299008529,14780817413022817311,1161999162265452546,216524626908676128,135620297970745857]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_3 : List (List Nat) := [[w0,w1,w2,w3,w75,w8],[w188,w0,w1,w2,w3,w8],[w90,w0,w1,w2,w3,w8],[w0,w1,w144,w2,w3,w8],[w0,w1,w2,w3,w8,w46],[w177,w0,w1,w2,w3,w8],[w64,w0,w1,w2,w3,w8],[w0,w1,w2,w110,w3,w8],[w0,w1,w2,w3,w8,w139],[w94,w0,w1,w2,w3,w8],[w14,w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_3 : LevelN true s24_T 6 s24_d_6_3 := levelStep_fast (nl := 107) (nx := s24_x_5) (decHints s24_P 260 [2238307577403351323,3391228124231442719,4689143464142724625,1310002142655943727,5976295603475393298,15812966511202726416,3472593015209521425,1463063842369290432,1958813152786196527,17375186499100820497,1467632644145549506,1306379191981322243,17302288882973561873,1154029889418105058,90882542883902450,4694687197759082755,1089906499582558993,1230083117807641586,1458921102116983552,2522055709057684046,1090172535981548032,266768]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6 : List (List Nat) := ((s24_d_6_0 ++ s24_d_6_1) ++ (s24_d_6_2 ++ s24_d_6_3))
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := (LevelN_append (LevelN_append s24_l_6_0 s24_l_6_1) (LevelN_append s24_l_6_2 s24_l_6_3))
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 42 = s24_d_6.length := rfl
def s24_d_7 : List (List Nat) := [[w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 42) (nx := s24_x_6) (decHints s24_P 42 [13366885367357749434,14323070543341007537,14896723160546725047,15118813539777564108,270997549296501714]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 18444570618393806656
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,4,[1,4,2,3],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (280375465148160,3,[1,0,2],true) := mkSlice (w := 8) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (57421771435671756,3,[0,4,2],false) := mkSlice (w := 2) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (281470681808895,5,[0,2,1,3],false) := mkSlice (w := 0) s25_B s16_B s16_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,4,[1,4,2,3],false),(14757395258967641292,4,[0,2,3,4],false),(1229782938247303441,3,[2,4,3],false),(868082074056920076,3,[0,4,3],false),(280375465148160,3,[1,0,2],true),(2459565876494606882,3,[2,4,3],false),(57421771435671756,3,[0,4,2],false),(71777214294589695,5,[0,1,4,2],false),(281470681808895,5,[0,2,1,3],false)]
set_option maxRecDepth 16384 in
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[6,8,9,14,19,21,22,25,26,28],[0,3,5,7,11,12,15,17,18])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [64,256,512,16384,524288,2097152,4194304,33554432,67108864,268435456]
def s25_QM : List Nat := [1,8,32,128,2048,4096,32768,131072,262144]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 9 9 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,3,2,1,4,5,9,10,11,6,7,8]]
def s25_d_5 : List (List Nat) := [[w135,w1,w2,w3,w8],[w88,w1,w2,w3,w8],[w0,w1,w2,w75,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 21 [3611888078830034992,21253650]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 3 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 3) (nx := s25_x_5) (decHints s25_P 41 [5787213827048342368,4697872552472752720,3178555877656]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 18444568419370550592
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (93823560602965,3,[2,1,3],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,4,2,3],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
def s26_Z : List SliceD := [(868082074056920076,3,[0,4,3],false),(3689348814741910323,4,[0,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(93823560602965,3,[2,1,3],false),(71777214294589695,5,[0,1,4,2],false),(6148914691236517205,4,[1,4,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[6,8,10,14,19,20,21,23,24,25],[0,2,3,4,7,9,12,16,17,18])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [64,256,1024,16384,524288,1048576,2097152,8388608,16777216,33554432]
def s26_QM : List Nat := [1,4,8,16,128,512,4096,65536,131072,262144]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 6 6 1023 10 10 1024 (ofL [1127000493261825,1074791425]) (ofL [1152921504606846975,1099511627775]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1,2,4,5,6,3,8,7]]
def s26_d_3 : List (List Nat) := [[w242,w0,w1,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w0,w1,w12,w75,w8],[w242,w0,w1,w2,w3],[w0,w1,w75,w8,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 1) (nx := s26_x_3) (decHints s26_P 4 [1360]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 3 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w0,w1,w2,w12,w3,w8],[w0,w1,w2,w75,w8],[w0,w1,w2,w3,w8,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 3) (nx := s26_x_4) (decHints s26_P 14 [513699743295628577]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 3 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 3) (nx := s26_x_5) (decHints s26_P 40 [7233964299479421473,590007977358991649,8109715507]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 5854768852264571200
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[6,8,12],[0,2,4,7,10,13])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [64,256,4096]
def s27_QM : List Nat := [1,4,16,128,1024,8192]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 63 3 6 64 4161 262143 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 17583447147272270852
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s28_B s0_B s0_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,3,[2,3,1],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[2,10,12,14],[0,3,6,8,9])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,1024,4096,16384]
def s28_QM : List Nat := [1,8,64,256,512]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 31 4 5 32 33825 1048575 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 17808292859978433536
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,11,15),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s29_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (6148914691236517205,4,[2,1,4,3],false) := mkSlice (w := 0) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s29_B s2_B s2_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(6148914691236517205,4,[2,1,4,3],false),(11574427654092267680,3,[1,3,4],false),(1080880403494997760,3,[0,1,4],false)]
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
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[10,15,16,21,24,25,26,28,29,31],[0,2,7,8,11,13,18,20,27])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [1024,32768,65536,2097152,16777216,33554432,67108864,268435456,536870912,2147483648]
def s29_QM : List Nat := [1,4,128,256,2048,8192,262144,1048576,134217728]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 4 4 511 10 9 512 (ofL [18049651735527937,2101256]) (ofL [1152921504606846975,1073741823]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[3,0,1,2,4,9,6,7,8,5,10,11,12,13,17,14],[15,16]]
def s29_d_3 : List (List Nat) := [[w104,w0,w2,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 1 = s29_d_3.length := rfl
def s29_d_4 : List (List Nat) := [[w0,w1,w2,w3,w244],[w173,w0,w1,w2,w3],[w104,w0,w15,w2,w3],[w18,w104,w0,w2,w3],[w104,w0,w1,w2,w3],[w104,w0,w2,w3,w68],[w0,w1,w2,w243,w8],[w117,w1,w2,w3,w68],[w73,w1,w2,w3,w68],[w0,w1,w150,w3,w68],[w67,w0,w1,w3,w68],[w0,w1,w2,w243,w68],[w245,w0,w1,w2,w68],[w0,w1,w2,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 1) (nx := s29_x_3) (decHints s29_P 3 [1092]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 14 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w0,w15,w1,w2,w3,w8],[w18,w0,w1,w2,w3,w8],[w0,w103,w1,w2,w3,w8],[w0,w1,w2,w3,w8,w68],[w0,w1,w2,w3,w68],[w82,w0,w1,w2,w3,w8],[w104,w0,w1,w2,w3,w8],[w104,w0,w1,w2,w3],[w0,w1,w2,w110,w3,w8],[w94,w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 14) (nx := s29_x_4) (decHints s29_P 30 [734175973384263316,4281616249153657611,7748437]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 10 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 10) (nx := s29_x_5) (decHints s29_P 39 [1302123111085380114,52451611913749296,184712102702]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 15416900148985582848
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,11,15),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297641735351828480,3,[2,1,3],true) := mkSlice (w := 17) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (12297829382473034410,5,[3,1,2,4],false) := mkSlice (w := 1) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (18446462603027742720,5,[2,3,1,0],true) := mkSlice (w := 16) s30_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s30_B s2_B s2_L (by decide +kernel)
def s30_Z : List SliceD := [(12297641735351828480,3,[2,1,3],true),(12297829382473034410,5,[3,1,2,4],false),(18446462603027742720,5,[2,3,1,0],true),(3472328296227680304,3,[0,3,4],false),(217020518514230019,3,[0,3,4],false)]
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
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,1,3)]),(3,[]),(1,[(0,1,2)]),(2,[(0,0,2)]),(1,[(2,1,2)]),(2,[(3,0,2)]),(4,[]),(1,[(3,0,3)]),(2,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[8,10,14,15,16,17,22,23,26,28,31],[0,6,7,9,11,13,18,19,27,29])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [256,1024,16384,32768,65536,131072,4194304,8388608,67108864,268435456,2147483648]
def s30_QM : List Nat := [1,64,128,512,2048,8192,262144,524288,134217728,536870912]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 11 11 1023 11 10 1024 (ofL [1127000493261825,1100586419201]) (ofL [1152921504606846975,1125899906842623]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[3,1,0,10,11,8,12,13,14,15,16,2,5,6,17,18],[9,4,7,19,20,21]]
def s30_d_3 : List (List Nat) := [[w246,w0,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 1 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w210,w92,w1,w2,w3],[w92,w5,w1,w3,w8],[w81,w92,w1,w3,w8],[w14,w92,w1,w2,w3],[w0,w5,w3,w29,w8],[w14,w0,w5,w1,w3],[w81,w18,w0,w3,w8],[w14,w81,w0,w1,w3],[w111,w1,w2,w3,w8],[w0,w1,w247,w2,w3],[w14,w248,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 1) (nx := s30_x_3) (decHints s30_P 3 [1090]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 11 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w92,w1,w2,w3,w8],[w0,w5,w1,w3,w8],[w81,w0,w1,w3,w8],[w0,w1,w2,w3,w29,w8],[w18,w0,w1,w2,w3,w8],[w14,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 11) (nx := s30_x_4) (decHints s30_P 47 [483574562821507857,13198693753878675600,5766174925370637058,13428469833883957682,4]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 6 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 6) (nx := s30_x_5) (decHints s30_P 33 [576583923474188001,3616425892656644617,2610]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def stop_T : Nat := 15047037082406746624
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,8,12),(3,1,9),(4,0,16),(5,7,39)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (71777214277877760,5,[0,1,2,4],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (11574427654092267680,4,[5,3,4,1],false) := mkSlice (w := 5) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (264913582878960,4,[0,5,1,3],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (9838263505978427528,4,[5,3,4,2],false) := mkSlice (w := 3) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (57421771435671756,5,[5,0,2,4],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (3674993371882992384,3,[5,0,2],false) := mkSlice (w := 8) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (252645135,4,[1,3,4,0],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18446744069414584320,7,[0,3,4,1,2],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (187647121205930,4,[5,1,2,3],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (71776119077928960,5,[2,0,1,5],true) := mkSlice (w := 16) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (71777214294589695,7,[5,1,0,2,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (18374686483949813760,4,[5,1,0,2],false) := mkSlice (w := 24) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (17361641477096079360,4,[0,3,4,1],false) := mkSlice (w := 36) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (11936128518282651045,8,[5,3,1,4,0],false) := mkEqSlice (src := 0) (dst := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (225176545447116,5,[5,0,2,3],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (67555025218437360,4,[0,5,1,4],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (281470681808895,7,[5,1,0,2,3],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (18446462598732840960,4,[2,1,3,0],true) := mkSlice (w := 48) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (4222189076152335,4,[1,5,0,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (217020518514230019,5,[5,3,0,4],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1229782938247303441,3,[3,2,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (4294967295,5,[1,0,2,3,4],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (6148914689804861440,4,[1,3,4,2],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1085102592571150095,6,[5,1,3,4,0],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (47851476196393130,4,[5,1,2,4],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3689348814741910323,6,[5,0,3,2,4],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (17361641477348724495,8,[1,3,0,2,4],false) := mkEqSlice (src := 2) (dst := 5) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (18446462598732906495,8,[0,1,4,3,2],false) := mkEqSlice (src := 4) (dst := 5) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (11068046444225730969,7,[5,0,3,4,2],false) := mkEqSlice (src := 0) (dst := 1) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (14757395256390660915,7,[1,0,3,4,2],false) := mkEqSlice (src := 1) (dst := 5) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (1431655765,4,[1,3,4,2],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (1085086035472220160,4,[0,1,3,5],true) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (3689348813882916864,4,[0,3,2,4],false) := mkSlice (w := 32) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (3689292520605548544,4,[2,3,0,5],true) := mkSlice (w := 16) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (18374966855153418495,7,[0,3,1,2,4],false) := mkEqSlice (src := 3) (dst := 5) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (280375465148160,4,[5,1,0,2],false) := mkSlice (w := 8) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (56294136361779,4,[5,0,2,3],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (12297829381041378645,7,[0,3,4,1,2],false) := mkEqSlice (src := 0) (dst := 5) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (12273903644374837845,7,[5,1,2,0,4],false) := mkEqSlice (src := 0) (dst := 3) stop_B s30_B s30_L (by decide +kernel)
def stop_Z : List SliceD := [(858993459,4,[0,2,3,4],false),(71777214277877760,5,[0,1,2,4],false),(11574427654092267680,4,[5,3,4,1],false),(264913582878960,4,[0,5,1,3],false),(9838263505978427528,4,[5,3,4,2],false),(57421771435671756,5,[5,0,2,4],false),(3674993371882992384,3,[5,0,2],false),(252645135,4,[1,3,4,0],false),(18446744069414584320,7,[0,3,4,1,2],false),(187647121205930,4,[5,1,2,3],false),(71776119077928960,5,[2,0,1,5],true),(71777214294589695,7,[5,1,0,2,4],false),(18374686483949813760,4,[5,1,0,2],false),(17361641477096079360,4,[0,3,4,1],false),(11936128518282651045,8,[5,3,1,4,0],false),(225176545447116,5,[5,0,2,3],false),(67555025218437360,4,[0,5,1,4],false),(281470681808895,7,[5,1,0,2,3],false),(18446462598732840960,4,[2,1,3,0],true),(4222189076152335,4,[1,5,0,4],false),(217020518514230019,5,[5,3,0,4],false),(1229782938247303441,3,[3,2,4],false),(4294967295,5,[1,0,2,3,4],false),(6148914689804861440,4,[1,3,4,2],false),(1085102592571150095,6,[5,1,3,4,0],false),(47851476196393130,4,[5,1,2,4],false),(3689348814741910323,6,[5,0,3,2,4],false),(17361641477348724495,8,[1,3,0,2,4],false),(18446462598732906495,8,[0,1,4,3,2],false),(11068046444225730969,7,[5,0,3,4,2],false),(14757395256390660915,7,[1,0,3,4,2],false),(1431655765,4,[1,3,4,2],false),(1085086035472220160,4,[0,1,3,5],true),(3689348813882916864,4,[0,3,2,4],false),(3689292520605548544,4,[2,3,0,5],true),(18374966855153418495,7,[0,3,1,2,4],false),(280375465148160,4,[5,1,0,2],false),(56294136361779,4,[5,0,2,3],false),(12297829381041378645,7,[0,3,4,1,2],false),(12273903644374837845,7,[5,1,2,0,4],false)]
set_option maxRecDepth 16384 in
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(3,0,3)]),(1,[(1,0,3)]),(2,[(1,1,2)]),(3,[(0,0,1)]),(4,[(1,1,2)]),(5,[]),(6,[]),(7,[]),(8,[(3,0,4),(1,5,3)]),(9,[]),(8,[(1,0,1),(3,0,4)]),(8,[(3,1,2)]),(10,[(0,1,3)]),(11,[]),(5,[(0,0,1)]),(12,[]),(13,[(1,1,2)]),(14,[(0,0,4),(1,1,3)]),(14,[(3,1,3),(0,0,4)]),(15,[(0,0,1)]),(16,[(0,0,1)]),(2,[]),(11,[(0,0,2)]),(17,[(0,0,2),(0,2,4)]),(5,[(3,0,1)]),(18,[]),(3,[]),(19,[]),(17,[]),(20,[]),(4,[]),(15,[]),(17,[(0,1,2)]),(21,[]),(22,[]),(8,[(3,1,2),(1,0,1)]),(8,[]),(23,[]),(24,[(0,0,4)]),(20,[(0,0,2)]),(15,[(3,0,1)]),(25,[]),(17,[(0,0,2)]),(26,[(0,0,1)]),(14,[(3,0,4),(3,1,3)]),(24,[(3,0,4)]),(8,[(3,0,4)]),(11,[(0,0,2),(1,2,3)]),(10,[]),(8,[(1,0,1),(1,1,2)]),(1,[]),(11,[(3,0,2)]),(17,[(3,0,2)]),(26,[(3,2,4)]),(17,[(0,3,4)]),(0,[]),(17,[(0,0,2),(1,5,4)]),(17,[(0,0,2),(3,5,4)]),(8,[(1,1,3),(2,5,4)]),(27,[(3,1,4),(0,2,3)]),(27,[(1,1,4)]),(27,[(3,1,4)]),(8,[(3,1,2),(1,5,0)]),(26,[(3,0,1)]),(8,[(1,1,2)]),(28,[(0,0,2),(1,5,3)]),(8,[(2,3,4),(1,5,0)]),(14,[(3,0,4),(1,1,3)]),(8,[(1,1,3),(0,5,4)]),(10,[(2,1,3)]),(16,[]),(14,[(1,1,3)]),(14,[(3,1,3)]),(13,[]),(17,[(0,1,3)]),(17,[(0,2,4)]),(17,[(0,0,1)]),(20,[(1,1,3)]),(24,[(1,2,3)]),(24,[(3,2,3)]),(27,[]),(28,[]),(29,[]),(14,[(3,0,4)]),(8,[(3,0,3)]),(28,[(1,0,1)]),(8,[(1,0,3)]),(30,[]),(31,[]),(14,[]),(32,[]),(14,[(0,0,4)]),(33,[]),(34,[]),(11,[(0,2,3)]),(14,[(3,1,3),(2,0,4)]),(17,[(0,2,3)]),(11,[(1,2,3)]),(28,[(1,0,4)]),(8,[(1,0,4)]),(27,[(0,2,3),(1,2,3)]),(14,[(3,1,3),(2,2,4)]),(8,[(0,3,4)]),(8,[(1,0,1)]),(35,[]),(11,[(2,0,2)]),(14,[(0,2,4)]),(36,[]),(8,[(1,0,2)]),(28,[(0,0,2)]),(8,[(3,0,2)]),(28,[(1,1,4)]),(8,[(1,3,4)]),(37,[]),(17,[(0,0,2),(0,0,1)]),(27,[(1,1,4),(0,2,3)]),(14,[(3,0,4),(0,0,4)]),(17,[(0,0,2),(0,1,3)]),(8,[(2,3,4)]),(14,[(0,0,4),(1,1,2)]),(14,[(0,0,4),(1,2,3)]),(17,[(3,0,2),(0,1,3)]),(8,[(3,3,4)]),(14,[(2,0,4),(1,1,3)]),(17,[(0,1,3),(3,5,2)]),(17,[(0,1,3),(3,5,0)]),(27,[(0,2,3)]),(38,[]),(14,[(1,1,2),(1,1,3)]),(27,[(1,0,1),(1,1,4)]),(17,[(0,0,1),(3,5,2)]),(11,[(0,0,3)]),(17,[(0,0,3)]),(27,[(1,2,3)]),(39,[]),(14,[(2,0,4)]),(14,[(1,1,2)]),(27,[(1,0,1)]),(14,[(1,2,3)]),(27,[(1,0,4)]),(17,[(2,3,4)]),(17,[(2,0,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,11,12,13,14,15,16,17,19,20,21,22,23,25,27,29,39,44,46,47,48,52,54,55,60,63],[1,2,3,4,5,6,7,8,10,18,24,32,35,36,37,38,40,41,43,45,49,50,51,53,56,59,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,2048,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,4194304,8388608,33554432,134217728,536870912,549755813888,17592186044416,70368744177664,140737488355328,281474976710656,4503599627370496,18014398509481984,36028797018963968,1152921504606846976,9223372036854775808]
def stop_QM : List Nat := [2,4,8,16,32,64,128,256,1024,262144,16777216,4294967296,34359738368,68719476736,137438953472,274877906944,1099511627776,2199023255552,8796093022208,35184372088832,562949953421312,1125899906842624,2251799813685248,9007199254740992,72057594037927936,576460752303423488,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 143 143 134217727 26 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656,18014398643699713,281474978807808,32768]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4398046511103]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[6,10,14,13,37,15,29,23,8,43,49,38,27,22,35,16],[30,25,80,26,2,54,90,7,51,42,44,56,39,31,78,12],[91,3,4,19,81,52,65,82,5,92,53,1,72,28,41,84],[73,21,36,110,48,79,32,64,71,100,17,40,60,95,58,187],[20,50,61,98,45,18,33,89,94,106,188,145,147,160,85,87],[132,146,148,166,167,173,183,186,62,75,77,0,155,165,184,34],[97,144,149,154,162,174,196,46,143,151,156,157,164,168,181,182],[185,192,195,197,198,199,203,119,133,150,152,153,161,163,169,171],[172,175,176,177,191,200,202,207,209,211,59,212,260,103,170,190],[193,194,208,247,306,334,113,128,158,159,178,189,201,204,210,234],[238,249,253,257,258,261,264,278,304,319,74,104,135,179,180,206],[57,213,214,219,221,232,233,236,237,240,241,245,246,248,250,251],[252,254,255,256,259,263,269,270,274,287,294,295,299,301,307,310],[315,318,333,335,342,205,215,218,222,223,224,225,227,229,230,231],[235,239,242,243,262,266,268,275,276,277,281,282,285,286,288,289],[290,292,293,297,298,300,303,305,311,312,314,321,336,337,338,339],[340,341,343,76,347,349,350,353,354,108,123]]
def stop_d_3 : List (List Nat) := [[w249,w250,w251,w8],[w65,w252,w253,w2],[w254,w255,w256,w139],[w254,w252,w0,w253],[w65,w252,w257,w2],[w254,w252,w257,w0],[w258,w0,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 7 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w260,w249,w2,w251,w8],[w260,w261,w249,w2,w3],[w260,w262,w2,w251,w8],[w260,w261,w262,w2,w3],[w260,w1,w2,w251,w139],[w14,w260,w1,w2,w251],[w263,w260,w1,w251,w8],[w260,w1,w2,w251,w264]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 2 [195887]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w265,w260,w1,w2,w251],[w260,w1,w2,w3,w266],[w260,w252,w1,w2,w3],[w252,w1,w2,w12,w251],[w267,w1,w2,w12,w251],[w263,w256,w1,w12,w264],[w252,w268,w1,w12,w3],[w256,w1,w250,w251,w264]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 1 [13]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w265,w256,w1,w250,w251],[w252,w0,w1,w2,w251],[w0,w269,w2,w264,w259],[w65,w256,w253,w2,w139],[w65,w252,w1,w2,w259],[w254,w255,w256,w3,w8],[w255,w256,w2,w29,w139],[w254,w256,w0,w253,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 9 [17991915021242702747,32907009]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w252,w0,w253,w2,w29],[w254,w252,w0,w1,w259],[w252,w0,w1,w2,w270],[w252,w0,w1,w2,w271],[w252,w0,w1,w2,w272],[w252,w0,w1,w2,w273],[w65,w257,w256,w2,w139],[w254,w257,w256,w0,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 7 [2238845050385724975,29168]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w274,w256,w0,w2,w29],[w252,w257,w0,w2,w29],[w252,w0,w1,w2,w275],[w252,w276,w0,w2,w3],[w277,w256,w1,w3,w139],[w14,w277,w256,w1,w3],[w32,w252,w1,w2,w251],[w32,w267,w1,w2,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 2 [7467295]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w65,w256,w1,w2,w264],[w254,w256,w0,w1,w264],[w252,w128,w1,w2,w251],[w129,w252,w1,w2,w251],[w278,w256,w0,w1,w264],[w256,w0,w269,w2,w264],[w252,w279,w1,w2,w251],[w252,w0,w280,w2,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 0 []) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_6 : List (List Nat) := [[w281,w252,w0,w2,w251],[w252,w0,w1,w282,w251],[w283,w252,w0,w1,w251],[w252,w256,w0,w284,w2],[w194,w256,w2,w29,w139],[w285,w252,w0,w1,w2],[w256,w1,w2,w286,w139],[w65,w252,w256,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_6 : LevelN true stop_T 4 stop_d_4_6 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 4 [4823215212]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_7 : List (List Nat) := [[w254,w252,w256,w0,w1],[w254,w128,w256,w1,w139],[w256,w1,w2,w287,w139],[w288,w256,w1,w2,w139],[w289,w252,w0,w1,w2],[w252,w0,w1,w2,w290],[w252,w256,w0,w97,w2],[w252,w0,w291,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_7 : LevelN true stop_T 4 stop_d_4_7 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 1 [1823]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_8 : List (List Nat) := [[w252,w0,w292,w1,w2],[w252,w256,w0,w231,w2],[w293,w294,w2,w29,w139],[w258,w0,w3,w8,w259],[w254,w255,w0,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_8 : LevelN true stop_T 4 stop_d_4_8 := levelStep_fast (nl := 7) (nx := stop_x_3) (decHints stop_P 3 [527628079]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_4 : List (List Nat) := (((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ stop_d_4_3)) ++ ((stop_d_4_4 ++ stop_d_4_5) ++ (stop_d_4_6 ++ (stop_d_4_7 ++ stop_d_4_8))))
set_option maxRecDepth 16384 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 stop_l_4_3)) (LevelN_append (LevelN_append stop_l_4_4 stop_l_4_5) (LevelN_append stop_l_4_6 (LevelN_append stop_l_4_7 stop_l_4_8))))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 69 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w254,w135,w0,w139,w259],[w260,w0,w1,w2,w251,w8],[w260,w0,w1,w2,w3,w295],[w260,w1,w2,w12,w251,w8],[w260,w1,w2,w12,w3,w295],[w260,w256,w249,w2,w3,w8],[w260,w262,w256,w2,w3,w8],[w260,w1,w2,w3,w251,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 19 [1070954960566381788,17307160732572323320,25422212767489]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w260,w1,w2,w251,w8],[w260,w261,w1,w2,w3],[w260,w256,w1,w2,w3,w139],[w14,w260,w256,w1,w2,w3],[w256,w1,w2,w12,w251,w139],[w14,w256,w1,w2,w12,w251],[w256,w1,w2,w12,w3,w264],[w263,w256,w1,w12,w251,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 34 [214073818157808943,7058882117924516600,2277550934151207036,9435357268615955697,3419059153693388668,15]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w256,w1,w2,w12,w251,w264],[w265,w256,w1,w2,w12,w251],[w256,w296,w2,w12,w3,w295],[w297,w256,w2,w12,w3,w295],[w298,w256,w1,w12,w3,w295],[w299,w256,w1,w2,w12,w3],[w256,w1,w2,w12,w3,w266],[w256,w5,w1,w12,w3,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 7 [18315879096762170943,56563]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w14,w256,w5,w1,w12,w3],[w256,w1,w2,w300,w3,w8],[w252,w256,w1,w2,w12,w3],[w256,w1,w2,w300,w3,w139],[w256,w267,w1,w2,w12,w3],[w252,w0,w1,w2,w48,w259],[w256,w0,w1,w2,w48,w264],[w252,w256,w0,w1,w2,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 10 [942080816753607665,855451]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w128,w256,w1,w2,w48,w139],[w293,w128,w1,w2,w48,w139],[w47,w0,w1,w201,w139,w259],[w301,w0,w1,w2,w139,w259],[w302,w0,w1,w2,w48,w259],[w302,w0,w1,w2,w303,w48],[w304,w0,w1,w2,w251,w8],[w148,w256,w0,w2,w251,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 1 [3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w252,w0,w1,w2,w251,w259],[w0,w267,w1,w2,w251,w259],[w293,w256,w1,w2,w251,w264],[w293,w265,w256,w1,w2,w251],[w256,w0,w1,w2,w251,w264],[w265,w256,w0,w1,w2,w251],[w0,w269,w2,w251,w8,w259],[w263,w0,w1,w2,w264,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 10 [2277666859234859789,351358770]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w293,w0,w1,w2,w251,w264],[w293,w265,w0,w1,w2,w251],[w285,w0,w1,w2,w139,w259],[w65,w256,w253,w2,w3,w8],[w65,w256,w1,w2,w139,w259],[w255,w256,w2,w3,w29,w8],[w254,w256,w0,w253,w3,w8],[w256,w0,w253,w2,w29,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 16 [11194030184652053283,17951209512868442431,2180591394]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w254,w256,w0,w1,w139,w259],[w252,w0,w1,w2,w29,w259],[w255,w104,w256,w2,w3,w8],[w255,w256,w1,w2,w3,w139],[w14,w255,w256,w1,w2,w3],[w256,w0,w1,w2,w270,w139],[w252,w0,w253,w1,w2,w3],[w252,w0,w1,w2,w75,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 16 [5717354899037270219,17924941835193520626,2448641844]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w305,w256,w1,w2,w3,w139],[w14,w305,w256,w1,w2,w3],[w256,w0,w1,w2,w271,w139],[w252,w0,w1,w306,w2,w3],[w252,w0,w307,w1,w2,w3],[w252,w256,w0,w1,w2,w3],[w256,w0,w1,w2,w273,w139],[w14,w256,w0,w1,w2,w273]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 5 [382561826534454111]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w256,w0,w1,w2,w273,w308],[w309,w256,w0,w1,w2,w273],[w65,w257,w256,w2,w3,w8],[w254,w257,w256,w0,w3,w8],[w257,w256,w0,w2,w29,w139],[w274,w256,w0,w1,w2,w3],[w252,w257,w0,w1,w2,w3],[w256,w0,w1,w2,w310,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 14 [3432571121612469583,7276180520655873266,91551055]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w311,w252,w0,w1,w2,w3],[w256,w0,w1,w2,w275,w139],[w14,w256,w0,w1,w2,w275],[w256,w0,w1,w2,w275,w312],[w313,w256,w0,w1,w2,w275],[w314,w256,w0,w1,w2,w3],[w252,w268,w0,w1,w2,w3],[w276,w256,w0,w2,w3,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 4 [16900762429519]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w14,w276,w256,w0,w2,w3],[w256,w0,w1,w2,w315,w139],[w316,w252,w0,w1,w2,w3],[w32,w316,w256,w1,w3,w139],[w14,w32,w316,w256,w1,w3],[w299,w256,w0,w1,w2,w251],[w256,w0,w1,w2,w266,w251],[w317,w261,w0,w1,w2,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 7 [17446720102681501453,33]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w32,w256,w1,w2,w251,w139],[w14,w32,w256,w1,w2,w251],[w32,w256,w1,w2,w3,w264],[w285,w0,w1,w2,w251,w8],[w65,w256,w1,w2,w251,w8],[w254,w256,w0,w1,w251,w8],[w256,w0,w1,w2,w29,w264],[w289,w0,w1,w2,w251,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 6 [18095237881940669247,50]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w256,w0,w1,w2,w75,w264],[w252,w0,w1,w2,w251,w8],[w129,w256,w1,w2,w251,w8],[w318,w0,w1,w2,w251,w139],[w252,w256,w0,w1,w2,w251],[w252,w0,w1,w2,w251,w139],[w252,w0,w1,w2,w251],[w128,w256,w1,w2,w251,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 9 [13974911670841037343,22535206959]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w129,w256,w1,w2,w251,w139],[w256,w0,w267,w1,w2,w251],[w0,w267,w1,w2,w251],[w252,w0,w1,w2,w3,w251],[w265,w317,w0,w1,w2,w251],[w261,w0,w1,w2,w251,w295],[w297,w256,w0,w2,w251,w8],[w297,w256,w0,w2,w251,w295]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 7 [2446356468098251807]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w32,w256,w1,w2,w251,w264],[w265,w32,w256,w1,w2,w251],[w278,w256,w0,w1,w251,w8],[w256,w0,w1,w2,w319,w264],[w256,w0,w1,w2,w251,w320],[w256,w0,w1,w321,w2,w251],[w322,w256,w0,w1,w2,w264],[w256,w0,w1,w2,w323,w264]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 5 [292648162588619583]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w256,w0,w269,w2,w251,w8],[w256,w0,w1,w2,w251,w324],[w256,w0,w1,w2,w325,w251],[w263,w256,w0,w1,w2,w264],[w236,w256,w0,w2,w251,w8],[w281,w256,w0,w2,w251,w8],[w283,w256,w0,w1,w251,w8],[w265,w256,w0,w1,w2,w264]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 3 [65228832527]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w252,w0,w1,w2,w251,w264],[w256,w279,w1,w2,w251,w264],[w129,w256,w1,w2,w251,w264],[w256,w0,w280,w2,w251,w264],[w281,w256,w0,w2,w251,w264],[w256,w0,w1,w282,w251,w264],[w283,w256,w0,w1,w251,w264],[w265,w0,w267,w1,w2,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 12 [17744064834162520175,4581555413055467349,22006]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w317,w252,w256,w0,w1,w2],[w317,w261,w256,w0,w284,w2],[w32,w297,w256,w2,w3,w8],[w32,w297,w256,w2,w3,w295],[w299,w32,w256,w1,w2,w3],[w65,w256,w1,w2,w3,w295],[w254,w256,w0,w1,w3,w295],[w317,w256,w0,w1,w2,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 6 [17523420346842477087,80]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w32,w256,w1,w2,w3,w266],[w129,w256,w1,w2,w3,w266],[w256,w0,w1,w2,w266,w75],[w90,w256,w0,w1,w2,w266],[w289,w261,w0,w1,w2,w3],[w326,w256,w0,w1,w2,w3],[w194,w256,w2,w3,w29,w8],[w194,w104,w256,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 4 [497993307407]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w194,w256,w1,w2,w3,w139],[w14,w194,w256,w1,w2,w3],[w256,w0,w1,w2,w195,w139],[w256,w0,w5,w2,w29,w139],[w256,w0,w1,w2,w107,w139],[w285,w256,w0,w1,w2,w139],[w256,w1,w2,w3,w286,w8],[w65,w256,w1,w2,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 26 [8453657190361986879,8941197708538399535,4589719571267641105,22217]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w254,w256,w0,w1,w139],[w252,w256,w0,w1,w2,w29],[w32,w256,w1,w2,w29,w139],[w128,w256,w1,w2,w29,w139],[w256,w0,w130,w2,w29,w139],[w289,w256,w0,w1,w2,w139],[w252,w256,w0,w1,w2,w75],[w128,w256,w1,w2,w75,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 25 [17699980789321923708,8430116519732199218,5727478090172726063,12368230065403]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w256,w0,w1,w201,w75,w139],[w252,w128,w256,w1,w2,w3],[w129,w252,w256,w1,w2,w3],[w14,w252,w256,w0,w1,w2],[w265,w252,w256,w0,w1,w2],[w327,w252,w0,w1,w2,w3],[w32,w252,w256,w1,w2,w3],[w4,w252,w256,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 11 [946304836277326835,45619802943]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w18,w252,w256,w0,w1,w2],[w90,w252,w256,w0,w1,w2],[w128,w256,w1,w2,w26,w139],[w328,w256,w1,w2,w3,w139],[w32,w256,w1,w201,w3,w139],[w32,w256,w267,w1,w2,w3],[w293,w0,w1,w2,w195,w139],[w293,w0,w5,w2,w29,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 6 [487584029286397055]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_24 : List (List Nat) := [[w293,w0,w1,w2,w107,w139],[w293,w254,w0,w1,w139],[w293,w0,w130,w2,w29,w139],[w293,w0,w1,w201,w75,w139],[w293,w294,w1,w2,w3,w139],[w194,w0,w2,w29,w139,w259],[w329,w0,w2,w29,w139,w259],[w254,w0,w5,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_24 : LevelN true stop_T 5 stop_d_5_24 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 30 [14830308175083535723,959219401864169142,12682626726011289452,17440551914673]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_25 : List (List Nat) := [[w65,w0,w253,w2,w139,w259],[w65,w128,w1,w2,w139,w259],[w254,w255,w0,w3,w8,w259],[w255,w0,w2,w29,w139,w259],[w254,w0,w253,w139,w259],[w254,w0,w1,w330,w139,w259],[w254,w128,w0,w1,w139,w259],[w254,w0,w1,w331,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_25 : LevelN true stop_T 5 stop_d_5_25 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 21 [3307033280204320667,5749913640596811675,13424982871458546174,12]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_26 : List (List Nat) := [[w288,w0,w1,w2,w139,w259],[w294,w0,w2,w29,w139,w259],[w332,w0,w2,w29,w139,w259],[w121,w128,w1,w2,w139,w259],[w0,w307,w1,w2,w272,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_26 : LevelN true stop_T 5 stop_d_5_26 := levelStep_fast (nl := 69) (nx := stop_x_4) (decHints stop_P 4 [296307635442]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5))) ++ ((stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)) ++ ((stop_d_5_9 ++ stop_d_5_10) ++ (stop_d_5_11 ++ stop_d_5_12)))) ++ (((stop_d_5_13 ++ (stop_d_5_14 ++ stop_d_5_15)) ++ ((stop_d_5_16 ++ stop_d_5_17) ++ (stop_d_5_18 ++ stop_d_5_19))) ++ ((stop_d_5_20 ++ (stop_d_5_21 ++ stop_d_5_22)) ++ ((stop_d_5_23 ++ stop_d_5_24) ++ (stop_d_5_25 ++ stop_d_5_26)))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5))) (LevelN_append (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)) (LevelN_append (LevelN_append stop_l_5_9 stop_l_5_10) (LevelN_append stop_l_5_11 stop_l_5_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_13 (LevelN_append stop_l_5_14 stop_l_5_15)) (LevelN_append (LevelN_append stop_l_5_16 stop_l_5_17) (LevelN_append stop_l_5_18 stop_l_5_19))) (LevelN_append (LevelN_append stop_l_5_20 (LevelN_append stop_l_5_21 stop_l_5_22)) (LevelN_append (LevelN_append stop_l_5_23 stop_l_5_24) (LevelN_append stop_l_5_25 stop_l_5_26)))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 213 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w0,w1,w2,w79,w139,w259],[w333,w0,w1,w2,w3,w139,w259],[w14,w333,w0,w1,w2,w3,w259],[w135,w256,w0,w1,w2,w3,w139],[w14,w135,w256,w0,w1,w2,w3],[w293,w135,w0,w1,w2,w3,w139],[w293,w14,w135,w0,w1,w2,w3],[w254,w135,w0,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 35 [12703285505912687394,13676804787507978673,12876571644357950921,221232386]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w135,w0,w2,w29,w139,w259],[w0,w1,w6,w2,w251,w8,w259],[w334,w0,w1,w2,w3,w8],[w335,w0,w2,w3,w8,w259],[w256,w0,w1,w203,w3,w8],[w293,w0,w1,w203,w3,w8],[w0,w1,w2,w86,w139,w259],[w0,w336,w1,w2,w3,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 94 [14753173014327380736,3388606879865024781,13061702512760893693,16149392594228655376,13961921392007277441,7735026162351807569,7722281839509573131,13019907394848374123,12803957087717473972,1633]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w14,w0,w336,w1,w2,w3,w259],[w0,w336,w1,w2,w3,w139],[w14,w0,w336,w1,w2,w3],[w0,w1,w2,w189,w139,w259],[w337,w0,w1,w2,w3,w139,w259],[w14,w337,w0,w1,w2,w3,w259],[w17,w256,w0,w1,w2,w3,w139],[w14,w17,w256,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 36 [1537633324887251385,7812702239651023953,8559670973795344896,101611]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w293,w17,w0,w1,w2,w3,w139],[w293,w14,w17,w0,w1,w2,w3],[w0,w1,w2,w12,w251,w8,w259],[w260,w256,w0,w1,w2,w3,w8],[w256,w0,w1,w2,w12,w251,w8],[w256,w0,w1,w2,w12,w3,w295],[w256,w1,w2,w12,w3,w139,w259],[w14,w256,w1,w2,w12,w3,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 31 [18109334551291272044,9295991164304945332,1084101006138421003,5256113665754]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w260,w256,w1,w2,w12,w3,w8],[w260,w256,w1,w2,w3,w8],[w256,w1,w2,w12,w3,w251,w8],[w256,w1,w2,w12,w251,w8],[w317,w256,w1,w2,w12,w8],[w256,w1,w2,w12,w3,w8,w295],[w256,w1,w2,w12,w3,w295],[w261,w256,w1,w2,w12,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 119 [2268902686063595308,3418778646143434422,8973471204139732471,1765843037415507912,16426931339089907519,1170921545837321373,9838634409268476040,2449500619930304559,9840005016355199133,8943071342621322605,5693385633130739848,4540739272595510001,4546520717909366801,6383503503]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w256,w5,w1,w12,w3,w8],[w81,w256,w1,w12,w3,w8],[w256,w1,w2,w12,w3,w8,w139],[w256,w1,w2,w12,w3,w139],[w14,w256,w1,w2,w12,w3],[w0,w5,w1,w12,w3,w139,w259],[w14,w0,w5,w1,w12,w3,w259],[w0,w1,w306,w12,w3,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 83 [14395687939360286748,8970045600549028545,10096081407753451551,3417390955348592780,1085688532272474048,4583840880822034682,11599546161368610032,17374521633340751083,3393514599924699460,9363284395363006943,171115533168860]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w14,w0,w1,w306,w12,w3,w259],[w0,w1,w2,w338,w139,w259],[w339,w14,w0,w1,w2,w259],[w0,w1,w2,w300,w3,w8,w259],[w0,w1,w2,w300,w3,w139,w259],[w256,w0,w1,w2,w48,w139,w259],[w256,w0,w1,w2,w251,w48,w8],[w256,w0,w1,w2,w3,w48,w295]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 28 [16241688553801731212,12227596476408538099,11671564555294668111]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w256,w0,w1,w2,w48,w139],[w293,w0,w1,w2,w48,w139],[w194,w1,w2,w3,w48,w8,w259],[w340,w0,w1,w2,w3,w8,w259],[w47,w0,w5,w1,w3,w8,w259],[w255,w1,w2,w3,w48,w8,w259],[w341,w0,w1,w2,w3,w8,w259],[w47,w0,w1,w2,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 72 [1886904867257783823,17984774733141342060,6986788830070032224,12760755003992748407,12739464591717461014,477380049353916,14321753788683850011,118194551990]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w0,w1,w306,w2,w48,w139,w259],[w128,w0,w1,w2,w48,w139,w259],[w128,w1,w2,w48,w139,w259],[w129,w1,w2,w48,w139,w259],[w0,w1,w201,w2,w48,w139,w259],[w0,w1,w2,w303,w48,w139,w259],[w0,w1,w2,w303,w48,w139],[w342,w0,w1,w2,w48,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 58 [12759602983406223313,6850214993490748596,13218476188776432895,4032042596418278676,1258210055145591115,22775161622859]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w0,w1,w2,w48,w331,w139,w259],[w0,w1,w2,w3,w303,w343],[w344,w0,w1,w2,w3,w303],[w148,w256,w0,w2,w3,w8,w259],[w256,w0,w1,w2,w251,w8,w136],[w304,w256,w0,w1,w2,w3,w8],[w256,w0,w345,w2,w3,w8],[w148,w256,w0,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 52 [1246108633523239347,4578774357067936147,10021409943992922307,4546578655107821761,22862173012]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w293,w0,w345,w2,w3,w8],[w293,w148,w0,w2,w3,w8],[w256,w0,w1,w2,w251,w139,w259],[w14,w256,w0,w1,w2,w251,w259],[w256,w0,w1,w2,w3,w264,w259],[w0,w1,w2,w251,w295,w259],[w261,w0,w1,w2,w251,w259],[w256,w0,w1,w2,w251,w264,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 44 [13308677021382521227,2254932784215447734,15225400561834615035,2182894402189638064,12822604912273341195,1343]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w265,w256,w0,w1,w2,w251,w259],[w0,w1,w2,w251,w139,w259],[w14,w0,w1,w2,w251,w259],[w256,w0,w1,w2,w251,w8],[w0,w1,w2,w33,w251,w8,w259],[w322,w0,w1,w2,w251,w8,w259],[w263,w0,w1,w2,w251,w8,w259],[w0,w1,w2,w251,w264,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 65 [17819418963276256047,8603199882416291936,8635427111969180491,4681636620552099799,5407704935132610319,17586357856377369983,16479901451461282708,4934450]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w265,w0,w1,w2,w251,w259],[w317,w261,w0,w1,w2,w259],[w297,w256,w0,w2,w3,w8,w259],[w297,w256,w0,w2,w3,w295,w259],[w299,w256,w0,w1,w2,w3,w259],[w256,w0,w1,w2,w3,w266,w259],[w285,w0,w1,w2,w3,w8,w259],[w65,w256,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 45 [957942238438956619,12741722191300719422,4410353017581514963,950493415417276811,6223715974818112013,1855]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w256,w0,w253,w2,w3,w29,w8],[w254,w256,w0,w1,w3,w8,w259],[w256,w0,w1,w2,w29,w139,w259],[w255,w256,w1,w2,w3,w8],[w256,w0,w1,w2,w3,w270,w8],[w256,w0,w253,w1,w2,w3,w139],[w14,w256,w0,w253,w1,w2,w3],[w346,w256,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 74 [12707913467980806959,11814494330043452164,15813257936611770571,13889014064220166463,18426511118353268968,18104387976111586226,10662033503638122534,4276388576188740592,6147630474512807227]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w256,w0,w1,w2,w75,w139,w259],[w347,w0,w1,w2,w3,w8,w259],[w236,w256,w0,w2,w3,w8,w259],[w305,w256,w1,w2,w3,w8],[w256,w0,w1,w2,w3,w271,w8],[w256,w0,w1,w306,w2,w3,w139],[w14,w256,w0,w1,w306,w2,w3],[w252,w0,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 44 [10020780592565202203,13911068688013537355,6900906489280704968,18181008842023752951,2938421860569534368,53539110]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w129,w256,w1,w2,w3,w8,w259],[w318,w0,w1,w2,w3,w139,w259],[w252,w256,w0,w1,w2,w3,w259],[w252,w0,w1,w2,w3,w139,w259],[w252,w0,w1,w2,w3,w259],[w128,w256,w1,w2,w3,w139,w259],[w129,w256,w1,w2,w3,w139,w259],[w256,w0,w1,w2,w3,w331,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 45 [15049656874337121460,3904891413481862688,11885228523294883407,15235410667052375821,12741610901121741024,35636]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w256,w0,w267,w1,w2,w3,w259],[w256,w0,w1,w2,w3,w273,w8],[w256,w0,w1,w2,w273,w8],[w257,w256,w0,w2,w3,w29,w8],[w104,w257,w256,w0,w2,w3,w8],[w257,w256,w0,w1,w2,w3,w139],[w14,w257,w256,w0,w1,w2,w3],[w256,w0,w1,w348,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 57 [8644237216672068342,11495503175449525139,18001133430771617275,8538742374673186761,4581154751626677747,13059096788059256827,17677126736926167987,349440]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w256,w0,w1,w2,w349,w8],[w256,w0,w1,w2,w3,w310,w8],[w311,w256,w0,w1,w2,w3,w139],[w14,w311,w256,w0,w1,w2,w3],[w256,w0,w1,w2,w3,w275,w8],[w256,w0,w1,w2,w275,w8],[w268,w256,w0,w1,w2,w3,w139],[w14,w268,w256,w0,w1,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 43 [11193002236881365819,12680446186799225333,13962200870229883184,9196285506419035633,6887025219363278323,147262199]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w256,w0,w1,w2,w350,w3,w139],[w14,w256,w0,w1,w2,w350,w3],[w256,w0,w351,w2,w3,w8],[w276,w256,w0,w2,w3,w8],[w256,w0,w1,w2,w3,w315,w8],[w316,w256,w0,w1,w2,w3,w139],[w14,w316,w256,w0,w1,w2,w3],[w256,w0,w1,w2,w3,w251,w295]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 45 [9566081525330074127,14808368958671444075,12102490766350336488,18122338112430783645,4680184444728164678,605311]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w261,w256,w0,w1,w2,w3,w251],[w32,w256,w1,w2,w3,w251,w8],[w256,w0,w1,w2,w251,w29,w8],[w256,w0,w1,w2,w251,w75,w8],[w256,w0,w1,w2,w251,w8,w139],[w256,w0,w1,w2,w251,w139],[w14,w256,w0,w1,w2,w251,w8],[w14,w256,w0,w1,w2,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 64 [7707582487491313023,10011703935988399743,2024632533690289656,6987781700514805855,10324770491964290575,17766550356196554485,11461451016691275128,1095484084194963939,9219703481274986740,14]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w256,w0,w1,w2,w3,w251,w264],[w256,w0,w1,w2,w3,w264],[w265,w256,w0,w1,w2,w3,w251],[w256,w0,w1,w2,w251,w8,w295],[w256,w0,w1,w2,w251,w295],[w261,w256,w0,w1,w2,w251,w8],[w261,w256,w0,w1,w2,w251],[w32,w256,w1,w2,w251,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 65 [3751388107270756083,3691297994331598943,4431328970192138383,3509353520758651279,4681965755985949619,1099146252208439055,9045626564182586303,12175629849910054411,2927]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w9,w256,w0,w1,w2,w251,w8],[w256,w0,w1,w2,w33,w251,w8],[w256,w0,w1,w2,w251,w319,w8],[w322,w256,w0,w1,w2,w251,w8],[w256,w0,w1,w2,w251,w8,w68],[w104,w256,w0,w1,w2,w251,w8],[w256,w0,w1,w2,w251,w323,w8],[w263,w256,w0,w1,w2,w251,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 18 [16107316531132776671,10356866278557939969,16072485181760411899,61077179720396817]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w256,w0,w1,w2,w251,w8,w46],[w64,w256,w0,w1,w2,w251,w8],[w256,w0,w1,w2,w352,w251,w8],[w256,w0,w1,w2,w251,w8,w264],[w256,w0,w1,w2,w251,w264],[w353,w256,w0,w1,w2,w251,w8],[w265,w256,w0,w1,w2,w251,w8],[w265,w256,w0,w1,w2,w251]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 48 [7417624917572366092,17672062259994406668,17829593823254098836,12646422160864874469,18091486420682124031,17361868874642722760,9868160594727730287,17744114310843922543,12571939278640]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w317,w256,w0,w1,w2,w295],[w317,w261,w256,w0,w1,w2],[w32,w317,w256,w1,w2,w8],[w32,w256,w1,w2,w3,w8,w295],[w256,w0,w296,w2,w3,w8],[w297,w256,w0,w2,w3,w8],[w32,w256,w1,w2,w3,w295],[w256,w0,w1,w2,w33,w3,w295]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 82 [9814205173967238067,4319995956746424115,9816453260545700620,9717042547898564024,13024129711600053869,12686359709392881848,12031006543492133695,13382540077415337781,6625973163474714848,840826751]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w256,w0,w1,w2,w3,w29,w295],[w256,w0,w296,w2,w3,w295],[w297,w256,w0,w1,w2,w3,w295],[w297,w256,w0,w2,w3,w295],[w256,w0,w1,w2,w3,w75,w295],[w298,w256,w0,w1,w2,w3,w295],[w299,w256,w0,w1,w2,w3],[w256,w0,w1,w2,w3,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 62 [10055140453197987595,14054682141299622668,11166878355205927728,9652117523305550067,17566283447553069647,10365034271057501971,17352669114907254591,11238943224532795933,153]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w317,w261,w256,w0,w1,w2,w3],[w32,w261,w256,w1,w2,w3],[w261,w256,w0,w1,w2,w3,w75],[w90,w261,w256,w0,w1,w2,w3],[w194,w256,w1,w2,w3,w8],[w256,w0,w1,w2,w3,w195,w8],[w256,w0,w5,w2,w3,w29,w8],[w256,w0,w5,w1,w2,w3,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 64 [17514491188849119327,13879961839861221462,13770305310474930119,18098634964068536218,2198259075673276683,16293460225696987932,12881033582584724415,13799587534949708466,5857148]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w14,w256,w0,w5,w1,w2,w3],[w256,w0,w1,w2,w3,w107,w8],[w81,w256,w0,w1,w2,w3,w139],[w14,w81,w256,w0,w1,w2,w3],[w354,w256,w1,w2,w3,w8],[w285,w256,w0,w1,w2,w3,w8],[w111,w256,w1,w2,w3,w8],[w65,w256,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 68 [11473471004183877361,6395440586824183155,6147430349582927240,4913954207283771220,17389817679387871428,17698317441455969053,6097615865391084938,5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w256,w0,w1,w224,w3,w8],[w254,w256,w0,w1,w3,w8],[w256,w0,w1,w2,w29,w139],[w355,w256,w0,w1,w2,w3,w8],[w289,w256,w0,w1,w2,w3,w8],[w256,w0,w1,w2,w75,w8,w139],[w256,w0,w1,w2,w75,w139],[w356,w256,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 102 [14395001676694390456,1005932153395948375,5833659829930685775,16092918354741124543,16130871107883955249,18289046936140208433,13787424279613633941,1869433098999273885,2159136056301859295,1260019241939656643,11055465135787656863,30801205182120260]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w347,w256,w0,w1,w2,w3,w8],[w256,w0,w235,w2,w3,w8],[w236,w256,w0,w2,w3,w8],[w357,w256,w1,w2,w3,w8],[w252,w256,w0,w1,w2,w3,w8],[w128,w256,w1,w2,w3,w8],[w129,w256,w1,w2,w3,w8],[w318,w256,w0,w1,w2,w3,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 73 [13889999314391087289,1096005245344102343,14067147454782359493,4832136516991009591,858834584299161796,1260034910418165555,429980176239257329,911]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w252,w256,w0,w1,w2,w3,w139],[w252,w256,w0,w1,w2,w3],[w128,w256,w0,w1,w2,w3,w139],[w128,w256,w1,w2,w3,w139],[w129,w256,w1,w2,w3,w139],[w256,w0,w130,w1,w2,w3,w139],[w256,w0,w1,w201,w2,w3,w139],[w132,w256,w0,w1,w2,w3,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 92 [14917080796764926875,16785143466809368048,11499924953301786105,8573005724924193534,6061268198046843359,8367123780696144431,3913480209554026975,10672961636970116075,13764159291580694195,16964369213667319615,4449784251821583121,4746771303909888876,16978850349923442170,7105943]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w256,w0,w267,w1,w2,w3],[w293,w0,w1,w2,w3,w195,w8],[w293,w0,w5,w2,w3,w29,w8],[w293,w0,w5,w1,w2,w3,w139],[w293,w14,w0,w5,w1,w2,w3],[w293,w106,w1,w2,w3,w8],[w293,w0,w1,w2,w3,w107,w8],[w293,w81,w0,w1,w2,w3,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 40 [4075645456984518879,4484531756144474223,17994026371272646507,3156227375060970405,7718803291904360671,13382621407372818591,6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w293,w14,w81,w0,w1,w2,w3],[w293,w0,w1,w224,w3,w8],[w293,w254,w0,w1,w3,w8],[w293,w0,w1,w2,w29,w139],[w293,w0,w1,w2,w75,w8,w139],[w293,w0,w1,w2,w75,w139],[w293,w59,w1,w2,w3,w8],[w293,w0,w235,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 81 [1005781420110024945,5704922693459783508,12877676665296087903,15810848688908449458,1638692023968839351,16623577441812325873,9057040100134139584,7715188897246665691,10024949839854017387,17503437361872234673,25613]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w293,w236,w0,w2,w3,w8],[w293,w128,w0,w1,w2,w3,w139],[w293,w0,w130,w1,w2,w3,w139],[w293,w0,w1,w201,w2,w3,w139],[w293,w132,w0,w1,w2,w3,w139],[w358,w0,w1,w2,w3,w139,w259],[w359,w128,w1,w2,w3,w139,w259],[w194,w0,w2,w3,w29,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 29 [3942541627268754315,17996319033283375612,246600339671481388,399208783837]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w194,w0,w1,w2,w3,w139,w259],[w14,w194,w0,w1,w2,w3,w259],[w0,w1,w2,w195,w139,w259],[w329,w0,w2,w3,w29,w8,w259],[w329,w0,w1,w2,w3,w139,w259],[w14,w329,w0,w1,w2,w3,w259],[w254,w0,w5,w3,w8,w259],[w0,w5,w2,w29,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 67 [6727528744550182941,5414023828497094384,14985435722510508544,1020959219008630006,18208063872417361709,747480950196984924,121604676315188400,970607868319]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w0,w1,w2,w107,w139,w259],[w65,w0,w253,w2,w3,w8,w259],[w65,w0,w1,w2,w139,w259],[w255,w0,w2,w3,w29,w8,w259],[w254,w0,w253,w3,w8,w259],[w0,w253,w2,w29,w139,w259],[w254,w0,w1,w2,w139,w259],[w254,w0,w1,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 159 [2453538891021488331,7348104810676347083,14920736805148952527,4544559862620623128,12884935905954056695,8044869266024936185,17651928649163977439,5899657240372826112,11181817593771577098,2277960481464171696,7637345504054031,1953273639762714395,15123256812036189404,18238449409632975887,11093175587095452443,13822035791198243611,13022949000472367057,2089632627876429252,5457502795474329820,19453]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w128,w0,w1,w2,w29,w139,w259],[w0,w130,w2,w29,w139,w259],[w132,w0,w1,w2,w29,w139,w259],[w0,w1,w2,w29,w331,w139,w259],[w255,w0,w1,w2,w3,w139,w259],[w14,w255,w0,w1,w2,w3,w259],[w0,w1,w2,w270,w139,w259],[w121,w0,w1,w2,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 79 [9592100680011546827,6480787477608857535,14770874392768197327,12739306531279646720,13380840649769336060,14390642149754385660,338383166397068276,300490061912859,2147965307523633697,17]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w128,w0,w1,w2,w75,w139,w259],[w0,w1,w201,w75,w139,w259],[w132,w0,w1,w75,w139,w259],[w0,w1,w2,w75,w331,w139,w259],[w305,w0,w1,w2,w3,w139,w259],[w14,w305,w0,w1,w2,w3,w259],[w0,w1,w2,w271,w139,w259],[w128,w0,w1,w2,w26,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 48 [4395072787380645147,13170436378176723763,14193571738440892849,13641140994643905200,2644939424817881101,155312033]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w360,w0,w1,w2,w3,w139,w259],[w0,w307,w1,w2,w3,w139,w259],[w0,w307,w1,w2,w3,w139],[w294,w0,w1,w2,w3,w139,w259],[w332,w0,w1,w2,w3,w139,w259],[w328,w0,w1,w2,w3,w139,w259],[w32,w0,w1,w201,w3,w139,w259],[w361,w0,w1,w2,w3,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 29 [3899537945156178507,17442744187396968243,4746549696361783116,773596691642]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w362,w0,w1,w201,w3,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 213) (nx := stop_x_5) (decHints stop_P 0 []) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)))) ++ (((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ (stop_d_6_12 ++ stop_d_6_13))) ++ ((stop_d_6_14 ++ stop_d_6_15) ++ (stop_d_6_16 ++ (stop_d_6_17 ++ stop_d_6_18))))) ++ ((((stop_d_6_19 ++ stop_d_6_20) ++ (stop_d_6_21 ++ (stop_d_6_22 ++ stop_d_6_23))) ++ ((stop_d_6_24 ++ stop_d_6_25) ++ (stop_d_6_26 ++ (stop_d_6_27 ++ stop_d_6_28)))) ++ (((stop_d_6_29 ++ stop_d_6_30) ++ (stop_d_6_31 ++ (stop_d_6_32 ++ stop_d_6_33))) ++ ((stop_d_6_34 ++ stop_d_6_35) ++ (stop_d_6_36 ++ (stop_d_6_37 ++ stop_d_6_38))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 (LevelN_append stop_l_6_12 stop_l_6_13))) (LevelN_append (LevelN_append stop_l_6_14 stop_l_6_15) (LevelN_append stop_l_6_16 (LevelN_append stop_l_6_17 stop_l_6_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_19 stop_l_6_20) (LevelN_append stop_l_6_21 (LevelN_append stop_l_6_22 stop_l_6_23))) (LevelN_append (LevelN_append stop_l_6_24 stop_l_6_25) (LevelN_append stop_l_6_26 (LevelN_append stop_l_6_27 stop_l_6_28)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_29 stop_l_6_30) (LevelN_append stop_l_6_31 (LevelN_append stop_l_6_32 stop_l_6_33))) (LevelN_append (LevelN_append stop_l_6_34 stop_l_6_35) (LevelN_append stop_l_6_36 (LevelN_append stop_l_6_37 stop_l_6_38))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 305 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w1,w2,w3,w79,w8,w259],[w333,w0,w1,w2,w3,w8,w259],[w135,w0,w6,w2,w3,w8,w259],[w135,w256,w0,w1,w2,w3,w8],[w293,w135,w0,w1,w2,w3,w8],[w135,w0,w2,w3,w29,w8,w259],[w135,w0,w1,w2,w3,w139,w259],[w14,w135,w0,w1,w2,w3,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 277 [144118223577679024,17631780565020686258,12989426082041757906,11285030741795161092,12352473029361840763,877225609247001515,552159580728332,795777223734718475,5742898834219995393,14347496633419257172,863299196449030066,18098653033991065886,4662371263016205100,1255214697947007755,805189695096966411,3104869864858759579,32359860159720491,13907895962923314477,13618900936959197890,2146823597427002927,12835273433751399709,27859123848393532,8211785930702179504,914453929024031920,3112722622755056,12330858508611058433,3391756976691039308,43783]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w256,w0,w1,w6,w2,w3,w8,w259],[w256,w0,w1,w6,w2,w3,w8],[w293,w0,w1,w6,w2,w3,w8],[w0,w5,w6,w2,w3,w8,w259],[w0,w253,w6,w2,w3,w8,w259],[w83,w0,w1,w2,w3,w8,w259],[w0,w1,w363,w2,w3,w8,w259],[w0,w1,w363,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 242 [1608030323549007883,1449970254817195039,3410402516167488779,5959760603421954324,6165807725358003484,1004656708635284511,1347105613575826309,12775985550728435377,12876190655322364690,36856021111212722,16148500896115593051,811197890783391924,1089590025689347504,12685427507894435904,7148936651459375339,12876548967614923932,1418987113086124033,11285030203849708575,4251517674990862971,266066357374859307,3103737999349005086,3110645792329768449,3103507993595026952,253976]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w0,w1,w203,w3,w8,w259],[w0,w1,w364,w2,w3,w8,w259],[w42,w256,w0,w1,w2,w3,w8],[w293,w42,w0,w1,w2,w3,w8],[w81,w42,w0,w2,w3,w8,w259],[w0,w1,w2,w3,w86,w8,w259],[w0,w336,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 271 [2163892427876053728,795750616551676939,16166618665928658735,611231389248243641,13018511267180431486,864831883191204672,7061687894624677888,18113394435256929484,6274343060881191397,5814346590295767413,5959681966865713931,7732881444594603285,5578670284378672651,7754058348389690189,7715065381994470251,3128606724562037771,9435088959698987883,13236080039299244049,2310605122954246149,12826847698728431648,72541042933805061,12992522306780675915,4948069639791853636,2644935125151546283,4348988136516013254,3600036353538735147,253723874229]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w336,w1,w2,w3,w8],[w88,w256,w0,w1,w2,w3,w8],[w293,w88,w0,w1,w2,w3,w8],[w365,w88,w0,w2,w3,w8,w259],[w88,w0,w1,w2,w3,w139,w259],[w14,w88,w0,w1,w2,w3,w259],[w0,w1,w2,w3,w189,w8,w259],[w337,w0,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 297 [4329466351348290619,6173060793728570033,15352196343546985643,6536318535462753595,3104453674960376110,1247238857528660284,1347133832655068940,12768260272517199644,12777082750455824575,5697932170262197586,1239038265307247088,1851519396467118257,12685234884972342094,14988759869726669824,12817260122783007699,4543201965143497996,14533376252086198272,3573549524367803,12682360764809071361,1152940614543764492,5481197416010069456,12758697818695528718,3148785020834982666,13509526793071831851,10589284403420801970,15434788165753303567,12685157683481064514,14727416517682809786,436271588325177036,2663799682742903007,319]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w17,w256,w0,w1,w2,w3,w8],[w293,w17,w0,w1,w2,w3,w8],[w17,w0,w1,w2,w3,w139,w259],[w14,w17,w0,w1,w2,w3,w259],[w256,w0,w1,w2,w12,w3,w8,w259],[w256,w0,w1,w2,w12,w3,w8],[w256,w1,w2,w12,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 245 [13069359157370373148,5587053536835498271,17405546265183788075,800656345644146466,7713418186175761675,12797835048016489323,12794995720032295096,15119216795110650034,1111300393288076465,3723669991800673010,13970678758434909532,4364535799125647606,3412985991268844047,13102609654162350949,2860365368509771783,9363517787152862331,17874563672320164415,13745528228515231245,17928480390544379586,3176532984072556853,1264539659111830209,6895770529541331409,16974376502469692497,1290366538557669057,14468034723907121025,6980447213798215361,11743733150404320965,142855320235421]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w256,w1,w2,w12,w3,w8],[w293,w0,w1,w2,w12,w3,w8],[w359,w1,w2,w12,w3,w8,w259],[w0,w5,w1,w12,w3,w8,w259],[w81,w0,w1,w12,w3,w8,w259],[w0,w1,w306,w12,w3,w8,w259],[w0,w1,w2,w3,w338,w8,w259],[w339,w0,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 265 [14467759659497259720,9581923703422513608,3743475432702185311,3421746920601960216,68338851383525827,14542379112421573021,16940801805919049431,15280460493900477409,13974086137747926046,12762307109259922713,2212078766856966390,13959957373846753723,1348846096644542158,8875234817094890516,12804217717694934139,3171010985355227845,18378957171814243163,13487185474495429382,17488250786960620288,3112814377843779085,1945603808830692139,1048298007908048155,13029113514079096556,10733308561574511025,17402174058443485665,14538007819537609088,770884898767782217,13128944071802038960,9292261657396819012,387054547844012827]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w0,w1,w2,w366,w12,w3,w8],[w367,w0,w1,w2,w12,w3,w8],[w0,w1,w2,w12,w3,w8,w139,w259],[w0,w1,w2,w12,w3,w139,w259],[w14,w0,w1,w2,w12,w3,w259],[w368,w0,w1,w2,w12,w3,w8,w259],[w256,w0,w1,w2,w3,w48,w8,w259],[w256,w0,w1,w2,w3,w48,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 214 [12880824816945402289,17084625976786227905,15065080811847019329,13974085922999561246,13912395172401978137,2212078766856966386,17379784545097880895,11672961983142018160,12739519998083382303,17415896748849617932,1733714298616864069,1112669202964496162,7015888021236922807,18027649711280689505,6701649478789566784,17874524284080705373,14177697566717579861,12987125381357883892,5147820188298287908,4588074794413579028,5863606961982058777,10915106015291314460,2321]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w293,w0,w1,w2,w3,w48,w8],[w0,w5,w1,w2,w3,w48,w8,w259],[w0,w253,w1,w2,w3,w48,w8,w259],[w47,w0,w1,w2,w3,w8,w259],[w0,w1,w306,w2,w3,w48,w8,w259],[w0,w1,w2,w48,w8,w139,w259],[w0,w1,w2,w48,w139,w259],[w0,w1,w2,w3,w303,w48,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 230 [1692711172529043419,12762306210960583531,11885470122542961878,12733078786176120033,2806065793328215994,13599376268739654219,12682166975068289859,3702728256040319665,12966622750864329158,13006144885161138971,5762069512960913841,1153451069261628348,6994478463283040416,9052693893683963414,2459365716504140925,18099745838855419743,486612073617355171,17350973038983708892,17617919110100205664,7809513111226723044,1087196023637022283,2646534361011288054,522343796748383]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w0,w1,w2,w3,w303,w48,w8],[w0,w1,w2,w3,w303,w8,w259],[w0,w1,w2,w3,w303,w8],[w342,w0,w1,w2,w3,w48,w8],[w0,w1,w2,w3,w369,w8,w259],[w51,w256,w0,w1,w2,w3,w8],[w293,w51,w0,w1,w2,w3,w8],[w51,w0,w5,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 263 [1348006944188100983,13219893493347168945,15787126756581094429,14390649336825055921,13196318480610740153,4278955646083270643,3184380362327002828,15813315255193481557,6030855718444327284,13270765728978769164,1650452775184708370,13193806239882874355,16256613108646665661,1928298284400579265,13741648099539415468,3010579143234095805,14288597672470188619,6897112490284117196,3717473796508208821,858792297708047801,15816006050076813079,16963770119020588078,10082171014450506507,14533425779300546225,16116984164350671562,3199712096]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w51,w81,w0,w1,w2,w3,w8,w259],[w256,w0,w1,w2,w3,w8,w136,w259],[w256,w0,w1,w2,w3,w8,w136],[w293,w0,w1,w2,w3,w8,w136],[w0,w345,w2,w3,w8,w259],[w148,w0,w2,w3,w8,w259],[w101,w0,w1,w2,w3,w8,w259],[w137,w256,w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 249 [12847428451540134843,11041875262642610996,15050910350555263300,2286026620981607452,3103293340617103743,1290485300316280723,2077251505740155803,12760069518620958367,1949796864985079474,14042682345666101548,12955362896542537712,10064158894449112010,10032915172032720043,11791462799495998347,84184933217612081,11496315045918400798,13310588540083626015,12374597355300814338,13527513776560122624,2175998043684620742,13921001629051818426,10606172335456327448,39620546737]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w293,w137,w0,w1,w2,w3,w8],[w256,w0,w1,w2,w3,w251,w8,w259],[w256,w0,w1,w2,w251,w8,w259],[w0,w1,w2,w3,w251,w8,w259],[w0,w1,w2,w251,w8,w259],[w317,w256,w0,w1,w2,w8,w259],[w256,w0,w1,w2,w3,w8,w295,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 283 [12759030396414899220,12797850318732880664,8410217981401570840,3318573138541606066,9012907445310943415,9491401138399624061,5426289945666105975,830979256559697723,12732718142141041533,13019689866198496176,13203158875433038003,5425568401636750516,13238132417063750327,8826856770408396721,7257400705294005431,1329256190407058251,9273843472094150411,6337889246702816011,17886899106091396923,920973705717746778,9491292043989699403,13078254630775769931,5428795457788172243,8610203049269833547,573003112461974347,15190852665354073575,17560558846667316701,11230720595706412848,4277774490036575195,3797619923148856283,4123599547366022345,5193]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w256,w0,w1,w2,w3,w295,w259],[w261,w256,w0,w1,w2,w3,w259],[w256,w0,w1,w2,w33,w3,w8,w259],[w256,w0,w1,w2,w3,w29,w8,w259],[w256,w0,w1,w2,w3,w8,w68,w259],[w256,w0,w253,w1,w2,w3,w8],[w365,w256,w0,w1,w2,w3,w8],[w256,w0,w1,w2,w3,w75,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 261 [13284506448583957403,13021279672279446979,11172173088603871795,8858795685179267851,12626835768238345019,10633998430511532785,18162224089486314637,15572070076985851195,17353411369225745328,1004532174751797735,13295668096388018678,12699029188295832499,6853079014422803403,4261725053701567883,18280549640914898688,13061630132623476101,10026998474577109764,1175443624641774733,13813097639395917883,4938473256345206704,9202137657357839355,16139770242551812921,6175478901189964656,6072698426390568885,6073477481924511019,9812309719438283701,1958261774210585989,4916656449208855995,271]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w256,w0,w1,w2,w3,w8,w46,w259],[w256,w0,w1,w306,w2,w3,w8],[w256,w0,w1,w2,w3,w8,w139,w259],[w256,w0,w1,w2,w3,w139,w259],[w14,w256,w0,w1,w2,w3,w259],[w368,w256,w0,w1,w2,w3,w8],[w257,w256,w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 278 [14463468237575566155,13962356278585820912,14541773122869774798,859092491513868745,10127729271013732124,10888746186846483963,7148941841643469107,11225942301182051213,916968178746997049,8119755733829606576,4193325928340224639,18355266766436368863,18135849668938702816,8064746934807280824,1582866790866063222,17431064454189006012,10857899286423389128,12343324880556095894,1005001307787602688,11742222482243319598,17675586711258549388,8596329837215108262,13671152867869856370,15785395634035843005,12948539088135469380,18102483408387537027,1288024484440124174,4591833219213630960,13065981229891826573,10375036317304218559,66144076017156029]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w256,w0,w1,w370,w2,w3,w8],[w371,w256,w0,w1,w2,w3,w8],[w311,w256,w0,w1,w2,w3,w8],[w268,w256,w0,w1,w2,w3,w8],[w256,w0,w1,w2,w350,w3,w8],[w316,w256,w0,w1,w2,w3,w8],[w256,w0,w1,w2,w3,w251,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 301 [5820334437341508639,4824130654122478604,6446154454388201557,2186091948148086163,16092905660136942635,11048892522137212689,4268097109713316667,6065874556635611317,2159226411432213313,18144213420127812481,17298057866922185653,1085632217536330496,2088357391273865665,14704780210145969948,11032755666519814593,16407107188141329211,13770873826961379009,15115436112202190210,8940787156778688132,6896694568658978028,17956862726929182991,2216083564470190056,12809728231250543644,2031719329063263231,1097555718150108055,8133250286096227977,15842392413902533061,9579332298992991095,8391455942339207647,13796209422030900215,8591586821940561801,16293445793617801631,43289919580519417]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w256,w0,w1,w2,w251,w8],[w327,w256,w0,w1,w2,w3,w8],[w317,w256,w0,w1,w2,w8],[w256,w0,w1,w2,w3,w8,w295],[w256,w0,w1,w2,w3,w295]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 260 [881311599756869387,11499365192870115387,17344824374860837811,17347689039478393666,9795530449616943177,16072362795643813643,17349448017629989169,17900111779585377053,2602500931607984358,17672651896431788511,18110657517770466333,10695894847313619740,13248424180010505019,8389958133769025395,888682115084518142,3981708955968845883,13324837430455300879,3530462850471110654,17669082542090283827,10634679567267083056,3718356869319944505,4746582596938975561,2059052969117307739,808738319922441011,4254841538502025439,12943337578856725260,12983609005028007731,9772542034204131520,11959470682750555123,3589100831701415948,3711956543345732851,1916671416808911]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w261,w256,w0,w1,w2,w3],[w256,w0,w5,w1,w2,w3,w8],[w256,w0,w1,w2,w33,w3,w8],[w81,w256,w0,w1,w2,w3,w8],[w187,w256,w0,w1,w2,w3,w8],[w256,w0,w1,w2,w3,w29,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 279 [17346064326429609369,4254840671690356237,4274793390605566904,1734080519556954063,797332319335658559,17349289685889126273,15610916636840556624,16725401140798918588,1859981199766396849,12808742149695535915,4143237242031529919,18428653600049841555,6914465770249742093,6827176613973952187,5960452281497352799,10904751794153440533,10154767289056319797,440780287223999249,13329295642832639995,8947293442242511090,17677127027216859951,6827832223444357068,6160842192850907317,13080802447755662231,5768923227863761346,4285385454006360917,5964190366707081045,6152444103749590828,8464333871484106005,17666307929088007287,8746517490170299933,603543]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w138,w256,w0,w1,w2,w3,w8],[w256,w0,w1,w2,w3,w8,w68],[w82,w256,w0,w1,w2,w3,w8],[w256,w0,w1,w2,w3,w75,w8],[w188,w256,w0,w1,w2,w3,w8],[w256,w0,w1,w2,w3,w8,w46],[w177,w256,w0,w1,w2,w3,w8],[w256,w0,w1,w2,w3,w8,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 307 [6897110091613320699,6898051974623090171,67570898072291084,6169927688962536955,1005088188564606355,5893410197360413591,15207588957760606901,3971104718382108984,70143400070583667,11239522015475240975,5547134976726843079,12793621221992911327,17806140500742634335,14498098190204519965,7862934673804696705,14375407958410518283,7892691030780361073,4499092227207841645,14397834144416763283,5796659660057219767,10635694280739255123,17011002698599315255,11095555782104517425,8976581139604140855,8187540534443194748,6049303927945270073,8205330618084956687,6446075308489773844,3717657849387940755,32626330683257289]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w256,w0,w1,w2,w3,w139],[w14,w256,w0,w1,w2,w3],[w256,w0,w1,w2,w3,w8],[w293,w0,w5,w1,w2,w3,w8],[w293,w0,w1,w2,w33,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 236 [13833638988149996732,13796614681082718449,16086135723666667386,18353670549829187441,9131628378546236194,8205443201053991927,14941764574120948538,8205408409309116252,16102476852000936796,2158044350313086321,17680761663050934775,8609740160381402891,2239785585277280735,2157759790120701720,6896212101906101749,8031919319555362741,1540153666740778868,2202795786395107612,10513405467120612859,14790488922242258750,797344044731388511,7722314102353343153,10023250049407884139,1737816278597808523,2159113983244619213,13111867158214860584,7722466047433596715,3107038627156635981,1780805983751871339,27499]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w293,w81,w0,w1,w2,w3,w8],[w293,w187,w0,w1,w2,w3,w8],[w293,w0,w1,w2,w3,w29,w8],[w293,w138,w0,w1,w2,w3,w8],[w293,w0,w1,w2,w3,w8,w68],[w293,w82,w0,w1,w2,w3,w8],[w293,w0,w1,w2,w3,w75,w8],[w293,w188,w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 272 [15870680430886044660,9358219136741929660,7740505970430520084,10055158848374824859,17777593076910580401,7732626991246960669,1638237128126065496,13165914781273993393,12747072293049174809,7745541439053280946,822800677220912859,13383227708375242417,13295153228899477942,7758743512512902838,7717703882563861932,15810869170543477131,7768036024102488846,14778763051434470187,12437724374082768235,13000556117577272236,17370783021877891256,7754068720668601282,10055210532777782171,12878237819714332857,2289721663506985944,2223509103696804971,13605815315330715060,13900838235628024502,14736305437602923194,13669791843536804554,7767877100112894845,13308607677150776683,48603480602680088]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w293,w0,w1,w2,w3,w8,w46],[w293,w177,w0,w1,w2,w3,w8],[w293,w0,w1,w2,w3,w8,w139],[w293,w0,w1,w2,w3,w139],[w293,w14,w0,w1,w2,w3],[w0,w1,w2,w3,w372,w8,w259],[w359,w0,w1,w2,w3,w8,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 272 [13031364031995754891,15961284342891615448,10046276689352063164,14461359167695192543,10087047276590053823,12759516577901791412,1007030729113516208,2290276108749998948,14536145065249406091,13817355663536277947,14610752011331684542,17778160451369612991,3457792047269591069,13978217878126115004,13382372336005223631,13532131313779850182,14535855747393899465,7740405710801586618,11235148522304643051,656956864995151788,2159109342248012779,13459713234023705448,11199198190486026953,2160260775409737644,14181768782901119785,2288639905541383375,1670743167137202684,12401138285020442987,13166134832217464305,1854017164369644233,12730280581757412385,16209779631412720055,7149027000649463371,1171335662641]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w359,w0,w1,w2,w3,w139,w259],[w14,w359,w0,w1,w2,w3,w259],[w194,w0,w1,w2,w3,w8,w259],[w0,w1,w2,w3,w195,w8,w259],[w329,w0,w1,w2,w3,w8,w259],[w0,w5,w2,w3,w29,w8,w259],[w0,w5,w1,w2,w3,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 280 [17802480609747770267,16083457237153095024,1281008006661584017,14536434043348947423,1591482393576661245,17715665603836829937,10718885194760003537,13238244126216293873,13477879210587456187,7148941816996301755,8911263754239034427,13098086959589034763,10511167521149276032,17839285713736414646,18181558450636294429,16175522624607094813,11033243700942610465,1241668878462039552,13020474148227685387,14704107078424512036,10511269751890166000,8911405296542335178,12853212992150560635,3255092208031090115,15141103604534670000,17301455424219720962,65616636937296157,12690432494518710299,9358406293094527228,689577463583345842,17994621304782500384,16797846071358306589,917801941529053952,3615]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w14,w0,w5,w1,w2,w3,w259],[w0,w106,w1,w2,w3,w8,w259],[w0,w1,w2,w3,w107,w8,w259],[w81,w365,w0,w2,w3,w8,w259],[w81,w0,w1,w2,w3,w139,w259],[w14,w81,w0,w1,w2,w3,w259],[w354,w0,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 270 [1017668251144631862,8046531586945932667,554929977986774960,10511203946672947712,1232492135384068108,1477707567419429147,3148029040272653243,17802152845229040817,2212047738285147156,7052378295639933019,6566285503423323632,770643439334202112,7148906612719214411,2162504901187028189,554177010008866109,16941730411192003755,2157447559823171019,13190985256903246073,487459481336215993,915040838539410639,7161199271826424240,34723751291576755,13627694890269933600,9358441501444479754,12748482047236900791,3900120007756708610,13236835769836125027,193796291906470071,1456]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w0,w1,w373,w2,w3,w8,w259],[w111,w0,w1,w2,w3,w8,w259],[w65,w0,w1,w2,w3,w8,w259],[w0,w253,w2,w3,w29,w8,w259],[w0,w1,w224,w3,w8,w259],[w254,w0,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 224 [14194488067285561536,5165628824141995081,12684050578725152692,13527607872852985783,266912727746871335,13069972832132074270,1277808511220056240,1460311287855579835,17406149857577295675,2847667119023645,189678241263001073,2462674992109756895,1022404175519899,306510787833356221,12957384423336868638,1005084890032755892,13236131946251280212,13294072476695119796,2458978251846235092,5315992906159357979,1020939544029215172,3316252279901647280,1946046860483042843,369119]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w254,w0,w1,w3,w8,w259],[w0,w1,w2,w29,w139,w259],[w0,w1,w2,w3,w374,w8,w259],[w117,w0,w1,w2,w3,w8,w259],[w73,w0,w1,w2,w3,w8,w259],[w67,w0,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 220 [15644927725164768027,1112138371844649440,10311918557748661823,10961197783587364338,18146375338798014507,338250122383092253,13943390583333457455,12284163857246531085,16130729027663458268,2458418466266139265,333793236208443138,11801297852815236990,9286382691322306042,12295353777740842498,4777672352686389979,16149954201542701058,3856743306939490,7061687902978682982,807021759487858227,13479761526000582923,10165825100316024834,13479760768875487373,11268910203711522400,3593919967870557252,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w0,w1,w375,w2,w3,w8,w259],[w255,w0,w1,w2,w3,w8,w259],[w0,w1,w2,w3,w270,w8,w259],[w0,w253,w1,w2,w3,w139,w259],[w14,w0,w253,w1,w2,w3,w259],[w0,w376,w1,w2,w3,w8,w259],[w346,w0,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 287 [4256216868731294123,12766492945616733201,16934732241976759844,8882236459898813105,13020570056706145035,12701289220399117860,803597605776961722,4254556892274146575,1005909870611749723,14564073442642717496,61723221083336779,123762917344551972,7255299936499314859,13411155351741531699,701371385170931915,16072417628172783563,3574772988382625,3571233662632139,3944251613644632219,11664070907188521782,17847849214566641692,12321850780175638481,4900219521258013152,6995814267267783600,4919021595617768369,7061687902978682891,16681838914352691,17310442138121580720,3164266878221]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w121,w0,w1,w2,w3,w8,w259],[w0,w1,w2,w75,w8,w139,w259],[w0,w1,w2,w75,w139,w259],[w356,w0,w1,w2,w3,w8,w259],[w0,w1,w2,w3,w377,w8,w259],[w59,w0,w1,w2,w3,w8,w259],[w0,w235,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 306 [12838554976187843041,4918236531992017707,16234088737838855089,12257423927732540113,1945757477951889179,1980360843597062304,7473268067605263899,7812620328172657442,13958413482097122075,17783219188407082486,14419960543481814904,7600696277912428,12475569974233047243,15110103534574547423,7041971086639870399,15826407612336511997,13527452841319839674,12992276016221895458,7052497055099893683,15797238470576799934,14013930189999485099,14755564018309241897,7762710426361232236,4690142475432111030,10033478026929951044,14606777481360671199,12912299150242066867,9358351979935297729,4231751745526215358,12901875648869118891,13308616018372965281,1959552072130208561,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w236,w0,w2,w3,w8,w259],[w357,w0,w1,w2,w3,w8,w259],[w305,w0,w1,w2,w3,w8,w259],[w0,w1,w2,w3,w271,w8,w259],[w0,w1,w306,w2,w3,w139,w259],[w14,w0,w1,w306,w2,w3,w259],[w128,w0,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 266 [2163348165024034784,10022512448589476635,3682570117457239947,3582578437499083803,13527523210063721243,4907634672909007398,2818681668795857723,3284771578554379,845475295618838704,13334986105862533700,17946648233912847691,12876834605549423504,5905543687436967410,12324871934919881005,13022078823809136560,7256740782824693236,2157746325287454259,17663052845154245947,13051216270346402837,17633195488649750969,15836643503350030929,1124663765270090239,4554888255770981575,17713978807259189757,13883198749371501716,2183350758748660932,13526485271087103263,2496719767152306107,15055731141197073650,832307462037134428,2991430569156363]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w129,w0,w1,w2,w3,w8,w259],[w132,w0,w1,w2,w3,w8,w259],[w128,w0,w1,w2,w3,w139,w259],[w129,w0,w1,w2,w3,w139,w259],[w0,w130,w1,w2,w3,w139,w259],[w0,w1,w201,w2,w3,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 280 [7114299534350483729,15079249015392572966,10317212458213886168,1277643618552061434,13125286138069691323,13099216812319121953,12906086941791007409,12685711276552969265,7399941037748247260,17994619874482203238,12060459880747334429,17974393789089492303,10511130079666495418,4227466206903934453,1287675252522880179,11235332830955705890,11177363293053098940,12800197307146226635,16985077485939669566,13596607044379139307,16072415559520296446,14644803302468746353,13596369613212136109,2157225096528132537,15708778755624394890,12817153407993115098,12867311725388162301,15146630071511468812,11212746646451021418,12295022556923998687,47217091793497395]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w132,w0,w1,w2,w3,w139,w259],[w0,w1,w2,w3,w331,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 305) (nx := stop_x_6) (decHints stop_P 85 [3732077588586949405,8141009656785281563,16115794634643315611,11664265633609940593,4238373349962161065,8046700098007948346,11664249131365875387,12817170644797017002,13572847599640096162,11183345769407734370,923]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6))) ++ ((stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)) ++ ((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ stop_d_7_13)))) ++ (((stop_d_7_14 ++ (stop_d_7_15 ++ stop_d_7_16)) ++ ((stop_d_7_17 ++ stop_d_7_18) ++ (stop_d_7_19 ++ stop_d_7_20))) ++ (((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ stop_d_7_24)) ++ ((stop_d_7_25 ++ stop_d_7_26) ++ (stop_d_7_27 ++ stop_d_7_28)))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6))) (LevelN_append (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)) (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 stop_l_7_13)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_14 (LevelN_append stop_l_7_15 stop_l_7_16)) (LevelN_append (LevelN_append stop_l_7_17 stop_l_7_18) (LevelN_append stop_l_7_19 stop_l_7_20))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 stop_l_7_24)) (LevelN_append (LevelN_append stop_l_7_25 stop_l_7_26) (LevelN_append stop_l_7_27 stop_l_7_28)))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 201 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w135,w0,w1,w2,w3,w8,w259],[w0,w1,w6,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 185 [12953965192801857536,15200425022075943611,12302194170442832811,813660643569396495,4349257881646728751,14631914482079370028,17343562409460166834,1612664399399697,12324962057850652447,271816912485986544,4326618597721225999,16427740589305425932,914495410558206128,1346905067053122032,4751847354890326496,1367652289868730447,2358495524397232864,4539734664706794208,3104071150855050736,1720422619900391771,12391455]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w42,w0,w1,w2,w3,w8,w259],[w88,w0,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 185 [52648721466284800,722267186865790811,3315246377805547008,16153298247262359775,798527689042608305,6774063779798396683,13093043544386035901,15037716895560167600,12955643758999437323,1242970547990321941,17704038956995256411,17451267189276695345,13849991553497148289,17348394692823296787,12707938868413985169,6605385029799402250,3103046298695043760,18234796387335389500,17369261294612320309,49457]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w17,w0,w1,w2,w3,w8,w259],[w0,w1,w2,w12,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 202 [4325619740391968443,8886994950530448219,18049202203505332059,17488738779433252434,1103024825312165025,17709777915911123634,12877567093907847250,1097852606324392903,13885658882780189426,13098633820791208835,14208623157387678455,2375736021104948469,6652649826834059019,16940307035332985132,1386888724921840353,1959898971888697325,6561768514594881307,3177306421372973100,17360165789998887259,6562221506290326400,1110152640086522911,1590367771647078696,1858227908384266778,17964605756469018324,1147715271400099683,950936341145080]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w1,w2,w3,w48,w8,w259],[w51,w0,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 188 [9159795160999067692,15788265093703216673,3179013756180961343,11813117813268217947,1445404459711729072,15787071256681982907,18108730153942264795,1879709831845372595,2039928297959650842,11646807751383186868,5430192289902539298,17463811169721248603,9172535781374603799,3330415155432881,1725480000148933611,15796077445014139426,2335098840354279387,2367499287846113054,13671820079282442014,48900508926263549]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w0,w1,w2,w3,w8,w136,w259],[w137,w0,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 205 [1878866022506873132,10023780733168296422,11771330991268352223,116264534311822906,14463518078811114145,13482118920674716210,7666863293983393786,7395934934111691622,11825551892315285098,1166461124444165194,1312150284166865755,1455820205176527418,1373792895323147212,14775730618669360666,6688122342139754673,13658163955739540131,13905066940288088739,535065472166502]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w256,w0,w1,w2,w3,w8,w259],[w256,w0,w1,w2,w3,w8],[w293,w0,w1,w2,w3,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 225 [12736244620706690116,8482736523585106869,17559728435371170290,17415253879587469079,3096731128192323085,868036876651852902,13204396803258054136,10114906955915458928,9193830680419681199,17818196039890669770,16489917497667582042,17975747750791679474,15196434835307787495,17649852727618913352,8030639331577270024,17829633893151488246,5761218963371036008,17204664442419122673,1007574413458747248,8759385794026207693,8766531207235563871,2160232036770380655,5516794889304512944,5697599092095458804,15335952333896913648,1008747829000403652,1287749246808326029,14893363263448275185,18072882709243822026,16072220941734609181,13961089704461847313,2883530]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w359,w0,w1,w2,w3,w8,w259],[w0,w5,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 201 [1562942653654045764,12834048074009291707,13934469367341377790,17302254474473098268,16081142543824236811,6864297182003927168,14037174142578994764,16208987294521221360,17374396442027817003,13106701909974368059,8877190756754109879,13237691946999262139,6887112530881884917,9869887029084299008,6605514092715569759,411998823139893339,8894081119349925810,13091972635908851803,18064038227766805946,48144032698380513,16282682847037731536,16280523604046100603,6692903210317259231,380447]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w0,w1,w2,w33,w3,w8,w259],[w81,w0,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 177 [12699054853064623536,3106109377790803979,18113244084921375677,413733422237421853,13957712845264149294,720582546810864051,1981031607405943814,10084328926325357407,16166616080514243499,7688213813413272865,14121540990093933083,5692650721611893428,6574159603405408946,2004368679162606256,12879608581103120140,12324858907412268474,1945583560476179120,1962473482643767356,4540366312836157680,213014256749580]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w187,w0,w1,w2,w3,w8,w259],[w0,w1,w2,w3,w29,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 161 [16204547328999927808,2821356198692274,6570201821414162438,14250464408002833531,10137599405928186837,14391780766994772960,14446993981301966773,3196181376483574741,16201400721735254239,1582082048497929202,2166107187992058843,2164365747149734370,2158033710914142690,6574598211394990147,15141667278747065307,435160339863194107,782399074094812607]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w138,w0,w1,w2,w3,w8,w259],[w0,w1,w2,w3,w8,w68,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 158 [6557841392326935984,11529320737160933376,16166515304623878240,12303022896035771329,930835264323914941,3315249668255778224,4349257040336642139,782395740630342619,2163358950381870110,17956378578211766758,16153504735024492455,12690692813501767269,1006757607731310085,16149908402907145928,13853143698741003875,12]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w82,w0,w1,w2,w3,w8,w259],[w0,w253,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 192 [12265103599981025955,7064522952002937691,48357226647962464,16576237559581719723,14344492078588293313,7377008764495006384,12952886936603373739,7640926755735259320,2158831292431182622,13452272911832034243,13905496084894299077,9173585879716852208,11289288673984204363,13455966097029225276,2291395204620136965,25802630390613103,12326105524531664368,2234847199876149744,18234795499069883839,103690978586729]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w365,w0,w1,w2,w3,w8,w259],[w0,w1,w2,w3,w75,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 167 [4903557977159364608,16150008361194881028,289462705562083362,15123241545509326638,16149420558467715779,16430290376736119281,4468103258318577154,15110054842770765284,12804876252299992610,12617865814555357915,15183905796843615989,1945655288361130754,2367492285271834715,12804527457866767134,17528536562456994237,11653657092251862045,13958022220463920667,169583033]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w188,w0,w1,w2,w3,w8,w259],[w0,w1,w2,w3,w8,w46,w259],[w177,w0,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 286 [16131255580418202491,16310696575094994241,13135777158255027633,7214201267160987063,16319881618032164924,16108673140306480625,4325629355251054849,2367490154970226208,8889115724700867362,6606141321211902939,11771313330364071211,16117173207284442682,862642440593995585,16589751793359739947,766460227556629409,12951661534040563194,10023706750061798305,11755418824804558363,11833711727875629987,17418713599989488692,7327831789377135645,14715131504479118182,14246490688260944923,2189781000013330355,10021036436313087480,13971919367782996859,11990332294281345203,7396706879591134822,510278198]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w0,w1,w306,w2,w3,w8,w259],[w0,w1,w2,w3,w8,w139,w259],[w0,w1,w2,w3,w139,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 272 [13500484892824918844,17705826857825460059,1087325877516889281,17641714395241206268,6574133703779411159,6580312882020855931,5566234033843937084,6592078112493828942,18214734775547798815,5906386075837548243,4583607022254775419,5359235131342714317,15658836481840844638,7666923316849025489,17424332650354550378,13817358099042512726,7071422318870726083,45880814837850214,2464627821846990095,11791369019694147170,5631487162338520314,11990454016248521318,17295845448042691786,4549230585666031413,17775510893628432939,44838022973013176,418590831052720831,4908345391311134474,13581160615466824226,14590802847385194428,171]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w14,w0,w1,w2,w3,w259],[w368,w0,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 123 [5692800557084191206,9159800292456236276,16094724596771375358,13900063252934494241,3251401348070105604,14264234525033712414,13671153721022339995,3294868856979961268,2782042237322021668,10092397405988195362,9173411189131112930,11532625868778643023,5656767055393857088,33269391745566]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ ((stop_d_8_3 ++ stop_d_8_4) ++ (stop_d_8_5 ++ stop_d_8_6))) ++ (((stop_d_8_7 ++ stop_d_8_8) ++ (stop_d_8_9 ++ stop_d_8_10)) ++ ((stop_d_8_11 ++ stop_d_8_12) ++ (stop_d_8_13 ++ stop_d_8_14))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append (LevelN_append stop_l_8_3 stop_l_8_4) (LevelN_append stop_l_8_5 stop_l_8_6))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_7 stop_l_8_8) (LevelN_append stop_l_8_9 stop_l_8_10)) (LevelN_append (LevelN_append stop_l_8_11 stop_l_8_12) (LevelN_append stop_l_8_13 stop_l_8_14))))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 33 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[w0,w1,w2,w3,w8,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 33) (nx := stop_x_8) (decHints stop_P 64 [17374713571365289263,17739185745190173553,3405991186835390434,2449500619799524081,7007360184883287282,2467851591570702895,3009605558750622966,5702729411164501327,13395046]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 15047037082406746624
def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [12, 6]⟩, ⟨.not, [13]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [16, 15]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 16) (p1 := 18) (p2 := 19) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130032__k12

theorem PEqualNP.Outside.V_meta_130032__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15047037082406746624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15047037082406746624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130032__k12.upper, PEqualNP.Outside.V_meta_130032__k12.lower⟩
