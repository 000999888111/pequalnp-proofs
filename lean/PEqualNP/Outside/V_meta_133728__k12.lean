import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133728__k12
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
    | c :: rest => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb c then some hs else
      match rest with
      | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some ((bif Nat.blt h n0 then h else c) :: hs') else none
      | [] => none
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
    | cons c rest =>
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb c
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbr
        cases rest with
        | nil => simp at hbr
        | cons h hs'' =>
          cases hi2 : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · simp [hi2] at hbr
          · exact hint_sound ht hn ho4 nk sub hi2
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
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xaaaaaaaaaaaaaaaa
def Jb : Nat := 0xf0f0f0f0f0f0f0f0
def Jc : Nat := 0xff00ff00ff00ff00
def Jd : Nat := 0xffff0000ffff0000
def Je : Nat := 0xcccccccccccccccc
def Jf : Nat := 0xcccc0000cccc0000
def Jg : Nat := 0x5555000055550000
def Jh : Nat := 0x4444444444444444
def Ji : Nat := 0xeeeeaaaaeeeeaaaa
def Jj : Nat := 0xa0a0f0f0a0a0f0f0
def Jk : Nat := 0xaa00ff00aa00ff00
def Jl : Nat := 0x5050505050505050
def Jm : Nat := 0x5500550055005500
def Jn : Nat := 0x2222aaaa2222aaaa
def Jo : Nat := 0x4444000044440000
def Jp : Nat := 0xbbbb0000bbbb0000
def Jq : Nat := 0x8888888888888888
def Jr : Nat := 0xc0c0c0c0c0c0c0c0
def Js : Nat := 0xcc00cc00cc00cc00
def Jt : Nat := 0xa0a0a0a0a0a0a0a0
def Ju : Nat := 0xaa00aa00aa00aa00
def Jv : Nat := 0x3333000033330000
def Jw : Nat := 0xa0f0a0f0a0f0a0f0
def Jx : Nat := 0xaf00af00af00af00
def Jy : Nat := 0xb0b0f0f0b0b0f0f0
def Jz : Nat := 0xbb00ff00bb00ff00
def JA : Nat := 0x7777000077770000
def JB : Nat := 0xfff0fff0fff0fff0
def JC : Nat := 0x8888000088880000
def JD : Nat := 0xffffaaaaffffaaaa
def JE : Nat := 0xf5f5f0f0f5f5f0f0
def JF : Nat := 0xff55ff00ff55ff00
def JG : Nat := 0xaaaa0000aaaa0000
def JH : Nat := 0xd0d05050d0d05050
def JI : Nat := 0xdd005500dd005500
def JJ : Nat := 0xfffff0f0fffff0f0
def JK : Nat := 0xffffff00ffffff00
def JL : Nat := 0x3030f0f03030f0f0
def JM : Nat := 0x3300ff003300ff00
def JN : Nat := 0x55ff000055ff0000
def JO : Nat := 0x5f5f00005f5f0000
def JP : Nat := 0xaaaafafaaaaafafa
def JQ : Nat := 0xaaaaffaaaaaaffaa
def JR : Nat := 0xdddd0000dddd0000
def JS : Nat := 0x33ff000033ff0000
def JT : Nat := 0x3f3f00003f3f0000
def JU : Nat := 0x44cc44cc44cc44cc
def JV : Nat := 0x4c4c4c4c4c4c4c4c
def JW : Nat := 0xccccc0c0ccccc0c0
def JX : Nat := 0xcccccc00cccccc00
def JY : Nat := 0x8888cccc8888cccc
def JZ : Nat := 0xc0c00000c0c00000
def J0 : Nat := 0xcc000000cc000000
def J1 : Nat := 0x8080f0f08080f0f0
def J2 : Nat := 0x8800ff008800ff00
def J3 : Nat := 0xcccc8888cccc8888
def J4 : Nat := 0xf000f000f000f000
def J5 : Nat := 0x88cc88cc88cc88cc
def J6 : Nat := 0x8c8c8c8c8c8c8c8c
def J7 : Nat := 0xb0b0b0b0b0b0b0b0
def J8 : Nat := 0xbb00bb00bb00bb00
def J9 : Nat := 0xc0f000f0c0f000f0
def Ka : Nat := 0xcccc00cccccc00cc
def Kb : Nat := 0xcccc0c0ccccc0c0c
def Kc : Nat := 0xcf000f00cf000f00
def Kd : Nat := 0xf5f0f5f0f5f0f5f0
def Ke : Nat := 0xff50ff50ff50ff50
def Kf : Nat := 0x0000f0f00000f0f0
def Kg : Nat := 0x0000ff000000ff00
def Kh : Nat := 0x00f000f000f000f0
def Ki : Nat := 0x00ff000000ff0000
def Kj : Nat := 0x0f000f000f000f00
def Kk : Nat := 0x0f0f00000f0f0000
def Kl : Nat := 0xaaff0000aaff0000
def Km : Nat := 0xafaf0000afaf0000
def Kn : Nat := 0xf4f4f0f0f4f4f0f0
def Ko : Nat := 0xfafafafafafafafa
def Kp : Nat := 0xff44ff00ff44ff00
def Kq : Nat := 0xffaaffaaffaaffaa
def Kr : Nat := 0xc4c4c4c4c4c4c4c4
def Ks : Nat := 0xcc44cc44cc44cc44
def Kt : Nat := 0xd5d50000d5d50000
def Ku : Nat := 0xdd550000dd550000
def Kv : Nat := 0xeaeaeaeaeaeaeaea
def Kw : Nat := 0xeeaaeeaaeeaaeeaa
def Kx : Nat := 0x0000cccc0000cccc
def Ky : Nat := 0x22aa22aa22aa22aa
def Kz : Nat := 0x2a2a2a2a2a2a2a2a
def KA : Nat := 0x3333aaaa3333aaaa
def KB : Nat := 0x4444cccc4444cccc
def KC : Nat := 0x5050000050500000
def KD : Nat := 0x5500000055000000
def KE : Nat := 0x55ff550055ff5500
def KF : Nat := 0x5f5f50505f5f5050
def KG : Nat := 0x6666aaaa6666aaaa
def KH : Nat := 0xa000f0f0a000f0f0
def KI : Nat := 0xa000ff00a000ff00
def KJ : Nat := 0xaaaa00aaaaaa00aa
def KK : Nat := 0xaaaa0a0aaaaa0a0a
def KL : Nat := 0xbbff0000bbff0000
def KM : Nat := 0xbfbf0000bfbf0000
def KN : Nat := 0xcccc4444cccc4444
def KO : Nat := 0xf0f00000f0f00000
def KP : Nat := 0xf0f0fff0f0f0fff0
def KQ : Nat := 0xf2f2fafaf2f2fafa
def KR : Nat := 0xff000000ff000000
def KS : Nat := 0xff00fff0ff00fff0
def KT : Nat := 0xff22ffaaff22ffaa
def KU : Nat := 0x00aa00aa00aa00aa
def KV : Nat := 0x00cc00cc00cc00cc
def KW : Nat := 0x0a0a0a0a0a0a0a0a
def KX : Nat := 0x0c0c0c0c0c0c0c0c
def KY : Nat := 0x4040404040404040
def KZ : Nat := 0x4400440044004400
def K0 : Nat := 0x5550555055505550
def K1 : Nat := 0x5555505055555050
def K2 : Nat := 0x5555550055555500
def K3 : Nat := 0x7070707070707070
def K4 : Nat := 0x7700770077007700
def K5 : Nat := 0x7777aaaa7777aaaa
def K6 : Nat := 0x8080808080808080
def K7 : Nat := 0x8800880088008800
def K8 : Nat := 0x88cc000088cc0000
def K9 : Nat := 0x8c8c00008c8c0000
def Qa : Nat := 0xc000f0f0c000f0f0
def Qb : Nat := 0xc000ff00c000ff00
def Qc : Nat := 0xc0ccc0ccc0ccc0cc
def Qd : Nat := 0xcc0ccc0ccc0ccc0c
def Qe : Nat := 0xeeeeeaeaeeeeeaea
def Qf : Nat := 0xeeeeeeaaeeeeeeaa
def Qg : Nat := 0xf050f050f050f050
def Qh : Nat := 0xf0fff0f0f0fff0f0
def Qi : Nat := 0xf4f4f4f4f4f4f4f4
def Qj : Nat := 0xf500f500f500f500
def Qk : Nat := 0xf7f7f0f0f7f7f0f0
def Ql : Nat := 0xff0fff00ff0fff00
def Qm : Nat := 0xff44ff44ff44ff44
def Qn : Nat := 0xff77ff00ff77ff00
def Qo : Nat := 0x0000aaaa0000aaaa
def Qp : Nat := 0x4444004444440044
def Qq : Nat := 0x4444040444440404
def Qr : Nat := 0x44cc00cc44cc00cc
def Qs : Nat := 0x4c4c0c0c4c4c0c0c
def Qt : Nat := 0x80f080f080f080f0
def Qu : Nat := 0x88aa00aa88aa00aa
def Qv : Nat := 0x8a8a0a0a8a8a0a0a
def Qw : Nat := 0x8f008f008f008f00
def Qx : Nat := 0xa0f0f0f0a0f0f0f0
def Qy : Nat := 0xaf00ff00af00ff00
def Qz : Nat := 0xb0f0b0f0b0f0b0f0
def QA : Nat := 0xb3b30000b3b30000
def QB : Nat := 0xbb330000bb330000
def QC : Nat := 0xbf00bf00bf00bf00
def QD : Nat := 0xc0c0ccccc0c0cccc
def QE : Nat := 0xcc00cccccc00cccc
def QF : Nat := 0xd050d050d050d050
def QG : Nat := 0xd500d500d500d500
def QH : Nat := 0xf000f0f0f000f0f0
def QI : Nat := 0xf000ff00f000ff00
def QJ : Nat := 0xf0f000f0f0f000f0
def QK : Nat := 0xf0f05050f0f05050
def QL : Nat := 0xf0faf0faf0faf0fa
def QN : Nat := 0xf5f50000f5f50000
def QO : Nat := 0xff000f00ff000f00
def QP : Nat := 0xff005500ff005500
def QQ : Nat := 0xff0aff0aff0aff0a
def QR : Nat := 0xff550000ff550000
def QS : Nat := 0xffff4444ffff4444
def QT : Nat := 0x0000444400004444
def QU : Nat := 0x0044004400440044
def QV : Nat := 0x0404040404040404
def QW : Nat := 0x1155000011550000
def QX : Nat := 0x1515000015150000
def QY : Nat := 0x22aaaaaa22aaaaaa
def QZ : Nat := 0x2a2aaaaa2a2aaaaa
def Q0 : Nat := 0x30f030f030f030f0
def Q1 : Nat := 0x3f003f003f003f00
def Q2 : Nat := 0x40cc40cc40cc40cc
def Q3 : Nat := 0x4444404044444040
def Q4 : Nat := 0x4444440044444400
def Q5 : Nat := 0x4444c4c44444c4c4
def Q6 : Nat := 0x4444cc444444cc44
def Q7 : Nat := 0x44cc000044cc0000
def Q8 : Nat := 0x4c0c4c0c4c0c4c0c
def Q9 : Nat := 0x4c4c00004c4c0000
def Va : Nat := 0x4ccc4ccc4ccc4ccc
def Vb : Nat := 0x5555aaaa5555aaaa
def Vc : Nat := 0x55f055f055f055f0
def Vd : Nat := 0x5f505f505f505f50
def Ve : Nat := 0x7070f0f07070f0f0
def Vf : Nat := 0x7373000073730000
def Vg : Nat := 0x7700ff007700ff00
def Vh : Nat := 0x7733000077330000
def Vi : Nat := 0x77ff000077ff0000
def Vj : Nat := 0x7f7f00007f7f0000
def Vk : Nat := 0x8080000080800000
def Vl : Nat := 0x80f000f080f000f0
def Vm : Nat := 0x8800000088000000
def Vn : Nat := 0x8888808088888080
def Vo : Nat := 0x8888880088888800
def Vp : Nat := 0x8f000f008f000f00
def Vq : Nat := 0xa000a000a000a000
def Vr : Nat := 0xa0a0a0f0a0a0a0f0
def Vs : Nat := 0xa0aaa0aaa0aaa0aa
def Vt : Nat := 0xa2a2a2a2a2a2a2a2
def Vu : Nat := 0xaa00af00aa00af00
def Vv : Nat := 0xaa0aaa0aaa0aaa0a
def Vw : Nat := 0xaa22aa22aa22aa22
def Vx : Nat := 0xaaeeaaeeaaeeaaee
def Vy : Nat := 0xaafaaafaaafaaafa
def Vz : Nat := 0xaeaeaeaeaeaeaeae
def VA : Nat := 0xafaaafaaafaaafaa
def VB : Nat := 0xbabafafababafafa
def VC : Nat := 0xbbaaffaabbaaffaa
def VD : Nat := 0xbbbbb0b0bbbbb0b0
def VE : Nat := 0xbbbbbb00bbbbbb00
def VF : Nat := 0xbbffaaaabbffaaaa
def VG : Nat := 0xbfbfaaaabfbfaaaa
def VH : Nat := 0xc000c000c000c000
def VI : Nat := 0xc0c05050c0c05050
def VJ : Nat := 0xcc005500cc005500
def VK : Nat := 0xccc0ccc0ccc0ccc0
def VL : Nat := 0xdcdc5050dcdc5050
def VM : Nat := 0xddcc5500ddcc5500
def VN : Nat := 0xeaeaaaaaeaeaaaaa
def VO : Nat := 0xececa0a0ececa0a0
def VP : Nat := 0xeeaaaaaaeeaaaaaa
def VQ : Nat := 0xeeccaa00eeccaa00
def VR : Nat := 0xeeeeaaeeeeeeaaee
def VS : Nat := 0xeeeeaeaeeeeeaeae
def VT : Nat := 0xeeeeeeeeeeeeeeee
def VU : Nat := 0xf0f0fafaf0f0fafa
def VV : Nat := 0xfcfcfcfcfcfcfcfc
def VW : Nat := 0xff00ffaaff00ffaa
def VX : Nat := 0xffccffccffccffcc
def VY : Nat := 0xffff00aaffff00aa
def VZ : Nat := 0xffff0a0affff0a0a
def V0 : Nat := 0xffff8888ffff8888

def s0_T : Nat := 0x7ffe7ffe7ffe7ffe
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,14],[0,15])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384]
def s0_QM : List Nat := [1,32768]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 14 2 4 (ofL [89478485]) (ofL [268435455]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,5,9,15,19,1,2,3,4,6,7,8,10,11,12,13],[14,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47],[48,49,50,51,52,53,54]]
def s0_d_3 : List (List Nat) := [[Jq,VT,Jb,Jc],[0x88aa88aa88aa88aa,Je,Jb,Jc],[J5,Ja,Jb,Jc],[0x8a8a8a8a8a8a8a8a,Je,Jb,Jc],[J6,Ja,Jb,Jc],[Jt,Je,Ko,Jc],[Vs,Je,Jb,Jc],[Jw,Ja,Je,Jc],[Vt,Je,Jb,Jc],[Ju,Je,Jb,Kq],[Vv,Je,Jb,Jc],[Vw,Je,Jb,Jc],[Ja,Jx,Je,Jb],[Ja,J7,Je,Jc],[Ja,J8,Je,Jb],[Ja,Jr,VV,Jc],[Ja,Qc,Jb,Jc],[Ja,0xc0f0c0f0c0f0c0f0,Je,Jc],[Ja,Kr,Jb,Jc],[Ja,Js,Jb,VX],[Ja,Qd,Jb,Jc],[Ja,Ks,Jb,Jc],[Ja,Je,0xcf00cf00cf00cf00,Jb],[Ja,Je,0xd0d0d0d0d0d0d0d0,Jc],[Ja,Je,0xdd00dd00dd00dd00,Jb],[Ja,Je,J4,JB],[Ja,Je,0xf030f030f030f030,Jc],[Ja,Je,Qg,Jc],[Ja,Je,Jb,0xf300f300f300f300],[Ja,Je,Jb,Qj],[Ja,Je,Jb,QQ],[Ja,Je,Jb,0xff0cff0cff0cff0c],[Ja,Je,Jb,0xff22ff22ff22ff22],[Ja,Je,Jb,0xff30ff30ff30ff30],[Ja,Je,Jb,Qm],[Ja,Je,Jb,Ke],[Ja,Je,QL,Jc],[Ja,Je,0xf0fcf0fcf0fcf0fc,Jc],[Ja,Je,0xf2f2f2f2f2f2f2f2,Jc],[Ja,Je,0xf3f0f3f0f3f0f3f0,Jc],[Ja,Je,Qi,Jc],[Ja,Je,Kd,Jc],[Ja,0xcceecceecceeccee,Jb,Jc],[Ja,0xccfcccfcccfcccfc,Jb,Jc],[Ja,0xcececececececece,Jb,Jc],[Ja,0xcfcccfcccfcccfcc,Jb,Jc],[Ja,0xdcdcdcdcdcdcdcdc,Jb,Jc],[Ja,0xddccddccddccddcc,Jb,Jc],[Vx,Je,Jb,Jc],[Vy,Je,Jb,Jc],[Vz,Je,Jb,Jc],[VA,Je,Jb,Jc],[0xbabababababababa,Je,Jb,Jc],[0xbbaabbaabbaabbaa,Je,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 54 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[KU,Ja,Je,Jb,Jc],[KV,Ja,Je,Jb,Jc],[Kh,Ja,Je,Jb,Jc],[KW,Ja,Je,Jb,Jc],[KX,Ja,Je,Jb,Jc],[Kj,Ja,Je,Jb,Jc],[0x2222222222222222,Ja,Je,Jb,Jc],[0x3030303030303030,Ja,Je,Jb,Jc],[0x3300330033003300,Ja,Je,Jb,Jc],[Jh,Ja,Je,Jb,Jc],[Jl,Ja,Je,Jb,Jc],[Jm,Ja,Je,Jb,Jc],[Jq,Ja,Je,Jb,Jc],[Jt,Ja,Je,Jb,Jc],[Ju,Ja,Je,Jb,Jc],[Ja,Jr,Je,Jb,Jc],[Ja,Js,Je,Jb,Jc],[Ja,Je,VT,Jb,Jc],[Ja,Je,J4,Jb,Jc],[Ja,Je,Jb,Ko,Jc],[Ja,Je,Jb,VV,Jc],[Ja,Je,Jb,Jc,Kq],[Ja,Je,Jb,Jc,VX],[Ja,Je,Jb,Jc,JB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 54) (nx := s0_x_3) (decHints s0_P 61 [0xac2b5d0c9cabfcbd,0x3c8b1d9b0d1b6dfb,0xb2d98d1c4c0b7d2c,0xbb6c79ddb5ccbbc6,0xd5b7c4bdc7bcc5ad,0x3210aec64d3b8c83,1010427882244]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_4 : 24 = s0_d_4.length := rfl
def s0_d_5 : List (List Nat) := [[Ja,Je,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_5 : LevelN true s0_T 5 s0_d_5 := levelStep_fast (nl := 24) (nx := s0_x_4) (decHints s0_P 25 [0x5b1b744b297b3bdb,0xb5bb6ba89b32b0ab,23902384]) s0_cfg s0_l_4 s0_n_4 rfl (by decide +kernel)
def s0_x_5 := toC16 s0_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_5 : 1 = s0_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 6 := lowSearch s0_B s0_l_5 (by decide +kernel)

def s1_T : Nat := 0xacacacacacacacac
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[Ja,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x6666666666666666
def s2_R : List Nat := [0,1]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0x6eeefffa6eeefffa
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (5570645,3,[1,2,4],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (84215045,3,[1,3,4],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (4026531840,3,[0,1],false) := mkSlice (w := 28) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(3435973836,6,[0,2,3,4],false),(5570645,3,[1,2,4],false),(84215045,3,[1,3,4],false),(4026531840,3,[0,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,s3_s_1,s3_s_2,s3_s_3,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(2,[]),(0,[]),(0,[(3,0,3)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(3,0,2)]),(0,[(3,0,1)]),(0,[(3,0,3),(3,4,2)]),(0,[(3,0,3),(3,4,1)]),(0,[(0,0,2)]),(0,[(0,0,1)]),(0,[(3,0,2),(3,4,1)]),(0,[(3,0,1),(3,4,2)]),(0,[(3,2,3)]),(0,[(3,1,3)]),(0,[(2,0,3)]),(0,[(0,0,3),(1,0,3)]),(0,[(3,0,3),(1,4,2)]),(0,[(3,0,3),(1,4,1)]),(0,[(3,0,2),(3,4,3)]),(0,[(3,0,1),(3,4,3)]),(0,[(1,2,3)]),(0,[(1,1,3)]),(0,[(1,1,2)]),(0,[(2,0,2)]),(0,[(2,0,1)]),(0,[(2,0,3),(3,4,2)]),(0,[(2,0,3),(3,4,1)]),(0,[(2,2,3)]),(0,[(2,1,3)]),(0,[(1,0,2)]),(0,[(1,0,1)]),(0,[(2,2,3),(3,4,1)]),(0,[(2,1,3),(3,4,2)]),(0,[(3,2,3),(3,4,1)]),(0,[(0,2,3)]),(0,[(3,1,3),(3,4,2)]),(0,[(0,1,3)]),(0,[(3,1,2)]),(0,[(2,1,2)]),(0,[(2,0,2),(3,4,3)]),(0,[(2,0,1),(3,4,3)]),(0,[(3,2,3),(1,4,1)]),(0,[(3,1,3),(1,4,2)]),(0,[(2,2,3),(1,4,0)]),(0,[(2,1,3),(1,4,0)]),(0,[(3,2,3),(1,4,0)]),(0,[(2,0,2),(3,4,1)]),(0,[(3,1,3),(1,4,0)]),(0,[(2,0,1),(3,4,2)]),(0,[(2,2,3),(3,4,0)]),(0,[(3,0,2),(1,4,3)]),(0,[(2,1,3),(3,4,0)]),(0,[(3,0,1),(1,4,3)]),(0,[(3,0,1),(1,4,2)]),(0,[(3,0,2),(1,4,1)]),(0,[(3,1,2),(3,4,0)]),(0,[(2,1,2),(3,4,0)]),(0,[(2,2,3),(1,4,1)]),(0,[(2,1,3),(1,4,2)]),(0,[(0,1,2),(1,1,2)]),(0,[(0,1,2)]),(0,[(2,0,3),(1,4,2)]),(0,[(2,0,3),(1,4,1)]),(0,[(2,1,2),(1,4,0)]),(0,[(2,0,2),(1,4,3)]),(0,[(2,0,2),(1,4,1)]),(0,[(0,0,2),(1,0,2)]),(0,[(3,2,3),(3,4,0)]),(0,[(3,1,2),(1,4,0)]),(0,[(2,0,1),(1,4,3)]),(0,[(2,0,1),(1,4,2)]),(0,[(0,0,1),(1,0,1)]),(0,[(3,1,3),(3,4,0)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,25,26,27,29,30],[0,2,16,20,24,28,31])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824]
def s3_QM : List Nat := [1,4,65536,1048576,16777216,268435456,2147483648]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 76 76 127 25 7 128 (ofL [72624976668147841,580999813345182728,283691315109952]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3,4,6,5,7,8,83,9,12,233,10,11,77],[78,97,209,17,153,88,100,181,76,81,82,95,96,98,99,149],[160,222,278,79,80,84,85,91,102,104,254,257,260,293,332,340],[524,13,14,15,16,86,87,89,90,101,103,108,122,138,146,147],[157,178,186,195,206,230,266,20,25,26,27,93,94,105,107,109],[114,126,143,175,177,191,192,196,204,208,219,234,343,356,360,19],[92,106,123,136,141,144,145,154,158,161,176,180,185,190,194,201],[210,214,221,223,225,228,229,231,239,249,250,251,253,255,256,259],[263,264,287,310,311,314,341,368,18,21,22,23,24,32,33,110],[111,112,113,119,127,128,142,150,152,155,156,163,165,166,167,168],[170,179,182,187,188,197,203,205,207,213,216,218,220,232,235,245],[246,252,261,262,265,267,270,271,273,274,275,276,277,279,280,288],[290,299,302,303,306,317,318,319,323,329,333,338,339,354,361,364],[365,366,367,382,446,595,602,613,622,40,41,115,118,124,125,129],[131,132,133,135,137,139,140,148,151,159,162,164,169,171,172,189],[198,215,224,226,236,237,238,240,258,268,269,282,289,292,294,295],[300,301,307,308,312,313,320,321,322,324,325]]
def s3_d_3 : List (List Nat) := [[Jn,Jj,Jk,Jf],[Jg,J9,Ji,Jc],[Jg,Jf,JH,KT],[Jg,Jf,JI,KQ],[Jg,Kc,Ji,Jb],[Jg,JH,Ji,Jc],[Jg,JI,Ji,Jb],[K5,Ji,Jb,Jc],[J1,J2,Ja,Jf],[J1,Ji,Jc,Jd],[Vl,Ji,Jc,Jd],[Qt,Ji,Jc,Jd],[J2,Ji,Jb,Jd],[Vp,Ji,Jb,Jd],[Qw,Ji,Jb,Jd],[0x9090505090905050,Ji,Jc,Jd],[0x9090d0d09090d0d0,Ji,Jc,Jd],[0x9900550099005500,Ji,Jb,Jd],[0x9900dd009900dd00,Ji,Jb,Jd],[KH,Jk,Ja,Jf],[KI,Jj,Ja,Jf],[Jj,Jk,Ja,Jf],[Jj,Jk,JP,Jf],[Jj,Jk,JQ,Jf],[Jj,Jk,Jf,Ji],[Jj,JR,Ji,Jc],[Jk,JR,Ji,Jb],[Ja,VI,VJ,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [219]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 28 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[Kx,Jj,Jk,Ja,Je],[QW,Ja,Jf,Jb,Jc],[QX,Ja,Jf,Jb,Jc],[Jn,Jg,Jj,Jf,Jc],[Jn,Jg,Jk,Jf,Jb],[Jn,Jg,Jf,JH,Jc],[Jn,Jg,Jf,JI,Jb],[Jn,Jg,Jf,Jb,Jc],[Jn,Jg,Jf,Jb,KT],[Jn,Jg,Jf,Jb,JF],[Jn,Jg,Jf,KQ,Jc],[Jn,Jg,Jf,JE,Jc],[Jn,Jg,Ji,Jb,Jc],[Jn,JN,Jf,Jb,Jc],[Jn,JO,Jf,Jb,Jc],[Jn,JA,Jf,Jb,Jc],[Jn,K5,Jf,Jb,Jc],[Jn,Jj,Jf,Jc,Jd],[Jn,Jw,Jf,Jc,Jd],[Jn,Jk,Jf,Jb,Jd],[Jn,Jx,Jf,Jb,Jd],[Jn,Jy,Jf,Jc,Jd],[Jn,Jz,Jf,Jb,Jd],[Jn,Jp,Jf,Jb,Jc],[Ky,Jg,Jf,Jb,Jc],[QY,Jg,Jf,Jb,Jc],[Kz,Jg,Jf,Jb,Jc],[QZ,Jg,Jf,Jb,Jc],[JL,JT,Ja,Jf,Jc],[JL,Jg,Ji,Jb,Jc],[JL,JO,Ja,Jf,Jc],[JL,Jt,Ji,Jc,Jd],[JM,JS,Ja,Jf,Jb],[JM,Jg,Ji,Jb,Jc],[JM,JN,Ja,Jf,Jb],[JM,Ju,Ji,Jb,Jd],[Jv,Jj,Jk,Ja,Jd],[Jv,Jw,Ja,Kl,Jc],[Jv,Ja,Jx,Km,Jb],[KA,Jo,Ja,Jb,Jc],[KA,Ja,VI,Jf,Jc],[KA,Ja,VJ,Jf,Jb],[KA,Ja,Ji,Jb,Jc],[JS,Jm,Ja,Jf,Jb],[JS,Ja,Jp,Jb,Jc],[JS,Ja,Qa,Jf,Jc],[JT,Jl,Ja,Jf,Jc],[JT,Ja,Jp,Jb,Jc],[JT,Ja,Qb,Jf,Jb],[Jo,J1,Ja,Jc,Jd],[Jo,J2,Ja,Jb,Jd],[Jo,Ja,J9,Jc,Jd],[Jo,Ja,Kc,Jb,Jd],[Jo,Ja,JH,Jc,Jd],[Jo,Ja,JI,Jb,Jd],[Qr,JQ,Je,Jb,Jd],[JU,Ja,Je,KP,Jd],[JU,Ja,Je,Kd,Jd],[JU,JQ,Je,Jb,Jd],[Qs,JP,Je,Jc,Jd],[JV,Ja,Je,KS,Jd],[JV,Ja,Je,Ke,Jd],[JV,JP,Je,Jc,Jd],[Va,Ja,Je,JB,Jd],[KC,Jk,Ja,Jf,Jb],[Jl,JO,Ja,Jf,Jc],[Jl,JZ,Ji,Jc,Jd],[Jl,Jr,Ji,Jc,Jd],[KD,Jj,Ja,Jf,Jc],[Jm,JN,Ja,Jf,Jb],[Jm,J0,Ji,Jb,Jd],[Jm,Js,Ji,Jb,Jd],[Jg,K5,Jf,Jb,Jc],[Jg,JC,Ji,Jb,Jc],[Jg,Qu,Jf,Jb,Jc],[Jg,Qv,Jf,Jb,Jc],[Jg,Jj,Jk,Ja,Jf],[Jg,Jj,Ja,Jf,Jc],[Jg,Jj,Ja,Jf,JF],[Jg,Jj,Ja,Ka,Jc],[Jg,Jj,JP,Jf,Jc],[Jg,Jj,Jf,Ji,Jc],[Jg,Jw,Ja,Jf,Jc],[Jg,Qx,Ja,Jf,Jc],[Jg,Jk,Ja,Jf,Jb],[Jg,Jk,Ja,Jf,JE],[Jg,Jk,Ja,Kb,Jb],[Jg,Jk,JQ,Jf,Jb],[Jg,Jk,Jf,Ji,Jb],[Jg,Ja,Jx,Jf,Jb],[Jg,Ja,Qy,Jf,Jb],[Jg,Ja,Jy,Jf,Jc],[Jg,Ja,Jz,Jf,Jb],[Jg,Ja,J9,Jf,Jc],[Jg,Ja,Jf,Kc,Jb],[Jg,Ja,Jf,JH,Jc],[Jg,Ja,Jf,JI,Jb],[Jg,VB,Jf,Jb,Jc],[Jg,VC,Jf,Jb,Jc],[Jg,JZ,Ji,Jb,Jc],[Jg,J0,Ji,Jb,Jc],[Jg,Jf,VN,Jb,Jc],[Jg,Jf,Kv,Jb,Jc],[Jg,Jf,VP,Jb,Jc],[Jg,Jf,Kw,Jb,Jc],[Jg,Jf,Ji,Jb,Jc],[Jg,Jf,Ji,Jb,JF],[Jg,Jf,Ji,JE,Jc],[Jg,JR,Ji,Jb,Jc],[JN,KH,Ja,Jf,Jc],[JN,Jk,Ja,Jf,Jb],[JN,Jf,Ji,Jb,Jc],[KE,0xa000a0f0a000a0f0,Ja,Je,Jd],[KE,Jw,Ja,Je,Jd],[JO,KI,Ja,Jf,Jb],[JO,Jj,Ja,Jf,Jc],[JO,Jf,Ji,Jb,Jc],[KF,0xa000af00a000af00,Ja,Je,Jd],[KF,Ja,Jx,Je,Jd],[0x6666222266662222,Ji,Jb,Jc,Jd],[KG,JC,Jb,Jc,Jd],[KG,Ja,Jb,Jc,Jd],[KG,Jf,Jb,Jc,Jd],[KG,Je,Jb,Jc,Jd],[KG,Ji,Jb,Jc,Jd],[K3,Ji,Jb,Jc,Jd],[Ve,Ji,Jb,Jc,Jd],[Vf,Ja,Jf,Jb,Jc],[K4,Ji,Jb,Jc,Jd],[Vg,Ji,Jb,Jc,Jd],[Vh,Ja,Jf,Jb,Jc],[JA,J1,Ja,Jf,Jc],[JA,J2,Ja,Jf,Jb],[JA,JC,Ji,Jb,Jc],[JA,Ja,Jp,Jb,Jc],[JA,Ja,Jf,Jb,Qn],[JA,Ja,Jf,Qk,Jc],[JA,Jf,Ji,Jb,Jc],[JA,Ji,Jb,Jc,Jd],[K5,Ja,Jf,Jb,Jc],[Vi,Ja,Jf,Jb,Jc],[0x77ff550077ff5500,Ja,Je,Jb,Jd],[0x77ff770077ff7700,Ja,Je,Jb,Jd],[Vj,Ja,Jf,Jb,Jc],[0x7f7f50507f7f5050,Ja,Je,Jc,Jd],[0x7f7f70707f7f7070,Ja,Je,Jc,Jd],[Vk,Ji,Jb,Jc,Jd],[K6,Ji,Jb,Jc,Jd],[J1,J2,Ja,Je,Jd],[J1,Ja,Jf,Jc,Jd],[J1,Ja,Je,Qn,Jd],[Vl,Ja,Jf,Jc,Jd],[Qt,Ja,Jf,Jc,Jd],[Vm,Ji,Jb,Jc,Jd],[K7,Ji,Jb,Jc,Jd],[J2,Ja,Jf,Jb,Jd],[J2,Ja,Je,Qk,Jd],[JC,Ji,Jb,Jc,Jd],[JC,Ji,Jb,Jc,JD],[Vn,Qe,Jb,Jc,Jd],[Vo,Qf,Jb,Jc,Jd],[Jq,Qe,Jb,Jc,Jd],[Jq,Qf,Jb,Jc,Jd],[JY,Ji,Jb,Jc,Jd],[Qu,Ji,Jb,Jc,Jd],[K8,Ja,KL,Jb,Jc],[K8,Ji,Jb,Jc,Jd],[J5,Ji,Jb,Jc,Jd],[Qv,Ji,Jb,Jc,Jd],[K9,Ja,KM,Jb,Jc],[K9,Ji,Jb,Jc,Jd],[J6,Ji,Jb,Jc,Jd],[Vp,Ja,Jf,Jb,Jd],[Qw,Ja,Jf,Jb,Jd],[KH,Jk,Ja,Je,Jd],[KI,Jj,Ja,Je,Jd],[Jj,Jk,Ja,Jf],[Jj,Jk,Ja,Jf,Je],[Jj,Jk,Ja,Jf,Jb],[Jj,Jk,Ja,Jf,Jc],[Jj,Jk,Ja,Jf,Jd],[Jj,Jk,Ja,Je,Jd],[Jj,Jk,JP,Je,Jd],[Jj,Jk,JQ,Je,Jd],[Jj,Ja,Jz,Je,Jd],[Jj,Ja,Jf,JR,Jc],[Jj,Jf,Ji,Jc,Jd],[Jj,Je,Kw,Jc,Jd],[Jj,Je,Ji,Jc,Jd],[Jw,Jf,Ji,Jc,Jd],[Jw,Je,Ji,Jc,Jd],[Jk,Ja,Jy,Je,Jd],[Jk,Ja,Jf,JR,Jb],[Jk,Jf,Ji,Jb,Jd],[Jk,Je,Kv,Jb,Jd],[Jk,Je,Ji,Jb,Jd],[Ja,0xb030f0f0b030f0f0,Jf,Jc,Jd],[Ja,J7,JW,Jc,Jd],[Ja,0xb0b0b0f0b0b0b0f0,JX,Jc,Jd],[Ja,Jy,Jz,Jf,Jd],[Ja,Jy,Jz,Je,Jd],[Ja,Jy,Jp,Jf,Jc],[Ja,Jy,Jf,Jc,Jd],[Ja,Jy,Jf,Jc,JD],[Ja,Jy,Jf,Kp,Jd],[Ja,Jy,J3,Jc,Jd],[Ja,Jy,Je,Kp,Jd],[Ja,Jy,Je,JF,Jd],[Ja,Qz,Jf,Jc,Jd],[Ja,0xb0f0f0f0b0f0f0f0,Jf,Jc,Jd],[Ja,0xb300ff00b300ff00,Jf,Jb,Jd],[Ja,QA,Jf,Jb,Jc],[Ja,QA,Je,Jc,JJ],[Ja,0xb4b4b4b4b4b4b4b4,Je,Jc,Jd],[Ja,J8,JX,Jb,Jd],[Ja,0xbb00bf00bb00bf00,JW,Jb,Jd],[Ja,Jz,Jp,Jf,Jb],[Ja,Jz,Jf,Jb,Jd],[Ja,Jz,Jf,Jb,JD],[Ja,Jz,Jf,Kn,Jd],[Ja,Jz,J3,Jb,Jd],[Ja,Jz,Je,Kn,Jd],[Ja,Jz,Je,JE,Jd],[Ja,QB,Jf,Jb,Jc],[Ja,QB,Je,Jb,JK],[Ja,0xbb44bb44bb44bb44,Je,Jb,Jd],[Ja,Jp,Jr,Jc,JJ],[Ja,Jp,Js,Jb,JK],[Ja,Jp,Jf,Jb,Kp],[Ja,Jp,Jf,Kn,Jc],[Ja,Jp,J3,Jb,Jc],[Ja,Jp,JW,Jb,Jc],[Ja,Jp,JX,Jb,Jc],[Ja,Jp,Je,Jb,Ql],[Ja,Jp,Je,Jb,Kp],[Ja,Jp,Je,Jb,JF],[Ja,Jp,Je,Qh,Jc],[Ja,Jp,Je,Kn,Jc],[Ja,Jp,Je,JE,Jc],[Ja,0xbbbb4444bbbb4444,Je,Jb,Jc],[Ja,VD,Jr,Jc,Jd],[Ja,VE,Js,Jb,Jd],[Ja,0xbbbf0000bbbf0000,Je,Jb,Jc],[Ja,KL,Jf,Jb,Jc],[Ja,VF,Jf,Jb,Jc],[Ja,QC,Jf,Jb,Jd],[Ja,0xbf00ff00bf00ff00,Jf,Jb,Jd],[Ja,KM,Jf,Jb,Jc],[Ja,VG,Jf,Jb,Jc],[Ja,J9,Ji,Jc,Jd],[Ja,0xc4c40000c4c40000,Kt,Jb,Jc],[Ja,0xcc440000cc440000,Ku,Jb,Jc],[Ja,Jf,0xd0505050d0505050,Jc,Jd],[Ja,Jf,QF,Jc,Jd],[Ja,Jf,JH,JI,Jd],[Ja,Jf,JH,JR,Jc],[Ja,Jf,JH,Jc,Jd],[Ja,Jf,JH,Jc,JD],[Ja,Jf,JH,KT,Jd],[Ja,Jf,0xd0f050f0d0f050f0,Jc,Jd],[Ja,Jf,0xd5005500d5005500,Jb,Jd],[Ja,Jf,QG,Jb,Jd],[Ja,Jf,Kt,Jb,Jc],[Ja,Jf,JI,JR,Jb],[Ja,Jf,JI,Jb,Jd],[Ja,Jf,JI,Jb,JD],[Ja,Jf,JI,KQ,Jd],[Ja,Jf,Ku,Jb,Jc],[Ja,Jf,JR,Jb,KT],[Ja,Jf,JR,Jb,JF],[Ja,Jf,JR,KQ,Jc],[Ja,Jf,JR,JE,Jc],[Ja,Jf,0xdf005f00df005f00,Jb,Jd],[Ja,Jf,0xe0f0a0f0e0f0a0f0,Jc,Jd],[Ja,Jf,0xef00af00ef00af00,Jb,Jd],[Ja,JW,0xdd00d500dd00d500,Jb,Jd],[Ja,JX,0xd0d0d050d0d0d050,Jc,Jd],[Ja,Je,QF,Jd,JK],[Ja,Je,QG,Jd,JJ],[Ja,Je,Kt,JE,Jc],[Ja,Je,Kt,Jc,JJ],[Ja,Je,Ku,Jb,JF],[Ja,Je,Ku,Jb,JK],[Ja,Kc,Ji,Jb,Jd],[Ja,JH,Ji,Jc,Jd],[Ja,JI,Ji,Jb,Jd],[Jx,Jf,Ji,Jb,Jd],[Jx,Je,Ji,Jb,Jd],[Jy,Jf,Ji,Jc,Jd],[Jy,Je,Ji,Jc,Jd],[Jz,Jf,Ji,Jb,Jd],[Jz,Je,Ji,Jb,Jd],[Jp,Jf,Ji,Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 28) (nx := s3_x_3) (decHints s3_P 86 [0xcfb5bebdbdb06bec,0xb4b9c9fbeb98c5b8,0x620df0420dffdfd6,0xbbbed2c1e6babbc0,0xbeb9c4bbbdc3c6b6,0x52f1c1c0c0cdcedf,0xdcddd01fccd4f11f,0xbcac9abbcacacadb,0x1c0c0ddcd9abbdad,0xed3c2c6bdbbb3c2c,0x00fbeb9c8c5b4bdc]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 293 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[QT,Ja,Jp,Je,Jb,Jc],[Kx,Jg,Jj,Ja,Je,Jc],[Kx,Jg,Jk,Ja,Je,Jb],[Kf,JV,Ja,Je,Jc,Jd],[Kf,Jg,Jk,Ja,Je,Jb],[Kg,JU,Ja,Je,Jb,Jd],[Kg,Jg,Jj,Ja,Je,Jc],[QU,Ja,J8,Je,Jb,Jd],[KV,Jm,Jw,Ja,Je,Jd],[Kh,JV,Ja,Je,Jc,Jd],[Ki,Jm,Jw,Ja,Je,Jd],[Ki,K4,Ja,Je,Jb,Jd],[Ki,Ja,Jp,Je,Jb,Jc],[QV,Ja,J7,Je,Jc,Jd],[KX,Jl,Ja,Jx,Je,Jd],[Kj,JU,Ja,Je,Jb,Jd],[Kk,Jl,Ja,Jx,Je,Jd],[Kk,K3,Ja,Je,Jc,Jd],[Kk,Ja,Jp,Je,Jb,Jc],[0x1010505010105050,Ja,Jf,Jb,Jc,Jd],[0x1100550011005500,Ja,Jf,Jb,Jc,Jd],[QW,Ja,Je,Jb,Jc,Jd],[QX,Ja,Je,Jb,Jc,Jd],[0x2020a0a02020a0a0,Ja,Jf,Jb,Jc,Jd],[0x2200aa002200aa00,Ja,Jf,Jb,Jc,Jd],[0x222222aa222222aa,Ja,JX,Jb,Jc,Jd],[0x22222a2a22222a2a,Ja,JW,Jb,Jc,Jd],[Jn,Jo,Ja,Jb,Jc,Jd],[Jn,Jo,Jf,Jb,Jc,Jd],[Jn,Jo,Je,Jb,Jc,Jd],[Jn,Jh,Jf,Jb,Jc,Jd],[Jn,Jl,Jf,Jb,Jc,Jd],[Jn,Jm,Jf,Jb,Jc,Jd],[Jn,Jg,Ja,Jf,Jb,Jc],[Jn,Jg,Jf,Je,Jb,Jc],[Jn,Jg,Jf,Jb,Jc],[Jn,Jg,Jf,Jb,Jc,Jd],[Jn,Jg,Je,Jb,Jc,Jd],[Jn,JC,Jf,Jb,Jc,Jd],[Jn,Jq,Jf,Jb,Jc,Jd],[Jn,Jt,Jf,Jb,Jc,Jd],[Jn,Ju,Jf,Jb,Jc,Jd],[Jn,JG,Jf,Jb,Jc,Jd],[Jn,Ja,Jf,JH,Jc,Jd],[Jn,Ja,Jf,JI,Jb,Jd],[Jn,Ja,Jf,JR,Jb,Jc],[Jn,Ja,Jf,Jb,Jc,Jd],[Jn,Ja,Jf,Jb,Jc,JD],[Jn,Ja,Jf,Jb,KT,Jd],[Jn,Ja,Jf,KQ,Jc,Jd],[Jn,Ja,Ji,Jb,Jc,Jd],[Ky,Jg,Je,Jb,Jc,Jd],[Ky,Ja,Jf,Jb,Jc,Jd],[Ky,Ja,Je,Jb,Jd,JK],[QY,Ja,Jf,Jb,Jc,Jd],[Kz,Jg,Je,Jb,Jc,Jd],[Kz,Ja,Jf,Jb,Jc,Jd],[Kz,Ja,Je,Jc,Jd,JJ],[QZ,Ja,Jf,Jb,Jc,Jd],[JL,Jo,Ja,Jb,Jc,Jd],[JL,Jg,Ja,Jf,Jb,Jc],[JL,Jt,Ja,Jf,Jc,Jd],[JL,Ja,JZ,Jf,Jc,Jd],[JL,Ja,Jr,Jf,Jc,Jd],[JL,Ja,Jf,Kc,Jb,Jd],[JL,Ja,Ji,Jb,Jc,Jd],[JM,Jo,Ja,Jb,Jc,Jd],[JM,Jg,Ja,Jf,Jb,Jc],[JM,Ju,Ja,Jf,Jb,Jd],[JM,Ja,J9,Jf,Jc,Jd],[JM,Ja,J0,Jf,Jb,Jd],[JM,Ja,Js,Jf,Jb,Jd],[JM,Ja,Ji,Jb,Jc,Jd],[Jv,Jl,Jt,Ja,Jc,Jd],[Jv,Jl,Ja,Jx,Jb,Jd],[Jv,Jl,Ja,Km,Jb,Jc],[Jv,Jm,Jw,Ja,Jc,Jd],[Jv,Jm,Ju,Ja,Jb,Jd],[Jv,Jm,Ja,Kl,Jb,Jc],[Jv,Jg,Jj,Ja,Jc,Jd],[Jv,Jg,Jk,Ja,Jb,Jd],[Jv,Jg,JG,Ja,Jb,Jc],[Jv,Jj,Ja,Jc,Jd],[Jv,Jw,Ja,Jc,Jd],[Jv,Jk,Ja,Jb,Jd],[Jv,Ja,Kl,Jb,Jc],[Jv,Ja,Jx,Jb,Jd],[Jv,Ja,Km,Jb,Jc],[KA,Ja,Jf,Jb,Jc],[JS,Jh,Ja,Jb,Jc,Jd],[JS,Jm,Ja,Je,Jb,Jd],[JS,Ja,Qa,Je,Jc,Jd],[JS,Ja,J0,Jf,Jb,Jc],[JS,Ja,Js,Jf,Jb,Jc],[JS,Ja,Jf,Jb,Jc],[JT,Jh,Ja,Jb,Jc,Jd],[JT,Jl,Ja,Je,Jc,Jd],[JT,Ja,Qb,Je,Jb,Jd],[JT,Ja,JZ,Jf,Jb,Jc],[JT,Ja,Jr,Jf,Jb,Jc],[JT,Ja,Jf,Jb,Jc],[0x4040000040400000,Ja,Jf,Jb,Jc,Jd],[KY,Ja,Jf,Jb,Jc,Jd],[KY,Ja,Je,Qi,Jc,Jd],[0x4040444440404444,Ja,Je,Jb,Jc,Jd],[0x4040cccc4040cccc,Ja,Je,Jb,Jc,Jd],[0x4044404440444044,Ja,Je,Jb,Jc,Jd],[Q2,Ja,Jx,Je,Jb,Jd],[Q2,Ja,Je,Jb,Jc,Jd],[0x4400000044000000,Ja,Jf,Jb,Jc,Jd],[KZ,Ja,Jf,Jb,Jc,Jd],[KZ,Ja,Je,Jb,Qm,Jd],[0x4400444444004444,Ja,Je,Jb,Jc,Jd],[0x4400cccc4400cccc,Ja,Je,Jb,Jc,Jd],[0x4404440444044404,Ja,Je,Jb,Jc,Jd],[0x4440444044404440,Ja,Je,Jb,Jc,Jd],[Jo,Jg,Ja,Jf,Jb,Jc],[Jo,JA,Ja,Jb,Jc,Jd],[Jo,JC,Ja,Jb,Jc,Jd],[Jo,Jq,Ja,Jb,Jc,Jd],[Jo,JY,Ja,Jb,Jc,Jd],[Jo,Jj,Ja,Je,Jc,Jd],[Jo,Jk,Ja,Je,Jb,Jd],[Jo,Ja,Jy,Jf,Jc,Jd],[Jo,Ja,Jy,Je,Jc,Jd],[Jo,Ja,Jz,Jf,Jb,Jd],[Jo,Ja,Jz,Je,Jb,Jd],[Jo,Ja,Jp,Jf,Jb,Jc],[Jo,Ja,Jp,Je,Jb,Jc],[Jo,Ja,JZ,Jb,Jc,Jd],[Jo,Ja,Jr,Jb,Jc,Jd],[Jo,Ja,J0,Jb,Jc,Jd],[Jo,Ja,Js,Jb,Jc,Jd],[Jo,Ja,Jf,Jb,Jc,Jd],[Jo,Ja,Jf,Jb,Jc,JD],[Jo,Ja,Jf,Jb,Kp,Jd],[Jo,Ja,Jf,Kn,Jc,Jd],[Jo,Ja,J3,Jb,Jc,Jd],[Jo,Ja,Je,Jb,Jc,QS],[Jo,Ja,Je,Jb,Kp,Jd],[Jo,Ja,Je,Jb,JF,Jd],[Jo,Ja,Je,Kn,Jc,Jd],[Jo,Ja,Je,JE,Jc,Jd],[Jo,Jf,Ji,Jb,Jc,Jd],[Jo,Je,Ji,Jb,Jc,Jd],[Qp,Ja,Ka,Jb,Jc,Jd],[Qp,Ja,Je,Jb,Jc,Jd],[Qp,JQ,Je,Jb,Jc,Jd],[Qq,Ja,Kb,Jb,Jc,Jd],[Qq,Ja,Je,Jb,Jc,Jd],[Qq,JP,Je,Jb,Jc,Jd],[Q3,Ja,JW,Jb,Jc,Jd],[Q3,Ja,Je,Jb,Jc,Jd],[Q4,Ja,JX,Jb,Jc,Jd],[Q4,Ja,Je,Jb,Jc,Jd],[Jh,Jg,Ja,Jf,Jb,Jc],[Jh,JA,Ja,Jb,Jc,Jd],[Jh,JY,Ja,Jb,Jc,Jd],[Jh,J5,Ja,Jb,Jc,Jd],[Jh,J6,Ja,Jb,Jc,Jd],[Jh,Jj,Ja,Je,Jc,Jd],[Jh,Jw,Ja,Je,Jc,Jd],[Jh,Jk,Ja,Je,Jb,Jd],[Jh,KJ,Je,Jb,Jc,Jd],[Jh,KK,Je,Jb,Jc,Jd],[Jh,Ja,Jx,Je,Jb,Jd],[Jh,Ja,Jy,Je,Jc,Jd],[Jh,Ja,Qz,Je,Jc,Jd],[Jh,Ja,Jz,Je,Jb,Jd],[Jh,Ja,Jp,Jf,Jb,Jc],[Jh,Ja,KL,Je,Jb,Jc],[Jh,Ja,QC,Je,Jb,Jd],[Jh,Ja,KM,Je,Jb,Jc],[Jh,Ja,Jr,Qi,Jc,Jd],[Jh,Ja,Jr,Jc,JB,Jd],[Jh,Ja,Jr,Jc,Jd,JJ],[Jh,Ja,QD,Jb,Jc,Jd],[Jh,Ja,Qc,Jb,Jc,Jd],[Jh,Ja,Kr,Jb,Jc,Jd],[Jh,Ja,Js,Jb,Qm,Jd],[Jh,Ja,Js,Jb,JB,Jd],[Jh,Ja,Js,Jb,Jd,JK],[Jh,Ja,QE,Jb,Jc,Jd],[Jh,Ja,Qd,Jb,Jc,Jd],[Jh,Ja,Ks,Jb,Jc,Jd],[Jh,Ja,VK,Jb,Jc,Jd],[Jh,Ja,Jf,Jb,Jc,QS],[Jh,Ja,Jf,Jb,Jc,JD],[Jh,Ja,Ka,Jb,Jc,Jd],[Jh,Ja,Kb,Jb,Jc,Jd],[Jh,Ja,KN,Jb,Jc,Jd],[Jh,Ja,J3,Jb,Jc,Jd],[Jh,Ja,JW,Jb,Jc,Jd],[Jh,Ja,JX,Jb,Jc,Jd],[Jh,Ja,Je,J4,JB,Jd],[Jh,Ja,Je,QH,Jc,Jd],[Jh,Ja,Je,QI,Jb,Jd],[Jh,Ja,Je,Qg,Jc,Jd],[Jh,Ja,Je,QJ,Jc,Jd],[Jh,Ja,Je,QK,Jc,Jd],[Jh,Ja,Je,Jb,Qj,Jd],[Jh,Ja,Je,Jb,QN,Jc],[Jh,Ja,Je,Jb,QO,Jd],[Jh,Ja,Je,Jb,QP,Jd],[Jh,Ja,Je,Jb,Jc,QR],[Jh,Ja,Je,Jb,Jc,VY],[Jh,Ja,Je,Jb,Jc,VZ],[Jh,Ja,Je,Jb,Jc,0xffff4040ffff4040],[Jh,Ja,Je,Jb,Jc,0xffff4400ffff4400],[Jh,Ja,Je,Jb,VW,Jd],[Jh,Ja,Je,Jb,KS,Jd],[Jh,Ja,Je,Jb,QQ,Jd],[Jh,Ja,Je,Jb,Ql,Jd],[Jh,Ja,Je,Jb,0xff40ff40ff40ff40,Jd],[Jh,Ja,Je,Jb,Kp,Jd],[Jh,Ja,Je,Jb,Ke,Jd],[Jh,Ja,Je,Jb,JF,Jd],[Jh,Ja,Je,VU,Jc,Jd],[Jh,Ja,Je,KP,Jc,Jd],[Jh,Ja,Je,QL,Jc,Jd],[Jh,Ja,Je,Qh,Jc,Jd],[Jh,Ja,Je,0xf4f0f4f0f4f0f4f0,Jc,Jd],[Jh,Ja,Je,Kn,Jc,Jd],[Jh,Ja,Je,Kd,Jc,Jd],[Jh,Ja,Je,JE,Jc,Jd],[Jh,JP,Je,Jb,Jc,Jd],[Jh,JQ,Je,Jb,Jc,Jd],[Jh,Jf,Ji,Jb,Jc,Jd],[0x444444cc444444cc,Ja,Je,Jb,Jc,Jd],[0x44444c4c44444c4c,Ja,Je,Jb,Jc,Jd],[Q5,KK,Je,Jb,Jc,Jd],[Q5,Ja,Je,Jb,Jc,Jd],[Q6,KJ,Je,Jb,Jc,Jd],[Q6,Ja,Je,Jb,Jc,Jd],[KB,Jg,Ja,Je,Jb,Jc],[KB,Ja,Jf,Jb,Jc,Jd],[KB,Ja,Je,Jb,Jc,JD],[0x4444f4f44444f4f4,Ja,Je,Jb,Jc,Jd],[0x4444ff444444ff44,Ja,Je,Jb,Jc,Jd],[0x444c444c444c444c,Ja,Je,Jb,Jc,Jd],[0x44c444c444c444c4,Ja,Je,Jb,Jc,Jd],[Q7,Ja,Jf,Jb,Jc,Jd],[Q7,Ja,Je,Jb,Jc,Jd],[Qr,Jk,Ja,Je,Jb,Jd],[Qr,Ja,Je,Jb,Jc,Jd],[0x44cc444444cc4444,Ja,Je,Jb,Jc,Jd],[JU,Jm,Ja,Je,Jb,Jd],[JU,Ja,Jf,Jb,Jc,Jd],[JU,Ja,Je,Jb,Kq,Jd],[JU,Ja,Je,Jb,JB,Jd],[JU,Ja,Je,Jb,Jd,JK],[0x44cccccc44cccccc,Ja,Je,Jb,Jc,Jd],[0x44f444f444f444f4,Ja,Je,Jb,Jc,Jd],[0x44ff000044ff0000,Ja,Je,Jb,Jc,Jd],[0x44ff444444ff4444,Ja,Je,Jb,Jc,Jd],[Q8,Jw,Ja,Je,Jc,Jd],[Q8,Ja,Je,Jb,Jc,Jd],[0x4c444c444c444c44,Ja,Je,Jb,Jc,Jd],[Q9,Ja,Jf,Jb,Jc,Jd],[Q9,Ja,Je,Jb,Jc,Jd],[Qs,Jj,Ja,Je,Jc,Jd],[Qs,Ja,Je,Jb,Jc,Jd],[0x4c4c44444c4c4444,Ja,Je,Jb,Jc,Jd],[JV,Jl,Ja,Je,Jc,Jd],[JV,Ja,Jf,Jb,Jc,Jd],[JV,Ja,Je,Ko,Jc,Jd],[JV,Ja,Je,Jc,JB,Jd],[JV,Ja,Je,Jc,Jd,JJ],[0x4c4ccccc4c4ccccc,Ja,Je,Jb,Jc,Jd],[Va,Ja,Je,Jb,Jc,Jd],[0x4f444f444f444f44,Ja,Je,Jb,Jc,Jd],[0x4f4f00004f4f0000,Ja,Je,Jb,Jc,Jd],[0x4f4f44444f4f4444,Ja,Je,Jb,Jc,Jd],[KC,Jg,Ja,Jf,Jb,Jc],[KC,Jk,Ja,Je,Jb,Jd],[Jl,Jg,Ja,Jf,Jb,Jc],[Jl,0x5c5c5c5c5c5c5c5c,Ja,Je,Jc,Jd],[Jl,Vd,Ja,Je,Jc,Jd],[Jl,JO,Ja,Je,Jc,Jd],[Jl,KF,Ja,Je,Jc,Jd],[Jl,Jt,Ja,Jf,Jc,Jd],[Jl,Jk,Ja,Je,Jb,Jd],[Jl,Ja,Jx,Jf,Jb,Jd],[Jl,Ja,JZ,Jf,Jc,Jd],[Jl,Ja,Jr,Jf,Jc,Jd],[Jl,Ja,QD,Je,Jc,Jd],[Jl,Ja,Qc,Je,Jc,Jd],[Jl,Ja,Kr,Je,Jc,Jd],[Jl,Ja,Kr,Jc,Jd],[Jl,Ja,Je,QI,Jd],[Jl,Ja,Je,Qj,Jd],[Jl,Ja,Je,QN,Jc],[Jl,Jf,Ji,Jb,Jc,Jd],[Jl,Je,Kw,Jb,Jc,Jd],[Jl,Je,Ji,Jb,Jc,Jd],[0x50f000f050f000f0,Jk,Ja,Je,Jb,Jd],[0x50ff000050ff0000,Ja,Jx,Je,Jb,Jd],[KD,Jg,Ja,Jf,Jb,Jc],[KD,Jj,Ja,Je,Jc,Jd],[Jm,Jg,Ja,Jf,Jb,Jc],[Jm,0x55cc55cc55cc55cc,Ja,Je,Jb,Jd],[Jm,Vc,Ja,Je,Jb,Jd],[Jm,JN,Ja,Je,Jb,Jd],[Jm,KE,Ja,Je,Jb,Jd],[Jm,Jj,Ja,Je,Jc,Jd],[Jm,Jw,Ja,Jf,Jc,Jd],[Jm,Ju,Ja,Jf,Jb,Jd],[Jm,Ja,J0,Jf,Jb,Jd],[Jm,Ja,Js,Jf,Jb,Jd],[Jm,Ja,QE,Je,Jb,Jd],[Jm,Ja,Qd,Je,Jb,Jd],[Jm,Ja,Ks,Je,Jb,Jd],[Jm,Ja,Ks,Jb,Jd],[Jm,Ja,Je,QH,Jd],[Jm,Ja,Je,Qg,Jd],[Jm,Ja,Je,Jb,QR],[Jm,Jf,Ji,Jb,Jc,Jd],[Jm,Je,Kv,Jb,Jc,Jd],[Jm,Je,Ji,Jb,Jc,Jd],[K0,Ja,Jr,Je,Jc,Jd],[K0,Ja,Js,Je,Jb,Jd],[K0,Ja,Je,J4,Jd],[Jg,Vb,Ja,Je,Jb,Jc],[Jg,0x5555cccc5555cccc,Ja,Je,Jb,Jc],[Jg,0x5555f0f05555f0f0,Ja,Je,Jb,Jc],[Jg,0x5555ff005555ff00,Ja,Je,Jb,Jc],[Jg,JC,Ja,Jf,Jb,Jc],[Jg,Jq,Ja,Jf,Jb,Jc],[Jg,JY,Ja,Jf,Jb,Jc],[Jg,Jt,Ja,Jf,Jb,Jc],[Jg,Jj,Jk,Ja,Je,Jd],[Jg,Jj,Ja,Jf,Je,Jc],[Jg,Jj,Ja,Jf,Jb,Jc],[Jg,Jj,Ja,Jf,Jc],[Jg,Jj,Ja,Jf,Jc,Jd],[Jg,Jj,Ja,Je,KR,Jc],[Jg,Jj,Ja,Je,Jc,Jd],[Jg,Jj,Ja,Je,JF,Jd],[Jg,Jj,JP,Je,Jc,Jd],[Jg,Jw,Ja,Je,Jc,Jd],[Jg,Qx,Ja,Je,Jc,Jd],[Jg,Ju,Ja,Jf,Jb,Jc],[Jg,Jk,Ja,Jf,Je,Jb],[Jg,Jk,Ja,Jf,Jb],[Jg,Jk,Ja,Jf,Jb,Jc],[Jg,Jk,Ja,Jf,Jb,Jd],[Jg,Jk,Ja,Je,KO,Jb],[Jg,Jk,Ja,Je,Jb,Jd],[Jg,Jk,Ja,Je,JE,Jd],[Jg,Jk,JQ,Je,Jb,Jd],[Jg,JG,Ja,Jf,Jb,Jc],[Jg,JG,Ja,Je,Jb,JF],[Jg,JG,Ja,Je,JE,Jc],[Jg,KJ,Je,Jb,Jc],[Jg,KK,Je,Jb,Jc],[Jg,Ja,Kl,Je,Jb,Jc],[Jg,Ja,Jx,Je,Jb,Jd],[Jg,Ja,Qy,Je,Jb,Jd],[Jg,Ja,Km,Je,Jb,Jc],[Jg,Ja,Jy,Je,Jc,Jd],[Jg,Ja,Jz,Je,Jb,Jd],[Jg,Ja,Jp,Je,Jb,Jc],[Jg,Ja,JZ,Jf,Jb,Jc],[Jg,Ja,Jr,Jf,Jb,Jc],[Jg,Ja,J0,Jf,Jb,Jc],[Jg,Ja,Js,Jf,Jb,Jc],[Jg,Ja,Jf,Je,Jb,JF],[Jg,Ja,Jf,Je,JE,Jc],[Jg,Ja,Jf,JR,Jb,Jc],[Jg,Ja,Jf,Ji,Jb,Jc],[Jg,Ja,Jf,Jb,Jc],[Jg,Ja,Jf,Jb,JF],[Jg,Ja,Jf,JE,Jc],[Jg,Ja,Ka,Je,Jb,Jc],[Jg,Ja,Ka,Jb,Jc],[Jg,Ja,Kb,Je,Jb,Jc],[Jg,Ja,Kb,Jb,Jc],[Jg,Ja,KN,Je,Jb,Jc],[Jg,Ja,KN,Jb,Jc],[Jg,Ja,Je,QJ,Jc],[Jg,Ja,Je,QK,Jc],[Jg,Ja,Je,Jb,QO],[Jg,Ja,Je,Jb,QP],[Jg,Jf,Je,Ji,Jb,Jc],[Jg,Jf,Ji,Jb,Jc],[Jg,Jf,Ji,Jb,Jc,Jd],[Jg,Je,Kv,Jb,Jc,Jd],[Jg,Je,Kw,Jb,Jc,Jd],[Jg,Je,Ji,Jb,Jc,Jd],[K1,Jt,Ja,Je,Jc,Jd],[K1,Vu,Ja,Je,Jb,Jd],[K1,Ja,Jr,Je,Jc,Jd],[K2,Vr,Ja,Je,Jc,Jd],[K2,Ju,Ja,Je,Jb,Jd],[K2,Ja,Js,Je,Jb,Jd],[Vb,Ja,Je,Jb,Jc],[0x55aa55aa55aa55aa,Ja,Je,Jb,Jd],[Vc,Ja,Je,Jb,Jd],[JN,KH,Ja,Je,Jc,Jd],[JN,Ju,Ja,Jf,Jb,Jc],[JN,Jk,Ja,Je,Jb,Jd],[JN,Ja,Jf,Je,Jb,Jc],[JN,Ja,Jf,Jb,Jc],[KE,Ju,Ja,Je,Jb,Jd],[KE,Ja,Je,Jb,Jd],[0x5a5a5a5a5a5a5a5a,Ja,Je,Jc,Jd],[0x5f000f005f000f00,Jj,Ja,Je,Jc,Jd],[0x5f0f00005f0f0000,Jw,Ja,Je,Jc,Jd],[Vd,Ja,Je,Jc,Jd],[JO,KI,Ja,Je,Jb,Jd],[JO,Jt,Ja,Jf,Jb,Jc],[JO,Jj,Ja,Je,Jc,Jd],[JO,Ja,Jf,Je,Jb,Jc],[JO,Ja,Jf,Jb,Jc],[KF,Jt,Ja,Je,Jc,Jd],[KF,Ja,Je,Jc,Jd],[K3,Ja,Jf,Jb,Jc,Jd],[Ve,Ja,Jf,Jb,Jc,Jd],[Vf,Ja,Je,Jb,Jc,Jd],[K4,Ja,Jf,Jb,Jc,Jd],[Vg,Ja,Jf,Jb,Jc,Jd],[Vh,Ja,Je,Jb,Jc,Jd],[0x7770777077707770,Ja,Je,Jb,Jc,Jd],[JA,J1,Ja,Je,Jc,Jd],[JA,J2,Ja,Je,Jb,Jd],[JA,JC,Ja,Jf,Jb,Jc],[JA,Jq,Ja,Jf,Jb,Jc],[JA,Ja,Jf,Jb,Jc],[JA,Ja,Jf,Jb,Jc,Jd],[JA,Ja,Je,Jb,Qn,Jd],[JA,Ja,Je,Qk,Jc,Jd],[0x7777707077777070,Ja,Je,Jb,Jc,Jd],[0x7777770077777700,Ja,Je,Jb,Jc,Jd],[Vi,Ja,Je,Jb,Jc,Jd],[Vj,Ja,Je,Jb,Jc,Jd],[Vk,Ja,Jf,Jb,Jc,Jd],[K6,Ja,Jf,Jb,Jc,Jd],[K6,Ja,Je,Jc,Jd,JJ],[0x8080cccc8080cccc,Ja,Je,Jb,Jc,Jd],[J1,Ja,Je,Jc,Jd],[0x80cc80cc80cc80cc,Ja,Je,Jb,Jc,Jd],[Qt,Ja,Je,Jc,Jd],[Vm,Ja,Jf,Jb,Jc,Jd],[K7,Ja,Jf,Jb,Jc,Jd],[K7,Ja,Je,Jb,Jd,JK],[0x8800cccc8800cccc,Ja,Je,Jb,Jc,Jd],[J2,Ja,Je,Jb,Jd],[JC,Ja,Jp,Jb,Jc,Jd],[JC,Ja,Jf,Jb,Jc,Jd],[JC,Ja,Jf,Jb,Jc,JD],[JC,Ja,Ji,Jb,Jc,Jd],[JC,Jf,Ji,Jb,Jc,Jd],[JC,Je,Ji,Jb,Jc,Jd],[JC,Ji,Jb,Jc,Jd],[Vn,Ja,JW,Jb,Jc,Jd],[Vo,Ja,JX,Jb,Jc,Jd],[Jq,Ja,Jp,Jb,Jc,Jd],[Jq,Ja,Jf,Jb,Jc,V0],[Jq,Ja,Jf,Jb,Jc,JD],[Jq,Ja,J3,Jb,Jc,Jd],[Jq,Ja,JW,Jb,Jc,Jd],[Jq,Ja,JX,Jb,Jc,Jd],[Jq,Ja,Je,Jb,Ql,Jd],[Jq,Ja,Je,Jb,JF,Jd],[Jq,Ja,Je,Jb,Qn,Jd],[Jq,Ja,Je,Qh,Jc,Jd],[Jq,Ja,Je,JE,Jc,Jd],[Jq,Ja,Je,Qk,Jc,Jd],[Jq,Ja,Ji,Jb,Jc,Jd],[Jq,Jf,Ji,Jb,Jc,Jd],[Jq,Ji,Jb,Jc,Jd],[0x888888cc888888cc,Ja,Je,Jb,Jc,Jd],[0x88888c8c88888c8c,Ja,Je,Jb,Jc,Jd],[JY,Jj,Ja,Je,Jc,Jd],[JY,Jk,Ja,Je,Jb,Jd],[JY,Ja,Jf,Jb,Jc,Jd],[JY,Ja,Je,Jb,JF,Jd],[JY,Ja,Je,JE,Jc,Jd],[0x888c888c888c888c,Ja,Je,Jb,Jc,Jd],[Qu,Ja,Jf,Jb,Jc,Jd],[K8,Ja,Jf,Jb,Jc,Jd],[K8,Ja,Je,Jb,Jc,Jd],[0x88cc00cc88cc00cc,Ja,Je,Jb,Jc,Jd],[0x88cc888888cc8888,Ja,Je,Jb,Jc,Jd],[J5,Jw,Ja,Je,Jc,Jd],[J5,Ja,Jf,Jb,Jc,Jd],[J5,Ja,Je,Kd,Jc,Jd],[0x88cccccc88cccccc,Ja,Je,Jb,Jc,Jd],[0x88ff000088ff0000,Ja,Je,Jb,Jc,Jd],[0x88ff888888ff8888,Ja,Je,Jb,Jc,Jd],[Qv,Ja,Jf,Jb,Jc,Jd],[0x8c0c8c0c8c0c8c0c,Ja,Je,Jb,Jc,Jd],[K9,Ja,Jf,Jb,Jc,Jd],[K9,Ja,Je,Jb,Jc,Jd],[0x8c8c0c0c8c8c0c0c,Ja,Je,Jb,Jc,Jd],[0x8c8c88888c8c8888,Ja,Je,Jb,Jc,Jd],[J6,Ja,Jx,Je,Jb,Jd],[J6,Ja,Jf,Jb,Jc,Jd],[J6,Ja,Je,Jb,Ke,Jd],[0x8c8ccccc8c8ccccc,Ja,Je,Jb,Jc,Jd],[0x8ccc8ccc8ccc8ccc,Ja,Je,Jb,Jc,Jd],[Qw,Ja,Je,Jb,Jd],[0x8f8f00008f8f0000,Ja,Je,Jb,Jc,Jd],[0x8f8f88888f8f8888,Ja,Je,Jb,Jc,Jd],[Vq,Ja,Je,JB,Jd],[KH,Ja,Je,Jc,Jd],[KI,Ja,Je,Jb,Jd],[Jt,Ja,Je,KS,Jd],[Jt,Ja,Je,Ke,Jd],[Jt,JP,Je,Jc,Jd],[Jt,Jf,Ji,Jb,Jc,Jd],[Jt,Je,Ji,Jb,Jc,Jd],[Vr,Ja,Je,Jc,Jd],[Jj,Jk,Ja,Je,Jb,Jd],[Jj,Jk,Ja,Je,Jc,Jd],[Jj,Jk,Ja,Je,Jd],[Jj,Ja,Js,Je,Jc,Jd],[Jj,Ja,Jf,Je,Jc,Jd],[Jj,Ja,Jf,Jc,Jd],[Jj,Ja,Je,Jc,Jd],[Jj,Ja,Je,JF,Jd],[Jj,JP,Je,Jc,Jd],[0xa0f000f0a0f000f0,Ja,Je,Jc,Jd],[Jw,Ja,Kl,Je,Jc,Jd],[Jw,Ja,Jf,Je,Jc,Jd],[Jw,Ja,Jf,Jc,Jd],[Jw,Ja,Je,Jc,Jd],[Qx,Ja,Je,Jc,Jd],[Ju,Ja,Je,KP,Jd],[Ju,Ja,Je,Kd,Jd],[Ju,JQ,Je,Jb,Jd],[Ju,Jf,Ji,Jb,Jc,Jd],[Ju,Je,Ji,Jb,Jc,Jd],[Vu,Ja,Je,Jb,Jd],[Jk,Ja,Jr,Je,Jb,Jd],[Jk,Ja,Jf,Je,Jb,Jd],[Jk,Ja,Jf,Jb,Jd],[Jk,Ja,Je,Jb,Jd],[Jk,Ja,Je,JE,Jd],[Jk,JQ,Je,Jb,Jd],[JG,Jf,Ji,Jb,Jc,Jd],[JG,Je,Ji,Jb,Jc,Jd],[Ja,0xaf000f00af000f00,Je,Jb,Jd],[Ja,Jx,Km,Je,Jb,Jd],[Ja,Jx,Jf,Je,Jb,Jd],[Ja,Jx,Jf,Jb,Jd],[Ja,Jx,Je,Jb,Jd],[Ja,Qy,Je,Jb,Jd],[Ja,J7,Jf,Jb,Jc,Jd],[Ja,J7,Je,Jc,JB,Jd],[Ja,J7,Je,Jc,Jd,JJ],[Ja,Jy,Jf,Je,Jc,Jd],[Ja,Jy,Jf,Jb,Jc,Jd],[Ja,Jy,Jf,Jc,Jd],[Ja,Jy,Je,Jc,Jd],[Ja,Qz,Je,Jc,Jd],[Ja,QA,Je,Jb,Jc,Jd],[Ja,VB,Jf,Jb,Jc,Jd],[Ja,J8,Jf,Jb,Jc,Jd],[Ja,J8,Je,Jb,JB,Jd],[Ja,J8,Je,Jb,Jd,JK],[Ja,Jz,Jf,Je,Jb,Jd],[Ja,Jz,Jf,Jb,Jc,Jd],[Ja,Jz,Jf,Jb,Jd],[Ja,Jz,Je,Jb,Jd],[Ja,QB,Je,Jb,Jc,Jd],[Ja,VC,Jf,Jb,Jc,Jd],[Ja,0xbbb0bbb0bbb0bbb0,Je,Jb,Jc,Jd],[Ja,Jp,Jr,Jb,Jc,Jd],[Ja,Jp,Js,Jb,Jc,Jd],[Ja,Jp,Jf,Jb,Jc],[Ja,Jp,Jf,Jb,Jc,Jd],[Ja,Jp,Je,Jb,Jc,JD],[Ja,Jp,Je,Jb,Jc,JJ],[Ja,Jp,Je,Jb,Jc,JK],[Ja,VD,Je,Jb,Jc,Jd],[Ja,VE,Je,Jb,Jc,Jd],[Ja,KL,Je,Jb,Jc],[Ja,KL,Je,Jb,Jc,Jd],[Ja,VF,Je,Jb,Jc,Jd],[Ja,QC,Je,Jb,Jd],[Ja,KM,Je,Jb,Jc],[Ja,KM,Je,Jb,Jc,Jd],[Ja,VG,Je,Jb,Jc,Jd],[Ja,VH,Je,JB,Jd],[Ja,Qa,Js,Je,Jc,Jd],[Ja,Qa,Je,Jc,Jd],[Ja,Qb,Jr,Je,Jb,Jd],[Ja,Qb,Je,Jb,Jd],[Ja,JZ,Ji,Jb,Jc,Jd],[Ja,Jr,Je,KS,Jd],[Ja,Jr,Je,Ke,Jd],[Ja,Jr,Ji,Jb,Jc,Jd],[Ja,J9,Jf,Je,Jc,Jd],[Ja,J9,Jf,Jc,Jd],[Ja,J9,Je,Jc,Jd],[Ja,J0,Ji,Jb,Jc,Jd],[Ja,Js,Je,KP,Jd],[Ja,Js,Je,Kd,Jd],[Ja,Js,Ji,Jb,Jc,Jd],[Ja,Jf,Je,Kc,Jb,Jd],[Ja,Jf,Je,JH,Jc,Jd],[Ja,Jf,Je,JI,Jb,Jd],[Ja,Jf,Kc,Jb,Jd],[Ja,Jf,JH,Jb,Jc,Jd],[Ja,Jf,JH,Jc,Jd],[Ja,Jf,VL,Jb,Jc,Jd],[Ja,Jf,JI,Jb,Jc,Jd],[Ja,Jf,JI,Jb,Jd],[Ja,Jf,VM,Jb,Jc,Jd],[Ja,Jf,0xe0e0a0a0e0e0a0a0,Jb,Jc,Jd],[Ja,Jf,VN,Jb,Jc,Jd],[Ja,Jf,Kv,Jb,Jc,Jd],[Ja,Jf,VO,Jb,Jc,Jd],[Ja,Jf,0xee00aa00ee00aa00,Jb,Jc,Jd],[Ja,Jf,VP,Jb,Jc,Jd],[Ja,Jf,Kw,Jb,Jc,Jd],[Ja,Jf,VQ,Jb,Jc,Jd],[Ja,Jf,Ji,Jb,Jc,Jd],[Ja,Jf,Ji,Jb,Jc,JD],[Ja,Ka,VR,Jb,Jc,Jd],[Ja,Kb,VS,Jb,Jc,Jd],[Ja,J3,Ji,Jb,Jc,Jd],[Ja,JW,Qe,Jb,Jc,Jd],[Ja,JX,Qf,Jb,Jc,Jd],[Ja,Je,Kc,Jb,Jd],[Ja,Je,QF,Jc,Jd],[Ja,Je,JH,Jc,Jd],[Ja,Je,QG,Jb,Jd],[Ja,Je,0xd5c0d5c0d5c0d5c0,Jb,Jc,Jd],[Ja,Je,Kt,Jb,Jc],[Ja,Je,Kt,Jb,Jc,Jd],[Ja,Je,0xd5d5c0c0d5d5c0c0,Jb,Jc,Jd],[Ja,Je,0xdc50dc50dc50dc50,Jb,Jc,Jd],[Ja,Je,VL,Jb,Jc,Jd],[Ja,Je,JI,Jb,Jd],[Ja,Je,Ku,Jb,Jc],[Ja,Je,Ku,Jb,Jc,Jd],[Ja,Je,0xdd55cc00dd55cc00,Jb,Jc,Jd],[Ja,Je,VM,Jb,Jc,Jd],[Ja,Je,0xeaeaeeeeeaeaeeee,Jb,Jc,Jd],[Ja,Je,0xeaeeeaeeeaeeeaee,Jb,Jc,Jd],[Ja,Je,VO,Jb,Jc,Jd],[Ja,Je,0xeeaaeeeeeeaaeeee,Jb,Jc,Jd],[Ja,Je,0xeeaeeeaeeeaeeeae,Jb,Jc,Jd],[Ja,Je,VQ,Jb,Jc,Jd],[Ja,Je,0xeeeaeeeaeeeaeeea,Jb,Jc,Jd],[Ja,Je,VR,Jb,Jc,Jd],[Ja,Je,VS,Jb,Jc,Jd],[Ja,Je,Qe,Jb,Jc,Jd],[Ja,Je,Qf,Jb,Jc,Jd],[JP,Jr,Je,Jc,Jd],[JQ,Js,Je,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 293) (nx := s3_x_4) (decHints s3_P 1256 [0xb9b98fb31df171df,0x0faf182f20fdb5cd,0x6cf0e5f26af680df,0xcf9cf10207f024bf,0x1df20173f0133f01,0xf02d51dfe51df053,0xc51df03d5b104bc0,0x061df034df41df03,0x51df015f005f005f,0x4280df4afa6f15ff,0x127c0df3c2c6b5bf,0xbf2bf6bf11f1c03c,0xbadcbabcaf52fab3,0x01f9cbc8cbdfbace,0xddd0cccc1b59120c,0xfa41dfe41df32f9c,0x51df39febb41dff8,0xf5fb19fb4fa41df6,0x9f851dfb41dfa51d,0xb4ff8f0934d3d091,0xc851df4de41df093,0xbada51df651df3da,0x0bb120ab539f32f1,0xf161dfbb12f03e8f,0xf4d841df042f661d,0x151df030dc12ed12,0xd0c0f22f29fdc09f,0xdfa5ffd09f051df3,0x2f7c21f56fdafda0,0x1df4f0dfecec31f6,0xea0df95f21f31f76,0x5f45f2d41f1bfc5f,0x55ffcfcbf00f00f5,0xb75f75f51f51f41f,0xa06d02b65f5c65f9,0xdf030f4f07d0e4f0,0x120af1af570df470,0xf85f029d0df870df,0xbcf00f0970df420d,0x00f85f08d970df4b,0x20df10f017f72f12,0xf09d5becfec02af6,0xfd8fdcf7cec10f2a,0xdd11df021cfd8fcc,0x16cfc8fc11dfc8f2,0xf446f36f0cb3b8f0,0x3f51b61f3af53f63,0xc7f42f1d064fc0fd,0x18ff7f38f49fa7f0,0xf4cf69f08f0cf59f,0x08f921df79f2cff7,0x031df18f131dfc4f,0xd7c084facfd4f2cf,0x8f00af33cf28f062,0x1df4cf7c031df2d3,0xf98f821df911df13,0x11df084f10cfb31d,0xbacf921df0294fab,0xf49f1ba4fa21df02,0x4f79f59fd3fc4f69,0x1dfd7f020201010d,0x8cf58fe7f017cf32,0xdf78f01253f01302,0xf0306a8f88f01c31,0x018cf58f7cfd7f98,0x84f02531df020102,0x1acf019cf0194f02,0xf06c4f01b102a4f0,0xf25afa268f2d011d,0xdf7c01205cf68f7a,0xf12b8af10274fe11,0xb0102aaf48f74f9a,0x116fbaf0dbaf26f9,0x3d92f0133f092f10,0x0110f71f0310fb5f,0x5fa61df57f010101,0x71fb61df07f0df1b,0xfa2f0da2f5ceaf02,0x2f024bf0b2f202d2,0x5f40f0385f30f4db,0x7f2f0df010102018,0x0fb0f03f0df230f9,0x2012102010101214,0x014f2bd5f04c9521,0xd5fc2fa2f2b77ffc,0xf8c50f0f5f67f24f,0xf2dbfc2f0d9b0d34,0x4fa0eaf10d2f10f5,0xcd5fe2fbafaebf01,0x24f9c0bf006f67ff,0x144fe2f0d5c0d34f,0x16f201020102006f,0x6fa7fb11df026f20,0x4fa4f46f1da21df3,0x5b81ffd91f5b09f9,0xfed66f4b12fdc60f,0x4c0f42fbb03f4bf2,0xebf951df77fb51df,0xb030ab4c5908b0df,0xf042f951df9cb5c9,0x0fb51dfbc76f5cc2,0x5fbd7b0dfe2f09bc,0x01020102faf0201e,0x8b0df10201020102,0xbf76f50f7b0df04c,0x41ff2f21f81fab90,0x160fb7f2fbf87f1b,0xbc7f64fd3f03f54f,0x020102042f0c0f0c,0x570ff3fb2f13ff3f,0xb2fcd86f70f13f04,0xf04f01010196f45f,0x1f045a1f04f92f23,0xf62f92fddb1f23fa,0xf8f0df43fe3f1c0d,0x1fa3f0b6f102ac0d,0x1090fa2c6f3e0dfd,0x0d6f7bf8bf2b3af0,0xcc0e1f7bf27fa61f,0xf3d0dfd6f4d0df7b,0x63fc3f93fcce6fe1,0xf27f0203d0df18bf,0x102f6fa202014d0d,0xf83ff1f06cf1ff1f,0x6f6da3f12b93f273,0xf107fa0ff6f0b3ff,0xf02f6bf1b453fac3,0xd4fe6f5bf4c02fa6,0xf6c8c0dfc1f7c0df,0xf63f7bc6fb3fac0d,0xbf05453f9bf37f02,0x83f80fe6f1b4bbfa,0x3f63f1bd1fa0f43f,0x0df90f0c5fcbf40d,0xf1030dfe4f0e4f2f,0xdf40e4f103f0df90,0xf4f57fb6f0daf4f0,0x2017f0dfb6f0f4f0,0x2010aaf1f4f7de3f,0x0f209af1082f2010,0xffc83f31fb1f6c02,0x7f34f14f44fdbf24,0x02b64f254f65fdb6,0xf202b9b01f87fa1f,0x7f6d1b0f75f0108a,0x06af106dd2f011f9,0xfb3f0680df107af1,0xac7f1b7fa0f55f86,0xaf10a5c0cfbf70f0,0x51f011bd4fcb1b05,0x01ca61df7d1b61df,0xf2b59fd7f207d16f,0x11df7c36f28f6b49,0x7cda0df48f74f6dc,0x3cf2c69fa79f58f1,0xea0df5cf68f2d46f,0x8f870df78f72f02d,0x7cf78f98f3cc4f38,0xdfa8fc31df8cf88f,0xdccfbcfc8fe4f1f0,0x101ecfd8ff4f47f7,0x20281fb5f6c01020,0xffcf220df71f83f0,0xb3f01220df1bf095,0x40fa0f0101f2f30f,0xfc10dfd10df320df,0x320df56f0a5f761d,0x10df2bff8f4af32f,0x280df39f3d730dfd,0x530dfc10df3bfb4f,0x5b60f5b091f9d04d,0x54b03f4b066f8d03,0xf37f1afcb02fcb1b,0xdf2130dfe8f1019b,0x51df1d10df3d1161,0x1df20229f1330df1,0xf012361dfb20df64,0x0120222f0b20df09,0xdf1c10df4d1730df,0x021561dfa20df741,0x01661df0a20df12f,0x2bbfabf01530df01,16]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 653 = s3_d_5.length := rfl
def s3_d_6_0 : List (List Nat) := [[QT,Jh,Ja,Je,Jb,Jc,Jd],[Qo,Jh,Ja,Je,Jb,Jc,Jd],[Qo,Jg,Ja,Je,Jb,Jc],[Kx,Jg,Ja,Je,Jb,Jc],[Kf,Jh,Ja,Je,Jb,Jc,Jd],[Kf,Jg,Ja,Je,Jb,Jc],[Kf,Jt,Ja,Je,Jc,Jd],[Kf,Ja,Jr,Je,Jc,Jd],[Kg,Jh,Ja,Je,Jb,Jc,Jd],[Kg,Jg,Ja,Je,Jb,Jc],[Kg,Ju,Ja,Je,Jb,Jd],[Kg,Ja,Js,Je,Jb,Jd],[QU,Jh,Ja,Je,Jb,Jc,Jd],[KU,Jh,Ja,Je,Jb,Jc,Jd],[KU,Jm,Ja,Je,Jb,Jd],[KV,Jm,Ja,Je,Jb,Jd],[Kh,Jh,Ja,Je,Jb,Jc,Jd],[Kh,Jm,Ja,Je,Jb,Jd],[Kh,Jt,Ja,Je,Jc,Jd],[Kh,Ja,Jr,Je,Jc,Jd],[Ki,Jh,Ja,Je,Jb,Jc,Jd],[Ki,Jm,Ja,Je,Jb,Jd],[Ki,Jq,Ja,Je,Jb,Jc,Jd],[QV,Jh,Ja,Je,Jb,Jc,Jd],[KW,Jh,Ja,Je,Jb,Jc,Jd],[KW,Jl,Ja,Je,Jc,Jd],[KX,Jl,Ja,Je,Jc,Jd],[Kj,Jh,Ja,Je,Jb,Jc,Jd],[Kj,Jl,Ja,Je,Jc,Jd],[Kj,Ju,Ja,Je,Jb,Jd],[Kj,Ja,Js,Je,Jb,Jd],[Kk,Jh,Ja,Je,Jb,Jc,Jd],[Kk,Jl,Ja,Je,Jc,Jd],[Kk,Jq,Ja,Je,Jb,Jc,Jd],[Jn,Ja,Jf,Je,Jb,Jc,Jd],[Jn,Ja,Jf,Jb,Jc,Jd],[Jn,Ja,Je,Jb,Jc,Jd],[Ky,Ja,Je,Jb,Jc,Jd],[Kz,Ja,Je,Jb,Jc,Jd],[JL,Ja,Jf,Je,Jb,Jc,Jd],[JL,Ja,Jf,Jb,Jc,Jd],[JL,Ja,Je,Jb,Jc,Jd],[Q0,Ja,Js,Je,Jb,Jc,Jd],[Q0,Ja,Je,Jb,Jc,Jd],[JM,Ja,Jf,Je,Jb,Jc,Jd],[JM,Ja,Jf,Jb,Jc,Jd],[JM,Ja,Je,Jb,Jc,Jd],[Jv,Jl,Ja,Jb,Jc,Jd],[Jv,Jm,Ja,Jb,Jc,Jd],[Jv,Jg,Ja,Jb,Jc,Jd],[Jv,Jt,Ja,Jb,Jc,Jd],[Jv,Ju,Ja,Jb,Jc,Jd],[Jv,JG,Ja,Jb,Jc,Jd],[JS,Ja,Js,Je,Jb,Jc,Jd],[JS,Ja,Je,Jb,Jc,Jd],[Q1,Ja,Jr,Je,Jb,Jc,Jd],[Q1,Ja,Je,Jb,Jc,Jd],[JT,Ja,Jr,Je,Jb,Jc,Jd],[JT,Ja,Je,Jb,Jc,Jd],[KY,Jh,Ja,Je,Jb,Jc,Jd],[KY,Ja,Je,Jb,Jc,Jd],[KZ,Jh,Ja,Je,Jb,Jc,Jd],[KZ,Ja,Je,Jb,Jc,Jd],[Jo,Jh,Ja,Je,Jb,Jc,Jd],[Jo,Jg,Ja,Je,Jb,Jc,Jd],[Jo,Ja,Jf,Je,Jb,Jc,Jd],[Jo,Ja,Jf,Jb,Jc,Jd],[Jo,Ja,Je,Jb,Jc,Jd],[Jh,Jl,Ja,Je,Jb,Jc,Jd],[Jh,Jm,Ja,Je,Jb,Jc,Jd],[Jh,Jg,Ja,Je,Jb,Jc,Jd],[Jh,Jq,Ja,Jb,Jc,Jd],[Jh,Jt,Ja,Je,Jb,Jc,Jd],[Jh,Ju,Ja,Je,Jb,Jc,Jd],[Jh,JG,Ja,Je,Jb,Jc,Jd],[Jh,Ja,J7,Je,Jb,Jc,Jd],[Jh,Ja,J8,Je,Jb,Jc,Jd],[Jh,Ja,Jp,Je,Jb,Jc,Jd],[Jh,Ja,Jr,Jb,Jc,Jd],[Jh,Ja,Js,Jb,Jc,Jd],[Jh,Ja,Jf,Jb,Jc,Jd],[Jh,Ja,Je,J4,Jb,Jc,Jd],[Jh,Ja,Je,KO,Jb,Jc,Jd],[Jh,Ja,Je,Jb,Qi,Jc,Jd],[Jh,Ja,Je,Jb,Ko,Jc,Jd],[Jh,Ja,Je,Jb,KR,Jc,Jd],[Jh,Ja,Je,Jb,Jc,Qm,Jd],[Jh,Ja,Je,Jb,Jc,Kq,Jd],[Jh,Ja,Je,Jb,Jc,JB,Jd],[Jh,Ja,Je,Jb,Jc,Jd,QS],[Jh,Ja,Je,Jb,Jc,Jd,JD],[Jh,Ja,Je,Jb,Jc,Jd,JJ],[Jh,Ja,Je,Jb,Jc,Jd,JK],[KB,JG,Ja,Je,Jb,Jc,Jd],[KB,Ja,Je,Jb,Jc,Jd],[JU,Ju,Ja,Je,Jb,Jc,Jd],[JU,Ja,Je,Jb,Jc,Jd],[JV,Jt,Ja,Je,Jb,Jc,Jd],[JV,Ja,Je,Jb,Jc,Jd],[0x5000500050005000,Ja,Je,Jb,Jc,Jd],[KC,Jg,Ja,Je,Jb,Jc,Jd],[KC,Ja,Je,Jb,Jc,Jd],[Jl,Jm,Ja,Je,Jb,Jc,Jd],[Jl,Jg,Ja,Je,Jb,Jc,Jd],[Jl,J6,Ja,Je,Jb,Jc,Jd],[Jl,Jt,Ja,Je,Jc,Jd],[Jl,Ja,Jx,Je,Jb,Jc,Jd],[Jl,Ja,Jx,Je,Jb,Jd],[Jl,Ja,Km,Je,Jb,Jc,Jd],[Jl,Ja,Jr,Je,Jc,Jd],[Jl,Ja,Js,Je,Jb,Jc,Jd],[Jl,Ja,Jf,Je,Jb,Jc,Jd],[Jl,Ja,Jf,Jb,Jc,Jd],[Jl,Ja,Je,J4,Jc,Jd],[Jl,Ja,Je,KO,Jc,Jd],[Jl,Ja,Je,Jb,Jc,Jd],[Jl,Ja,Je,Jb,Ke,Jd],[0x5050f0f05050f0f0,Ja,Je,Jb,Jc,Jd],[0x50f050f050f050f0,Ja,Je,Jb,Jc,Jd],[KD,Jg,Ja,Je,Jb,Jc,Jd],[KD,Ja,Je,Jb,Jc,Jd],[Jm,Jg,Ja,Je,Jb,Jc,Jd],[Jm,J5,Ja,Je,Jb,Jc,Jd],[Jm,Jw,Ja,Je,Jb,Jc,Jd],[Jm,Jw,Ja,Je,Jc,Jd],[Jm,Ju,Ja,Je,Jb,Jd],[Jm,Ja,Kl,Je,Jb,Jc,Jd],[Jm,Ja,Jr,Je,Jb,Jc,Jd],[Jm,Ja,Js,Je,Jb,Jd],[Jm,Ja,Jf,Je,Jb,Jc,Jd],[Jm,Ja,Jf,Jb,Jc,Jd],[Jm,Ja,Je,J4,Jb,Jd],[Jm,Ja,Je,Jb,KR,Jd],[Jm,Ja,Je,Jb,Jc,Jd],[Jm,Ja,Je,Kd,Jc,Jd],[0x5500ff005500ff00,Ja,Je,Jb,Jc,Jd],[K0,Ja,Je,Jb,Jc,Jd],[Jg,Jq,Ja,Je,Jb,Jc,Jd],[Jg,JY,Ja,Je,Jb,Jc,Jd],[Jg,Jt,Ja,Je,Jb,Jc,Jd],[Jg,Jj,Ja,Je,Jb,Jc,Jd],[Jg,Jj,Ja,Je,Jc,Jd],[Jg,Ju,Ja,Je,Jb,Jc,Jd],[Jg,Jk,Ja,Je,Jb,Jc,Jd],[Jg,Jk,Ja,Je,Jb,Jd],[Jg,JG,Ja,Je,Jb,Jc],[Jg,JG,Ja,Je,Jb,Jc,Jd],[Jg,Ja,Jr,Je,Jb,Jc,Jd],[Jg,Ja,Js,Je,Jb,Jc,Jd],[Jg,Ja,Jf,Je,Jb,Jc],[Jg,Ja,Jf,Je,Jb,Jc,Jd],[Jg,Ja,Jf,Jb,Jc],[Jg,Ja,Jf,Jb,Jc,Jd],[Jg,Ja,Je,KO,Jb,Jc],[Jg,Ja,Je,Jb,KR,Jc],[Jg,Ja,Je,Jb,Jc,Jd],[Jg,Ja,Je,Jb,JF,Jd],[Jg,Ja,Je,JE,Jc,Jd],[K1,Ja,Je,Jb,Jc,Jd],[K2,Ja,Je,Jb,Jc,Jd],[JN,Ju,Ja,Je,Jb,Jc,Jd],[JN,Ja,Je,Jb,Jc,Jd],[0x5f005f005f005f00,Ja,Je,Jb,Jc,Jd],[JO,Jt,Ja,Je,Jb,Jc,Jd],[JO,Ja,Je,Jb,Jc,Jd],[K3,Ja,Je,Jb,Jc,Jd],[K4,Ja,Je,Jb,Jc,Jd],[JA,Jq,Ja,Je,Jb,Jc,Jd],[JA,Ja,Je,Jb,Jc,Jd],[K6,Ja,Je,Jb,Jc,Jd],[K7,Ja,Je,Jb,Jc,Jd],[JC,Ja,Jf,Je,Jb,Jc,Jd],[JC,Ja,Jf,Jb,Jc,Jd],[JC,Ja,Je,Jb,Jc,Jd],[Jq,Ja,Jf,Jb,Jc,Jd],[Jq,Ja,Je,Jb,Jc,JB,Jd],[Jq,Ja,Je,Jb,Jc,Jd,V0],[Jq,Ja,Je,Jb,Jc,Jd,JD],[Jq,Ja,Je,Jb,Jc,Jd,JJ],[Jq,Ja,Je,Jb,Jc,Jd,JK],[JY,Ja,Je,Jb,Jc,Jd],[J5,Ja,Je,Jb,Jc,Jd],[J6,Ja,Je,Jb,Jc,Jd],[Vq,Ja,Je,Jb,Jc,Jd],[0xa0a00000a0a00000,Ja,Je,Jb,Jc,Jd],[Jt,Ja,Jf,Je,Jb,Jc,Jd],[Jt,Ja,Jf,Jb,Jc,Jd],[Jt,Ja,Je,Jb,Jc,Jd],[Jt,Ja,Je,Ko,Jc,Jd],[Jt,Ja,Je,Jc,JB,Jd],[Jt,Ja,Je,Jc,Jd,JJ],[0xa0a0aaaaa0a0aaaa,Ja,Je,Jb,Jc,Jd],[Jj,Ja,Je,Jb,Jc,Jd],[Jj,Ja,Je,Jc,Jd],[Vs,Ja,Je,Jb,Jc,Jd],[Jw,Ja,Je,Jb,Jc,Jd],[Jw,Ja,Je,Jc,Jd],[Vt,Ja,Je,Jb,Jc,Jd],[0xaa000000aa000000,Ja,Je,Jb,Jc,Jd],[Ju,Ja,Jf,Je,Jb,Jc,Jd],[Ju,Ja,Jf,Jb,Jc,Jd],[Ju,Ja,Je,Jb,Jc,Jd],[Ju,Ja,Je,Jb,Kq,Jd],[Ju,Ja,Je,Jb,JB,Jd],[Ju,Ja,Je,Jb,Jd,JK],[0xaa00aaaaaa00aaaa,Ja,Je,Jb,Jc,Jd],[Jk,Ja,Je,Jb,Jc,Jd],[Jk,Ja,Je,Jb,Jd],[Vv,Ja,Je,Jb,Jc,Jd],[Vw,Ja,Je,Jb,Jc,Jd],[0xaaa0aaa0aaa0aaa0,Ja,Je,Jb,Jc,Jd],[JG,Ja,Jf,Je,Jb,Jc,Jd],[JG,Ja,Jf,Jb,Jc,Jd],[JG,Ja,Je,Jb,Jc,Jd],[JG,Ja,Je,Jb,Jc,JD],[KJ,Ja,Je,Jb,Jc,Jd],[KJ,Je,Jb,Jc,Jd],[KK,Ja,Je,Jb,Jc,Jd],[KK,Je,Jb,Jc,Jd],[0xaaaa2222aaaa2222,Ja,Je,Jb,Jc,Jd],[0xaaaaa0a0aaaaa0a0,Ja,Je,Jb,Jc,Jd],[0xaaaaaa00aaaaaa00,Ja,Je,Jb,Jc,Jd],[Ja,0xaaaaeeeeaaaaeeee,Je,Jb,Jc,Jd],[Ja,JP,Je,Jb,Jc,Jd],[Ja,JQ,Je,Jb,Jc,Jd],[Ja,Vx,Je,Jb,Jc,Jd],[Ja,Vy,Je,Jb,Jc,Jd],[Ja,Kl,Je,Jb,Jc,Jd],[Ja,0xaaffaaaaaaffaaaa,Je,Jb,Jc,Jd],[Ja,Vz,Je,Jb,Jc,Jd],[Ja,Jx,Je,Jb,Jc,Jd],[Ja,Jx,Je,Jb,Jd],[Ja,VA,Je,Jb,Jc,Jd],[Ja,Km,Je,Jb,Jc,Jd],[Ja,0xafafaaaaafafaaaa,Je,Jb,Jc,Jd],[Ja,J7,Je,Jb,Jc,Jd],[Ja,J8,Je,Jb,Jc,Jd],[Ja,Jp,Je,Jb,Jc,Jd],[Ja,VH,Je,Jb,Jc,Jd],[Ja,JZ,Jf,Je,Jb,Jc,Jd],[Ja,JZ,Jf,Jb,Jc,Jd],[Ja,JZ,Je,Jb,Jc,Jd],[Ja,Jr,Jf,Jb,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_6_0 : LevelN true s3_T 6 s3_d_6_0 := levelStep_fast (nl := 653) (nx := s3_x_5) (decHints s3_P 2398 [0xb0f6db0a7f49d2df,0xdf128fd11dff7f2d,0x1df5c1df7d1dfe81,0x102ac1df8c1df06c,0xb03099f401f81df6,0x3cbf6cf93facf5b4,0x91df207ce11df97f,0x4c1df3c1dfea1df0,0xf202029c029c1df0,0x8c2742df0942dfa9,0xf03037d2df202020,0x78f6ca4f0202a92d,0xf10e7f3cf64f3d3f,0xdf1c1dfda1df191d,0x10101fb7c1df02c1,0xb1c52df0e52dfc9f,0x03038d2df101010e,0xd3b901701011a2df,0x138f911dfd7f4cf1,0x0481df381df8d1df,0x71df01781df681df,0x323f841dfac03018,0xf9d1df971df2044f,0xc20b9f202020281d,0xf02f9f203032010b,0x821dfdbf396fa41d,0x0e1dfb71dfab0c7f,0xdfad581df181df01,0xd028bd0d12df2532,0x8f0cf08f74ffc0bc,0x049fb61df1e1df21,0x302061df0179f69f,0x014f376fa51dfdd0,0xa61df4e1df161df1,0x010cc10d9f101010,0xc51df01e9f103031,0x0011df48f67f303f,0xf01be1df361df11f,0xdf1342df52f59f39,0x5a2df030501f0a12,0x62f0af21f136a2df,0x2df61f5d51f8b45f,0x8a2df85f03af3c6b,0xf870df2afbb9a2df,0xdf072f3ca2dfba2d,0xdfecfd61f51f3970,0xaf00f570df31f470,0x18b55f65f41f72f1,0x2df10fb2df201013,0x10f75f128b18b57c,0x31eb2df20101318b,0xe0f8c2df9c2df101,0x14af2e0fa5f95f12,0xf100c2df10232013,0xaf12f0f2c2df3c2d,0x2df027af1f0f6af5,0xdf3cf10dfaaf024a,0xaf20f0632df0c972,0xf9af8af92f7a2dfb,0x202020f10df20f82,0xfd0f202102db2df0,0xf40f01d92df020f9,0x2df1c282dfbbe10d,0xaf30fe92dfb2f0b2,0x0df30f71fa2fb5fc,0x0101f92df01010e1,0x06fdaffafc5f4c08,0xfc2f9beafd5f074c,0xfd2fe5f99f049be2,0xc4c00b50f50f5cf5,0x50f50f069b9b03b4,0xf82df1bf101592df,0x8d18d692df36f06b,0x256f08d0126f016f,0x792df020102e9f01,0xf09d02c392df81f2,0x02bf9d2892dfda0d,0x7f35ff2f09d023bf,0xdfb11df7f0df1cf3,0x92df12028266f8f0,0x0f192df292df2020,0x0df921df02f25f86,0x17186f57fc11df3f,0xe82df101772df210,0x21df1b5770fd82df,0x0f4f0df58f2f0dfa,0x1df00d1dfd1f63f8,0xc1f45b1df4b1df3b,0x1b1f5bff6fa6f07f,0xd72df372df0722df,0x6b2dff1f421f17f6,0xdf04d0df91f5d33f,0x13f572df472df7c0,0x2dfe72df43f3d0df,0xf682df782dfb6ff7,0xfb1f53fecfdf1f33,0x517f4b5fd6f8afc6,0x8c0df09d0df24c1f,0xac0df06bf1672df2,0x0f480f6d1f082df1,0x37f32035f27be1f9,0x025f121f0df321df,0xf0541abf68f02f31,0x2cf9bf5cf1b35b1d,0x12412df80fc3fbbf,0x2018b1e0f1f0f27f,0xdbd1f412df0910cd,0xf90fe3f20fc47f31,0x304ff3f2bf21482d,0x2582dfe1f24f101d,0x0b0f7b30d34f16f1,0xf70f072df060f5d1,0x82df47f87f7ba72d,0x54f62f88f2682df7,0x66f20b7f20131c3f,0x6f1012020fce3f20,0x2df010101d24f108,0xf382dfa1fb72df17,0x063fb7f377f34ff3,0xf54882df0b0f87f6,0x982df272df0a7f54,0x03ebf04fb82dfa3f,0x2dfa0fa82dfc72df,0x202384f13fbf0dc8,0x94f184f9cf264101,0xf0b8f172023dcf16,0xbd8f1dcfecf2182d,0x9f1eb641dfccfcf3,0xdf0f41df1010b231,0xf0b4d119fb4f2872,0x2df318c12fbc651d,0xfc91dfd9f0b9f204,0xe51df022b1df1b1d,0xa9f2f32df32d51df,0xdf020102f62df020,0xf561df022b1df0b1,0x32dfe32df232f51d,0x19f10842df12320c,0x7d2010104c22f29f,0xd212b62df02c32df,0x2df052fc5f661dfd,0x2df023232daf02b6,0x2832f3bf210202b9,0x212171df1015c2df,0xdf360f932df6c2df,0x02271dfc62df0d32,0xf0caa2df91f0832f,0x62df661df22f832d,0xff51df22f31fc4fd,0x020101010108761d,0x0df202d9f0201802,0x9f0842df2e32df83,0xdf0201a32df3202d,0xd0f2732df3202a62,0xa1df0a1df02d9f02,0x71df1671dffa1df7,0x1b52df010332df35,0xdffa1dff91df0c9f,0x232df13771df1c71,0xf6d10201010032df,0xfac12752df01032d,0x52df213add5fd71d,0x9b89fa71dfdcf20d,0xc2df1c2f01752df0,0x1313121981df2021,0xf26f1201012a2df0,0xd22dfbc2df17081d,0xf852df0132df370f,0x13f07081df01a81d,0x71dfc22df1cda2df,0x0f881df89f952dfd,0x07f71df771df89f0,0x2107010201010102,0x32df930df1010b9f,0x1010d52df1b9f012,0x10652df210e22df3,0x102010a22df3a1f0,0x1dfc81dfb81df020,0x12df2e12df80f5d8,0x922dfc1f4391df1b,0x1622df822df522df,0x91df010102491df0,0x91df01d42df02025,0x1df522df2ba6f028,0x1df452df0d91df67,0x1df2f42dfe42df69,0xdf791df0202020e9,0x1dfe5f4b991dfa91,0x11a1df010102fbb9,0x14a1df0201e42df0,0xfe51df622dfa5bf0,0xf691df662df08a1d,0x09a1df1f42dfd42d,0x5a1df2a1df010101,0xc6a1dff5f5b3a1df,0x84f1ba1df2ca1df9,0x250faa1df0102012,0xdf020390f2c4c2df,0xb1df25afec1df262,0xdf03e1f6bac2df17,0xdf1095ffc1df1052,0xf491df4b1f1409b1,0xdfab1df791dfbb1d,0x91df45fbc1df12a1,0xf407b1df120c3f43,0xf0722df7b6409b1d,0x5f0d1df362df152d,0x1df43cb1dfb1f047,0x1df0c1df0d51df29,0xb1df571df991df89,0x291df3a1df4a1dff,0x55f41fcc1dfdb1df,0x1dff51df591dfb1f,0xf82f6b1df771df1a,0x1df05d37b71f8b1d,0x62df5a1df252dfa9,0xdf65fdc1dfaa1df4,0x016a1df020104aa1,0x1020101b91df0202,0x7a1dfa9fc91df040,0xff6f99f040101c9f,0x2dfd91df0822df42,0xfba1dfc9f7a1df45,0x7ffb1dfab1dfba1d,0xf0c91df922dfc0f0,0xa1df662df8a1dfa9,0x0c1dfbb1dfca1dfc,0xf1d1df0422df3a3f,0xdf1d1df162df2d1d,0x1df0322df3a0f3d1,0xd1df5d1dfc42df4d,0x1a71df01026d1df5,0x0902df3b8f0bd1df,0xfcd1df542dfad1df,0x0dd1df1a71df01c9,0xf210402df31ed1df,0x1df229f0102010b9,0xf0202df3f41df06e,0x42df5e1dfa9f7e1d,0x1df08e1df129f016,0x2142df1202835f9e,0xf21ce1df82242df0,0x1502df2101725f01,0xd12fe1df71432df0,0xc12df2f12df80f5b,0x1c0df456f1df27f1,0x2df23f1df0af1df2,0xf14f1df09f1df130,0xf8f1df4127f4a02d,0xef1df0120b127f1d,0xb2102df10b002df1,0xb702df1df1df0123,0x12df94f41802df23,0xdf7b33f10f51f610,0xdf602dfde1df0ff1,0x1df8f1df5f1df0f1,0x12dff02dfe02df7f,0x91dfd02df33f51f1,0x2df5d65d14126162,0x1df002df7b80f071,0xdf5dfe1df702dfce,0x1df8f1df6f1df512,0x22df122df022df7f,0x91df612df80f0af2,0x12df412f1df02133,0xdf612df541712df5,0xbf1df010102df712,0xdf010802df3812df,0x02c1f403912dfcf1,0x0210722df1b41012,0x2f71f1df0d22df72,0xdf1018207132df10,0xdf237f8ee1df0932,0xf0102951df318d32,0x01012851df31442d,0x002dff41dfec2df1,0x01b42df8e1df04d3,0x3c1b2dfff1df00b2,0x1df6e1df22fe41df,0xf22f470dfa42df9e,0x01010b00b9af591d,0x1a40df1e1df0b4f1,0x1df0442df651df10,0xe1df12f102df014e,0x09f311d1dfbe1dfa,0x51df3202b40df010,0x0552df2020202021,0x22e1df02051df2b2,0xdf029bf2b27e1df0,0xb052dfc91df02c71,0x2f2b0252df152df2,0x2a30df010f8f310d,0xdf6d20202013d320,0x6d13e1df02101b41,0x2df101f91df01abf,0x0b0eaf6d0952df85,0x10741df310200b01,0x02dfb8f1d2df1010,0x062dfdd1df0d8f37,0x5b2df602df03b101,0x1dfbd1df89fa8fbb,0xf89f570dff52dfed,0x01023b03ba2f1a1d,0x2540df8d1df0ecf2,0x9d1df0442dffcf20,0xd1df641df802df02,0xccf315d1df0e1dff,0x0bcf3101640df020,0x10762df101010101,0x1df01371df01c8fa,0x01561df01bbfa1cd,0x362dfa262df7a1df,0x31df3105ca0462df,0x203b012b30df020c,0x410b31df310103b0,0x35d061962df94f5d,0x862df99faa1df07b,0x01012606aa1df1af,0x01d4f7d1df019cf2,0x430df1010531df31,0x30df1da1df010d3f,0x07cf31da1df08cf4,0xdf010cbf630df101,0x1df098f630df1ea1,0x31df3101060106ea,0xf204040031df3101,0x320942df26cff20d,0xe20df1020a9f293f,0x06c310e52df1078f,0x240df0707010c9f1,0xdf020b9f223f3201,0xf0104bf3d22dffa1,0x22df0030dfe2f0e4,0xb0df310808096f3f,0x1f0df7d101010208,0x17b0df7d10b1df02,0x62df202471df0120,0x0df0faf7d0d62dfc,0x0d9f1076f3102074,0x0cb3932df2b1df01,0xf0230df06f0f4f02,0x21020b2003f3b32d,0x2df072df0bb51df0,0x012013b1272df217,0x1b72dfa72df3be8f,0x2df6412df8bc72df,0x1202b02df5b1df88,0x82df6482df4d1f10,0x982df682df782df5,0xdf0201aba82df11f,0xf1df720df209d492,0xdf91f680dffa2dff,0xb1df761df0c6f992,0xf20ff2fea0df20f6,0x002df0202020720d,0xc92df60f6af0b2df,0x81f037b1df32f90f,61538095]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_d_6_1 : List (List Nat) := [[Ja,Jr,Je,Ko,Jc,Jd],[Ja,Jr,Je,Jc,JB,Jd],[Ja,Jr,Je,Jc,Jd,JJ],[Ja,QD,Je,Jb,Jc,Jd],[Ja,Qc,Je,Jb,Jc,Jd],[Ja,Kr,Je,Jb,Jc,Jd],[Ja,Kr,Jb,Jc,Jd],[Ja,0xc8c8c8c8c8c8c8c8,Je,Jb,Jc,Jd],[Ja,J0,Jf,Je,Jb,Jc,Jd],[Ja,J0,Jf,Jb,Jc,Jd],[Ja,J0,Je,Jb,Jc,Jd],[Ja,Js,Jf,Jb,Jc,Jd],[Ja,Js,Je,Jb,Kq,Jd],[Ja,Js,Je,Jb,JB,Jd],[Ja,Js,Je,Jb,Jd,JK],[Ja,QE,Je,Jb,Jc,Jd],[Ja,Qd,Je,Jb,Jc,Jd],[Ja,Ks,Je,Jb,Jc,Jd],[Ja,Ks,Jb,Jc,Jd],[Ja,0xcc88cc88cc88cc88,Je,Jb,Jc,Jd],[Ja,VK,Je,Jb,Jc,Jd],[Ja,Jf,Je,Ji,Jb,Jc,Jd],[Ja,Jf,Je,Jb,Jc,JD],[Ja,Jf,Ji,Jb,Jc,Jd],[Ja,Jf,Jb,Jc,Jd],[Ja,Jf,Jb,Jc,JD],[Ja,Ka,Je,Jb,Jc,Jd],[Ja,Ka,Jb,Jc,Jd],[Ja,Kb,Je,Jb,Jc,Jd],[Ja,Kb,Jb,Jc,Jd],[Ja,KN,Je,Jb,Jc,Jd],[Ja,KN,Jb,Jc,Jd],[Ja,J3,Je,Jb,Jc,Jd],[Ja,J3,Jb,Jc,Jd],[Ja,JW,Je,Jb,Jc,Jd],[Ja,JW,Jb,Jc,Jd],[Ja,JX,Je,Jb,Jc,Jd],[Ja,JX,Jb,Jc,Jd],[Ja,Je,Kv,Jb,Jc,Jd],[Ja,Je,Kw,Jb,Jc,Jd],[Ja,Je,Ji,Jb,Jc,Jd],[Ja,Je,J4,JB,Jd],[Ja,Je,QH,Jc,Jd],[Ja,Je,QI,Jb,Jd],[Ja,Je,Qg,Jc,Jd],[Ja,Je,QJ,Jc,Jd],[Ja,Je,QK,Jc,Jd],[Ja,Je,Jb,Qj,Jd],[Ja,Je,Jb,QN,Jc],[Ja,Je,Jb,QO,Jd],[Ja,Je,Jb,QP,Jd],[Ja,Je,Jb,Jc,QR],[Ja,Je,Jb,Jc,VY],[Ja,Je,Jb,Jc,VZ],[Ja,Je,Jb,VW,Jd],[Ja,Je,Jb,KS,Jd],[Ja,Je,Jb,QQ,Jd],[Ja,Je,Jb,Ql,Jd],[Ja,Je,Jb,Ke,Jd],[Ja,Je,Jb,JF,Jd],[Ja,Je,VU,Jc,Jd],[Ja,Je,KP,Jc,Jd],[Ja,Je,QL,Jc,Jd],[Ja,Je,Qh,Jc,Jd],[Ja,Je,Kd,Jc,Jd],[Ja,Je,JE,Jc,Jd],[JP,Je,Jb,Jc,Jd],[JQ,Je,Jb,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_6_1 : LevelN true s3_T 6 s3_d_6_1 := levelStep_fast (nl := 653) (nx := s3_x_5) (decHints s3_P 477 [0x0f1020f0f029d2df,0x2df02b81df02f3fd,0xf102df0d0f0e9f49,0x9d3d1df004f15f7a,0x9d03fcc2df1015f0,0x76fdc2df139f067f,0xf0f1a61df014fe9f,0xf0f1b61df0fcf0f1,0x0df108d0249f0fc1,0x80df3b2df602df52,0x1df0d6f0a2df13f2,0x56f46f30f8b1dff7,0x2df01010520df30f,0x2df70fa5f4b2df70,0x39b1df081dfe1f3a,0x0f010340f56f1bf0,0x1df0134fd0f2010e,0xd0f0f9f492df01c8,0xf00d05f4af802df0,0xc2df1005f08d6d1d,0x1181df0dbf8d96ff,0xf044ff9f23f0d2df,0xf01de0f1e0f1281d,0x81df01d1e0f1381d,0xfd0fa1f2d2df1014,0x122df17f012df077,0xdf150301bc1df88f,0x2df508b0454f5612,0xf61f112dff02dfe0,0xfc4fa42dff1f7bf1,0xdf862df881dff52d,0x1dfdc1dfdb1df7b2,0x92f992df61f10fcc,0x0c0ea2dfcaf0a2df,0xd507b2df31c2b2df,0x399f07b10f6b2df5,0x3f72f7b2dfd02df0,0xf6c3d2df10bf99f5,0xdf11c1df064fe10d,0x2df22c1df073f8b2,0xdf097ff10df93f4d,0x1df07bf9b2df23c1,0xc1df0b0f8b18b14c,0x456c1df0b0f18b15,0xf712df0a7f5712df,0xf5d2df10e6f5ab2d,0xdf0ebf15f812dfa3,0x13e0dfdcbb2df212,0x05f912dfa0f6d2df,0xedcb2df312df0fbf,0xc1df981df235fb3f,0x2c021020b2df35fe,0x5ffc1df171df125f,0x2df6b012014b2df2,0x42df17f4222df502,0xa81df062df271dfb,0xab2df00d1df962df,0x6b2df3a2dfc92df5,0xfe30df18b5101202,0x2dfd81df442df0b7,0x81df0c7f420df249,0x59f0011df620df15,0x1681df0d7f130df1,0xf17c1df0e7f220df,0xdf18c1df0f7fd10d,0xb20df169f008f330,0x07c320df179f018f,0xf028fc10df19c1df,0xdf038fa20df1ac1d,0x10911df340df1781,0xf040df100cf840df,0xe11dfd30df20d11d,0x40df1a92df742df0,0xfd20dfa12df074f9,0xf0321df830df2048,0x2fb12dfb92df842d,0xf102d140df102cf4,0x2dfc52df03cfc30d,0x12df04cf440df11a,0x0df10821dfc20dfd,0x2a2dfd52df068f93,0x0df205cfc0fe12df,0x7d2df552df08bff2,0xf762df083fe20df1,36141]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_d_6 : List (List Nat) := (s3_d_6_0 ++ s3_d_6_1)
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := (LevelN_append s3_l_6_0 s3_l_6_1)
def s3_x_6 := toC16 s3_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_6 : 311 = s3_d_6.length := rfl
def s3_d_7 : List (List Nat) := [[Qo,Ja,Je,Jb,Jc,Jd],[Kx,Ja,Je,Jb,Jc,Jd],[Kf,Ja,Je,Jb,Jc,Jd],[Kg,Ja,Je,Jb,Jc,Jd],[KU,Ja,Je,Jb,Jc,Jd],[KV,Ja,Je,Jb,Jc,Jd],[Kh,Ja,Je,Jb,Jc,Jd],[Ki,Ja,Je,Jb,Jc,Jd],[KW,Ja,Je,Jb,Jc,Jd],[KX,Ja,Je,Jb,Jc,Jd],[Kj,Ja,Je,Jb,Jc,Jd],[Kk,Ja,Je,Jb,Jc,Jd],[Jv,Ja,Jb,Jc,Jd],[Jh,Ja,Je,Jb,Jc,Jd],[Jl,Ja,Je,Jb,Jc,Jd],[Jm,Ja,Je,Jb,Jc,Jd],[Jg,Ja,Je,Jb,Jc,Jd],[Jq,Ja,Je,Jb,Jc,Jd],[Jt,Ja,Je,Jb,Jc,Jd],[Ju,Ja,Je,Jb,Jc,Jd],[JG,Ja,Je,Jb,Jc,Jd],[Ja,Jr,Je,Jb,Jc,Jd],[Ja,Js,Je,Jb,Jc,Jd],[Ja,Jf,Je,Jb,Jc,Jd],[Ja,Jf,Jb,Jc,Jd],[Ja,Je,J4,Jb,Jc,Jd],[Ja,Je,KO,Jb,Jc,Jd],[Ja,Je,Jb,Ko,Jc,Jd],[Ja,Je,Jb,KR,Jc,Jd],[Ja,Je,Jb,Jc,Kq,Jd],[Ja,Je,Jb,Jc,JB,Jd],[Ja,Je,Jb,Jc,Jd,JD],[Ja,Je,Jb,Jc,Jd,JJ],[Ja,Je,Jb,Jc,Jd,JK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_7 : LevelN true s3_T 7 s3_d_7 := levelStep_fast (nl := 311) (nx := s3_x_6) (decHints s3_P 773 [0xd51df031cf0381df,0x1df59fb71dfe51df,0xf5b04b8b1171df57,0x8c03012f34cfa21d,0x33cf2d181df68f04,0x671dfc51dfb51df0,0xebfb09cf10df2c4f,0xcf321df281df5cf9,0x1dfa51df951df032,0xad0ace10df149fc7,0xdf051df0318fbdbc,0x1dfb61dfd71df151,0xdd0cde0f1271df37,0x04cc0303d11df6cf,0x2f41df03c11df78f,0xf0c01f11f052ff9f,0xe41df03911df031d,0xf6b01c8d2c39f89f,0xf771dffcfecf0354,0xbbf0f179f471df69,0xc0303d7f131dfed0,0xf1d8f03b7f8cf04d,0x84f62f21fec0fde9,0x1df871dfdcf03a7f,0xf300f031f9d41fa6,0xf2af95f72f061f12,0xf82f8af40f33afa5,0x0f9af94fdaf3c0ea,0xfaaf9cfd5fabfaf2,0x40f3acf9bdb16f71,0xd06f4ca2fbb5ccaf,0xf30f4b26fc5fb2fc,0x2f0bf50ff5fe5fc2,0x2f31f9c36fd2ffd5,0x3f882f201cac46fe,0x1f081f54fcb2dbf0,0x8f7b0df76f971dfb,0xdf8b0df091f27cf9,0x02ed0cb2a2f82531,0x2dc013f266f0260f,0x72f8096f86f8070f,0x20f100f23fec4bf0,0xdf53f081f10d5bf7,0xc7f8c0df7c0dff71,0x0c1f18f43f1011df,0xf01b2f7188fac0df,0x6fa6f01dd043f160,0x90fc6f1cc0d1f17b,0xbe1f01fd6f02af70,0x2f34f63f471fbaf6,0xff6f081df1b091ff,0xc1f80ffbfebf9d0d,0xcf17ff1fa71df27f,0x6f1cf73f6cb11df0,0xf07f66f06bf30f4e,0x7bf483f5b73f6ca6,0x3e0dfa3f93f8bf40,0xa0febb3f03af48c0,0xdf201047f240f3bc,0x2f0df1010157f1f0,0xdf3f0df01067fe3f,0x3e6f14f1240f34f0,0xf141ffc2104f2f3f,0xda0df0b47f102c24,0x1044fa1fcb2ea0df,0xf0b1cbfd3f01dbbf,0x026bf01cb264f0ca,0x61f0b087f77f1012,0x57f1fbb0f11f97f0,0x3f2044f13bf2bf3b,0xbf9bf0e7f7b43f13,0xf043f17c024c3b1a,0xb008ff7f10120207,0xad38f21f28f095f3,0x201d156f1bf6e3f1,0xc3d0df10e7f1c0df,0x10201c5f6c3f73f6,0xf10120273f6c58f0,0xf47f20a5f6048f74,0xf2c2f382f51f561d,0x2383f02b6f013fc8,0xf0a8f26af5af0a4f,0xcf0b8f304680df7a,0x661df57f19ccf0cb,0x170f01e5f320f75f,0xa4f17bf0d1fb41df,0x4af0e8f1385f1af0,0x3d0a41df303280df,0xe3f7f0dfbdf8f62f,0x92f65f45f761df4d,0x6f077ff5ff3f371f,0x8bfb4f74fc6ff7f8,0xdf0afa8fb31df93f,0x870dfe8f741df570,0x30a41df30b8f310f,0x55f651df8f0df030,0xf90f08f96f87fb5f,0xf3e0dfa3f851df48,0xdf841df470dfc31d,0xf050ff30df103970,0x03a4fd6f4bf81f44,0xf1d0d2f720df232f,0x5f203a8fb3f23f91,0x1dfc8fa1f64f05c3,0x7f0e2f520df10364,0x103e8fa0fe1fc1fe,0xb41df7b7c006f25f,0xf00bfd0f04f0309f,0xf4d0dfe11df28f97,0x514f32f0319f3dbc,0x1dfb4fc3f58f026f,0x0303061dff51df85,0x21dfb0f036f15ffc,0x329f161dfccf02f8,0x38f046f05f24f030,0x361dff8f37f921df,3158575]) s3_cfg s3_l_6 s3_n_6 rfl (by decide +kernel)
def s3_x_7 := toC16 s3_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_7 : 34 = s3_d_7.length := rfl
def s3_d_8 : List (List Nat) := [[Ja,Je,Jb,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_8 : LevelN true s3_T 8 s3_d_8 := levelStep_fast (nl := 34) (nx := s3_x_7) (decHints s3_P 36 [0xacfd11fcd301f45f,0x31f1ccc9c21f0cdd,0xb3ceb2cbc6b52fdb,0xdcadfb62fedab4bb,0x098c41fecbd5b00f]) s3_cfg s3_l_7 s3_n_7 rfl (by decide +kernel)
def s3_x_8 := toC16 s3_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_8 : 1 = s3_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 9 := lowSearch s3_B s3_l_8 (by decide +kernel)

def stop_T : Nat := 0x7ffff3e273e2f3e2
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8),(4,15,31),(5,16,48)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446744069414584320,9,[4,2,0,3,1],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(18446744069414584320,9,[4,2,0,3,1],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,5,6,7,8,9,12,13,14,15,17,21,22,23,24,25,28,29,30,33,37,38,39,40,41,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62],[0,2,3,4,10,11,16,18,19,20,26,27,31,32,34,35,36,42,43,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,32,64,128,256,512,4096,8192,16384,32768,131072,2097152,4194304,8388608,16777216,33554432,268435456,536870912,1073741824,8589934592,137438953472,274877906944,549755813888,1099511627776,2199023255552,17592186044416,35184372088832,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_QM : List Nat := [1,4,8,16,1024,2048,65536,262144,524288,1048576,67108864,134217728,2147483648,4294967296,17179869184,34359738368,68719476736,4398046511104,8796093022208,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 1048575 44 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1048577]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1]]
def stop_d_9 : List (List Nat) := [[Ja,Je,Jb,Jc,Jd,0xffffffff00000000]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [1]) stop_cfg (LevelN_nil true stop_T 8) rfl rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 9223385357899074589
def wit : Circuit := ⟨[⟨.and, [0,3]⟩,⟨.and, [6,4]⟩,⟨.and, [7,2]⟩,⟨.and, [1,2]⟩,⟨.and, [4,5]⟩,⟨.or, [9,10]⟩,⟨.not, [11]⟩,⟨.or, [8,12]⟩,⟨.or, [0,3]⟩,⟨.not, [14]⟩,⟨.or, [1,15]⟩,⟨.and, [16,13]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 0) (p1 := 1) (p2 := 3) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133728__k12

theorem PEqualNP.Outside.V_meta_133728__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223385357899074589 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223385357899074589 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133728__k12.upper, PEqualNP.Outside.V_meta_133728__k12.lower⟩
