import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133771__k12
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
def Ja : Nat := 0xffff0000ffff0000
def Jb : Nat := 0xcccccccccccccccc
def Jc : Nat := 0xffffffff00000000
def Jd : Nat := 0xf0f0f0f0f0f0f0f0
def Je : Nat := 0xff00ff00ff00ff00
def Jf : Nat := 0xaaaaaaaaaaaaaaaa
def Jg : Nat := 4278255360
def Jh : Nat := 0xfafafafafafafafa
def Ji : Nat := 0xffffffffff00ff00
def Jj : Nat := 0xf0f00000f0f00000
def Jk : Nat := 0xeeeeeeeeeeeeeeee
def Jl : Nat := 0xffffffffffff0000
def Jm : Nat := 0x0f0f00000f0f0000
def Jn : Nat := 0xffffffffcccccccc
def Jo : Nat := 0x0e0e0e0e0e0e0e0e
def Jp : Nat := 0x0000f0f00000f0f0
def Jq : Nat := 0xffffff00ffffff00
def Jr : Nat := 0x3300330033003300
def Js : Nat := 0x3030303030303030
def Jt : Nat := 0x0f0f0f0f0f0f0000
def Ju : Nat := 0xfcfcfcfcfcfcfcfc
def Jv : Nat := 0xf0f0f0f0f0f00000
def Jw : Nat := 0x3333000033330000
def Jx : Nat := 0xfffff0f0fffff0f0
def Jy : Nat := 0x3333333333330000
def Jz : Nat := 0xfefefefefefefefe
def JA : Nat := 0x0000ffff00000000
def JB : Nat := 0xffffffff00ff0000
def JC : Nat := 0x0000ffff0000ff00
def JD : Nat := 0x3333333300000000
def JE : Nat := 0x0f0fffff0f0f0000
def JF : Nat := 0xffff0f0fffff0000
def JG : Nat := 0xcccccccccccc0000
def JH : Nat := 0xfafaaaaafafaaaaa
def JI : Nat := 0xfffffffff0f0f0f0
def JJ : Nat := 0x00ff000000ff0000
def JK : Nat := 0x0f0f0f0f00000000
def JL : Nat := 0x3232323232323232
def JM : Nat := 0xbabababababababa
def JN : Nat := 4294901760
def JO : Nat := 0x0f0f0f0f0f000f00
def JP : Nat := 0xf0f0f0f0c0c0c0c0
def JQ : Nat := 0xfafafafafafa0000
def JR : Nat := 0xaaaaaaaaffaaffaa
def JS : Nat := 0xf0f0f0f0f000f000
def JT : Nat := 0xf0f0f0f0fff0fff0
def JU : Nat := 0xfff0fff0fff0fff0
def JV : Nat := 0xffffffff0f0f0000
def JW : Nat := 0xccccfcfcccccfcfc
def JX : Nat := 0x0e0efefe0e0efefe
def JY : Nat := 0x0f000f000f000f00
def JZ : Nat := 0x5555555555550000
def J0 : Nat := 0xf0f0f0f000f000f0
def J1 : Nat := 0xffff000000ff0000
def J2 : Nat := 0x0000ff000000ff00
def J3 : Nat := 0x00ff00ff00000000
def J4 : Nat := 0x0505050505050000
def J5 : Nat := 0xff000000ff000000
def J6 : Nat := 0xff00ffffff00ff00
def J7 : Nat := 4042322160
def J8 : Nat := 0x0a0a0a0a0a0a0a0a
def J9 : Nat := 0x0f0f0f0f0c0c0c0c
def Ka : Nat := 0x3333333333003300
def Kb : Nat := 0xcc00cc00ff00ff00
def Kc : Nat := 0xf000f000f000f000
def Kd : Nat := 0xf0f00000f0ff0000
def Ke : Nat := 0xfafafafafafaaaaa
def Kf : Nat := 0xff00ff0000000000
def Kg : Nat := 0xffff0000cccc0000
def Kh : Nat := 0xffff0000ff000000
def Ki : Nat := 0xffff0000ffffff00
def Kj : Nat := 0xfffffffff0f00000
def Kk : Nat := 0x0000fafa0000fafa
def Kl : Nat := 0x00f000f000f000f0
def Km : Nat := 0xc0c0f0f0c0c0f0f0
def Kn : Nat := 0xf0f0f0f000000000
def Ko : Nat := 0xfafa0000fafa0000
def Kp : Nat := 0xfafafafa00fa00fa
def Kq : Nat := 0xfcfcfcfccccccccc
def Kr : Nat := 0xffff0f0fffff0f00
def Ks : Nat := 0x0000ffff0000cccc
def Kt : Nat := 0x00cc00cc00cc00cc
def Ku : Nat := 0xf0ff0000f0ff0000
def Kv : Nat := 0xffff0f00ffff0f00
def Kw : Nat := 0x0000eeee0000eeee
def Kx : Nat := 0xaaaafafaaaaafafa
def Ky : Nat := 0xe0e0e0e0e0e0e0e0
def Kz : Nat := 0xeeee0000eeee0000
def KA : Nat := 0xfcfc0000fcfc0000
def KB : Nat := 0xfcfcfcfcccfcccfc
def KC : Nat := 0xffccffccffccffcc
def KD : Nat := 0xffffccccffffcccc
def KE : Nat := 0x0e0eeeee0e0eeeee
def KF : Nat := 0xccfcccfcccfcccfc
def KG : Nat := 0xcfcf0000cfcf0000
def KH : Nat := 0xeeee0e0eeeee0e0e
def KI : Nat := 0xf0f01010f0f01010
def KJ : Nat := 0xf0f0fefef0f0fefe
def KK : Nat := 0xfafafafaaafaaafa
def KL : Nat := 0xfafafafafffafffa
def KM : Nat := 0xfefefefeccfeccfe
def KN : Nat := 0xff000000ff00ff00
def KO : Nat := 0xff33ff33ff00ff00
def KP : Nat := 0xffff000000000000
def KQ : Nat := 0xffff0f0fcccc0c0c
def KR : Nat := 0xffffffff33330000
def KS : Nat := 0xff0fff0fff00ff00
def KT : Nat := 4294967040
def KU : Nat := 0x0000ffff0000f0f0
def KV : Nat := 0x0000ffff3300ff00
def KW : Nat := 0x0000ffffff00ff00
def KX : Nat := 0x0f0f0c0c0f0f0c0c
def KY : Nat := 0x0f0f0f000f0f0f00
def KZ : Nat := 0x0f0ff0f00f0ff0f0
def K0 : Nat := 0x0f0fff000f0fff00
def K1 : Nat := 0x0f0fffff00000000
def K2 : Nat := 0xaaaaaaaafafafafa
def K3 : Nat := 0xccccffffcc00ff00
def K4 : Nat := 0xcfcfcfcfcccccccc
def K5 : Nat := 0xf000f000ff00ff00
def K6 : Nat := 0xf0f00000f0f0f000
def K7 : Nat := 0xf0f00000ffff0000
def K8 : Nat := 0xf0f000f0f0f000f0
def K9 : Nat := 0xf0f0c0c0f0f0c0c0
def Qa : Nat := 0xf0f0f000f0f0f000
def Qb : Nat := 0xf0f0fff0f0f0fff0
def Qc : Nat := 0xf0f0ffff00000000
def Qd : Nat := 0xf0f0fffff0f00000
def Qe : Nat := 0xf1f1f1f1c0c0c0c0
def Qf : Nat := 0xfafafafafaaafaaa
def Qg : Nat := 0xfefefefefefe0000
def Qh : Nat := 0xffff0000f0f00000
def Qi : Nat := 0xffff00ffffff0000
def Qj : Nat := 0xffff3300ffff3300
def Qk : Nat := 0xffff3333ffff0000
def Ql : Nat := 0xffffff00ffff0000
def Qm : Nat := 0xffffffff0000f0f0
def Qn : Nat := 0x0000f0f0ff00fff0
def Qo : Nat := 0x0000ff00ff00ff00
def Qp : Nat := 0x0000fff00000fff0
def Qq : Nat := 0x0f0f0000ff0fff00
def Qr : Nat := 0x0f0fffff0f00ff00
def Qs : Nat := 0x3333303033333030
def Qt : Nat := 0x3333330033333300
def Qu : Nat := 0x5555555500550000
def Qv : Nat := 0xcc00cc00cc00cc00
def Qw : Nat := 0xcccc0000cccc0000
def Qx : Nat := 0xccccffffcccccccc
def Qy : Nat := 0xccffccffcccccccc
def Qz : Nat := 0xf0f00000fff0ff00
def QA : Nat := 0xf0f0fffff000ff00
def QB : Nat := 0xf3f3f0f0f3f3f0f0
def QC : Nat := 0xfafafafaaaaaaaaa
def QD : Nat := 0xff00ffff00000000
def QE : Nat := 0xff0f0000ff0f0000
def QF : Nat := 0xfff0ff00fff0ff00
def QG : Nat := 0xfff0fff0ff00ff00
def QH : Nat := 0xffff00000f0f0000
def QI : Nat := 0xffffff00ff00ff00
def QJ : Nat := 0xffffffff33003300
def QK : Nat := 808464432
def QL : Nat := 858980352
def QN : Nat := 4008636142
def QO : Nat := 4293984240
def QP : Nat := 0x0000f0f0f000f0f0
def QQ : Nat := 0x0000fcfc0000fcfc
def QR : Nat := 0x00ee00ee00ee00ee
def QS : Nat := 0x0505050500050000
def QT : Nat := 0x0e0e0e0e0eee0eee
def QU : Nat := 0x0f000000ff00ff00
def QV : Nat := 0x0f000f00ff00ff00
def QW : Nat := 0x0f00ff000f00ff00
def QX : Nat := 0x0f0f00000f0f0f00
def QY : Nat := 0x0f0f0000ff0f0000
def QZ : Nat := 0x0f0f0f0f000f0000
def Q0 : Nat := 0x0fff00000fff0000
def Q1 : Nat := 0x0fff0f0f00ff0000
def Q2 : Nat := 0x3030000030300000
def Q3 : Nat := 0x3330333033303330
def Q4 : Nat := 0x3333030333330000
def Q5 : Nat := 0x3333333330303030
def Q6 : Nat := 0xaafaaafaaafaaafa
def Q7 : Nat := 0xc0f0c0f0c0f0c0f0
def Q8 : Nat := 0xccc0fff0ccc0fff0
def Q9 : Nat := 0xccccffffc0c0f0f0
def Va : Nat := 0xccff0000ccff0000
def Vb : Nat := 0xccffccccccffcccc
def Vc : Nat := 0xcecefefececefefe
def Vd : Nat := 0xcfcfcccccfcfcccc
def Ve : Nat := 0xcfcfcfcfcf00cf00
def Vf : Nat := 0xeeeeeeee00000000
def Vg : Nat := 0xeeeeeeeeee00ee00
def Vh : Nat := 0xf0000000ff00ff00
def Vi : Nat := 0xf000f0f0f000f0f0
def Vj : Nat := 0xf000ff00f000ff00
def Vk : Nat := 0xf0f0000000f00000
def Vl : Nat := 0xf0f00000f0f000f0
def Vm : Nat := 0xf0f00000f0f0f0f0
def Vn : Nat := 0xf0f00000fff00000
def Vo : Nat := 0xf0f0ff00f0f0ff00
def Vp : Nat := 0xf0f0ffffc0c0cccc
def Vq : Nat := 0xf0f0fffff0f0f0f0
def Vr : Nat := 0xf0f0fffff0f0fff0
def Vs : Nat := 0xf0fff0f0f0fff0f0
def Vt : Nat := 0xf1f1f1f100000000
def Vu : Nat := 0xf3f3f3f3f0f0f0f0
def Vv : Nat := 0xfa00fa00fa00fa00
def Vw : Nat := 0xfaaafaaafaaafaaa
def Vx : Nat := 0xfcfcfcfcfc00fc00
def Vy : Nat := 0xfefefefeccfe0000
def Vz : Nat := 0xff0fff00ff0fff00
def VA : Nat := 0xff0fffffff00ff00
def VB : Nat := 0xffeeffeeff00ff00
def VC : Nat := 0xfff00000fff00000
def VD : Nat := 0xfff0ffffff00ff00
def VE : Nat := 0xffff0000cfcf0000
def VF : Nat := 0xffff00f0ffff00f0
def VG : Nat := 0xffff0f0ff0f00000
def VH : Nat := 0xffff1111cccc0000
def VI : Nat := 0xffffcccccccccccc
def VJ : Nat := 0xffffffff0000fafa
def VK : Nat := 0xffffffff0000ff00
def VL : Nat := 0xffffffff00f000f0
def VM : Nat := 0xffffffff0e0e0e0e
def VN : Nat := 0xffffffff0f000f00
def VO : Nat := 0xffffffff30303030
def VP : Nat := 0xffffffffccff0000
def VQ : Nat := 0xfffffffff000f000
def VR : Nat := 0xfffffffffafa0000
def VS : Nat := 0xffffffffff000000

def s0_T : Nat := 0x2e2e2e2e2e2e2e2e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[Jf,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x0ac80ac80ac80ac8
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (43690,3,[1,3,2],false) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(43690,3,[1,3,2],false),(52428,3,[0,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  unfold s1_Z
  simp only [List.forall_mem_cons]
  exact ⟨s1_s_0,s1_s_1,by simp⟩
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,64,128,512,2048]
def s1_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,4]]
def s1_d_3 : List (List Nat) := [[Kt,Jf,Jd,Je],[J8,Jb,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 2 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[Jf,Jb,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 2) (nx := s1_x_3) (decHints s1_P 5 [131860]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_4 : 1 = s1_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 0xacacacacacacacac
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[Jf,Jb,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0x88b088b088b088b0
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,s3_s_1,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [16,32,128,2048,32768]
def s3_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 2 2 2047 5 11 2048 (ofL [17600780175361]) (ofL [36028797018963967]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3,4]]
def s3_d_3 : List (List Nat) := [[Kl,Jf,Jb,Je],[0x8888888888888888,Jb,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[Jf,Jb,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 5 [131380]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 1 = s3_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 0x02cefaca02cefaca
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (2863311530,5,[4,3,2,1],true) := mkSlice (w := 1) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (255,3,[1,0,2],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (13107,3,[3,0,2],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_4 : SliceProp true s4_R s4_T (202116108,3,[0,4,3],false) := mkSlice (w := 2) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_5 : SliceProp true s4_R s4_T (252641280,3,[0,1,3],false) := mkSlice (w := 16) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_6 : SliceProp true s4_R s4_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_7 : SliceProp true s4_R s4_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(1431655765,5,[1,2,3,4],false),(2863311530,5,[4,3,2,1],true),(255,3,[1,0,2],false),(13107,3,[3,0,2],false),(202116108,3,[0,4,3],false),(252641280,3,[0,1,3],false),(855651072,3,[0,2,4],false),(2694881440,3,[1,3,4],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,s4_s_1,s4_s_2,s4_s_3,s4_s_4,s4_s_5,s4_s_6,s4_s_7,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(6,[]),(7,[]),(4,[]),(0,[]),(2,[]),(1,[]),(3,[]),(0,[(2,1,3)]),(1,[(2,2,3)]),(1,[(0,0,1)]),(0,[(2,0,2)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,6,7,9,11,12,13,14,15,17,18,19,22,23,25],[0,2,4,5,8,10,16,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,64,128,512,2048,4096,8192,16384,32768,131072,262144,524288,4194304,8388608,33554432]
def s4_QM : List Nat := [1,4,16,32,256,1024,65536,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 12 12 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,3,1,5,4,6,7,12,13,15,16,14,17,19,20],[22,23,24,25,27,35,8,9,18,21,26,28,29,30,31,32],[33,34,36,37,38,46,47,48,49,10,11,39,40,41,42,43],[44,45,50]]
def s4_d_4 : List (List Nat) := [[Kt,Jh,Ju,Je,Ja],[J8,Jb,J5,Je,Jx],[0x3232fafa3232fafa,Jb,Jd,Je,Ja],[Jb,0xcece0a0acece0a0a,Jd,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 4 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[Jp,J8,Jb,Je,Ja],[QQ,Jf,Jb,Jd,Je],[0x0000ffcc0000ffcc,Jf,Jb,Jd,Je],[Kt,J8,Jb,Jd,Je,Ja],[Kt,Jf,Jd,Ju,Je,Ja],[Kt,Jb,Jd,Jh,Je,Ja],[0x00fc00fc00fc00fc,Jf,Jb,Jd,Ja],[JJ,J8,Jb,Jd,Je,Ja],[JJ,Jb,Jd,Jh,Je,Ja],[0x00ff00f000ff00f0,Jf,Jb,Jd,Ja],[J8,Qv,Jb,Jd,Je,Ja],[J8,Qw,Jb,Jd,Je,Ja],[J8,Jb,Jd,J5,Je,Ja],[J8,Jb,Je,Ja,Jx],[0x0ccc0ccc0ccc0ccc,Jf,Jd,Je,Ja],[Js,Jb,Jh,Je,Ja],[0x3030f0f03030f0f0,Jf,Jb,Je,Ja],[Qs,Jf,Jd,Je,Ja],[Jf,0xcc00ff00cc00ff00,Jb,Jd,Ja],[Jf,0xcccc00cccccc00cc,Jd,Je,Ja],[Jf,0xccccc0c0ccccc0c0,Jd,Je,Ja],[Jf,Jb,Jd,0xfc00fc00fc00fc00,Ja],[Jf,Jb,Jd,KA,Je],[Jf,Jb,Jd,J5,Je,Jx],[Jf,Jb,Jd,0xff003300ff003300,Ja],[Jf,Jb,Jd,0xff00f000ff00f000,Ja],[Jf,Jb,Jd,Je,QE],[Jf,Jb,Jd,Je,0xffcc0000ffcc0000],[Jf,Jb,Jd,Je,VF],[Jf,Jb,Jd,0xff00ffccff00ffcc,Ja],[Jf,Jb,Jd,0xff33ff00ff33ff00,Ja],[Jf,Jb,0xfcfcf0f0fcfcf0f0,Je,Ja],[Jf,0xccccffccccccffcc,Jd,Je,Ja],[Jf,Jd,0xfcccfcccfcccfccc,Je,Ja],[Qv,Jb,Jd,Jh,Je,Ja],[Qw,Jb,Jd,Jh,Je,Ja],[Jb,Jd,Jh,J5,Je,Ja],[Jb,Jh,Ju,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 4) (nx := s4_x_4) (decHints s4_P 66 [0x21801483020bb00b,0x720cb20919212a13,0x0203940424130130,0xb101010242313123,1581313]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 38 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[0x0000cccc0000cccc,Jf,Jb,Jd,Je,Ja],[Jp,Jf,Jb,Jd,Je,Ja],[J2,Jf,Jb,Jd,Je,Ja],[Kt,Jf,Jb,Jd,Je,Ja],[Kl,Jf,Jb,Jd,Je,Ja],[JJ,Jf,Jb,Jd,Je,Ja],[J8,Jb,Jd,Je,Ja],[0x0c0c0c0c0c0c0c0c,Jf,Jb,Jd,Je,Ja],[JY,Jf,Jb,Jd,Je,Ja],[Jm,Jf,Jb,Jd,Je,Ja],[Js,Jf,Jb,Jd,Je,Ja],[Jr,Jf,Jb,Jd,Je,Ja],[Jw,Jf,Jb,Jd,Je,Ja],[Jf,0xc0c0c0c0c0c0c0c0,Jb,Jd,Je,Ja],[Jf,Qv,Jb,Jd,Je,Ja],[Jf,Qw,Jb,Jd,Je,Ja],[Jf,Jb,Kc,Jd,Je,Ja],[Jf,Jb,Jj,Jd,Je,Ja],[Jf,Jb,Jd,Ju,Je,Ja],[Jf,Jb,Jd,J5,Je,Ja],[Jf,Jb,Jd,Je,KC,Ja],[Jf,Jb,Jd,Je,JU,Ja],[Jf,Jb,Jd,Je,Ja,KD],[Jf,Jb,Jd,Je,Ja,Jx],[Jf,Jb,Jd,Je,Ja,Jq],[Jb,Jd,Jh,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 38) (nx := s4_x_5) (decHints s4_P 309 [0x70307c2d3045107d,0x051082bb04325060,0x3404740703c305d2,0x2470ba2bfc721351,0x30329c1d01250607,0x2565403b4b701351,0x7b88b0101206ba5b,0x213143213203213b,0xb2cb043250607140,0xc3d4251424251209,0x5130732505601722,0x356314234015bac3,0x3040c034d16bbc35,0x01fb6d2505601420,0x0b2dc10425056014,0x9016c41db315c421,0xab01017ec517bcc4,0x030d437232135234,0x705030401403131b,0x1c024c0308b13040,0x403105eb038c04ab,0x520bc2b2ac69bdc2,0x000004b0cc601010]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
def s4_x_6 := toC16 s4_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_6 : 26 = s4_d_6.length := rfl
def s4_d_7 : List (List Nat) := [[Jf,Jb,Jd,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_7 : LevelN true s4_T 7 s4_d_7 := levelStep_fast (nl := 26) (nx := s4_x_6) (decHints s4_P 43 [0x656db58c6565659c,0xfb5b3b2c8b656565,0x5c0c7b86c9b6ba4c,0xb7c3ceb9ab1c4b0b,689]) s4_cfg s4_l_6 s4_n_6 rfl (by decide +kernel)
def s4_x_7 := toC16 s4_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_7 : 1 = s4_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 8 := lowSearch s4_B s4_l_7 (by decide +kernel)

def s5_T : Nat := 0x2efe2efe2efe2efe
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(21845,3,[1,2,3],false),(65280,3,[0,1,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,s5_s_1,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s5_QM : List Nat := [1,256,4096,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3,4]]
def s5_d_3 : List (List Nat) := [[Jf,Jb,Kc,Jd],[Jb,Jk,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[Jf,Jb,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 5 [8500]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 1 = s5_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 0x0acefaca0acefaca
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (1431655765,5,[1,2,3,4],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (3435973836,5,[0,2,4,3],false) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (255,3,[1,0,2],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (1145324612,3,[2,4,3],false) := mkSlice (w := 2) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(1431655765,5,[1,2,3,4],false),(3435973836,5,[0,2,4,3],false),(255,3,[1,0,2],false),(855651072,3,[0,2,4],false),(1145324612,3,[2,4,3],false),(2694881440,3,[1,3,4],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,s6_s_2,s6_s_3,s6_s_4,s6_s_5,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(5,[]),(3,[]),(0,[(2,1,3)]),(0,[(2,0,2)]),(1,[]),(1,[(1,0,1)]),(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,6,7,9,11,12,13,14,15,17,18,19,22,23,25,27],[0,2,4,5,8,10,16,20,21,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,64,128,512,2048,4096,8192,16384,32768,131072,262144,524288,4194304,8388608,33554432,134217728]
def s6_QM : List Nat := [1,4,16,32,256,1024,65536,1048576,2097152,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 9 9 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[1,9,0,2,3,10,4,5,6,7,8,11,12]]
def s6_d_4 : List (List Nat) := [[Kt,Jd,Jh,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 1 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[Jp,Jf,Jb,Jd,Je,Ja],[Kt,Jf,Jd,Je,Ja],[Jb,Jd,Jh,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 1) (nx := s6_x_4) (decHints s6_P 12 [0x0000219040712635]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 3 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[Jf,Jb,Jd,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 3) (nx := s6_x_5) (decHints s6_P 11 [0x000013040580ba1b]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_6 : 1 = s6_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 0x0aaafaea0aaafaea
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (808464432,3,[0,3,4],false) := mkSlice (w := 4) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(808464432,3,[0,3,4],false),(3422604288,3,[0,2,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,6,7,9,11,12,13,14,15,17,19,21,23,25,27],[0,2,4,8,10,16,18,20,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,33554432,134217728]
def s7_QM : List Nat := [1,4,16,256,1024,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2]]
def s7_d_5 : List (List Nat) := [[Jf,Jb,Jd,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 5 [4114]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 0x888088b0888088b0
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (65535,5,[0,1,2,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceD := [(65535,5,[0,1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,5,7,11,15,23,27,31],[0,1,2,3,6,8,9,10,12,13,14,16,17,18,19,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,32,128,2048,32768,8388608,134217728,2147483648]
def s8_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1]]
def s8_d_5 : List (List Nat) := [[Jf,Jb,Jd,Je,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [1]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 1 = s8_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def stop_T : Nat := 0x0e0efefe3f0eff00
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,17,21),(3,0,8),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,8,[3,1,5,2,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,7,[3,0,5,2,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (4294967295,6,[3,0,4,1,2],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18374966859414961920,6,[4,2,5,1,0],true) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (14355442858917939,5,[0,5,2,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (23925738098196565,5,[1,5,2,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (2459565876494606882,5,[3,5,4,2],false) := mkSlice (w := 1) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6124988953138320640,5,[4,2,5,1],true) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (1145324612,3,[3,4,2],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1431633920,3,[3,1,2],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (2290649224,3,[3,4,2],false) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3311419785987,3,[0,3,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (5519032976645,3,[1,3,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (18764712120593,3,[2,3,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (9570295239278626,3,[5,4,2],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14355442855575552,3,[0,2,4],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (23925738092625920,3,[1,2,4],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (38281180957114504,3,[5,4,2],false) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1157442765409226768,3,[3,5,4],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (2314885530818453536,3,[3,5,4],false) := mkSlice (w := 5) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (3674993371027341312,3,[0,2,4],false) := mkSlice (w := 40) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (6124895494649937920,3,[2,5,1],true) := mkSlice (w := 24) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,8,[3,1,5,2,4],false),(3689348814741910323,7,[3,0,5,2,4],false),(4294967295,6,[3,0,4,1,2],false),(18374966859414961920,6,[4,2,5,1,0],true),(14355442858917939,5,[0,5,2,4],false),(23925738098196565,5,[1,5,2,4],false),(2459565876494606882,5,[3,5,4,2],false),(6124988953138320640,5,[4,2,5,1],true),(1145324612,3,[3,4,2],false),(1431633920,3,[3,1,2],false),(2290649224,3,[3,4,2],false),(3311419785987,3,[0,3,5],false),(5519032976645,3,[1,3,5],false),(18764712120593,3,[2,3,5],false),(9570295239278626,3,[5,4,2],false),(14355442855575552,3,[0,2,4],false),(23925738092625920,3,[1,2,4],false),(38281180957114504,3,[5,4,2],false),(1157442765409226768,3,[3,5,4],false),(2314885530818453536,3,[3,5,4],false),(3674993371027341312,3,[0,2,4],false),(6124895494649937920,3,[2,5,1],true)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(10,[]),(11,[]),(20,[]),(9,[]),(5,[]),(18,[]),(7,[]),(4,[]),(2,[]),(6,[]),(12,[]),(16,[]),(21,[]),(17,[]),(0,[(0,3,4)]),(1,[]),(4,[(2,1,3)]),(1,[(1,0,2)]),(3,[(0,0,1)]),(4,[(2,0,2)]),(3,[(0,0,1),(1,1,4)]),(19,[]),(0,[(2,0,2),(0,3,4),(1,2,4)]),(0,[(0,3,4),(1,2,4)]),(13,[]),(6,[(1,0,1)]),(8,[]),(0,[(2,0,2),(0,3,4)]),(0,[(0,3,4),(1,0,2)]),(1,[(2,1,3),(1,0,2)]),(6,[(0,2,3)]),(14,[]),(1,[(2,1,3)]),(0,[(2,0,2),(1,2,4)]),(0,[(2,0,2),(3,3,4)]),(0,[(2,0,2)]),(0,[(3,3,4),(1,0,2)]),(1,[(2,2,4)]),(0,[(1,0,2)]),(0,[]),(0,[(1,2,4),(0,5,3)]),(0,[(1,2,4)]),(0,[(1,2,4),(2,5,3)]),(0,[(2,3,4),(1,5,1)]),(0,[(1,2,4),(2,5,1)]),(0,[(3,3,4)]),(0,[(2,3,4)]),(0,[(3,2,3)]),(0,[(0,3,4),(1,0,4)]),(0,[(3,2,4)]),(0,[(1,2,3)]),(0,[(1,3,4)]),(0,[(2,1,3),(1,1,2),(1,0,2)]),(0,[(2,1,3),(1,1,2)]),(0,[(3,1,3)]),(5,[(2,1,3)]),(0,[(0,2,3),(1,5,1)]),(0,[(0,2,3)]),(0,[(2,2,3),(1,5,4)]),(0,[(2,0,2),(2,2,4)]),(0,[(1,0,2),(2,5,3),(3,6,4)]),(0,[(2,2,3)]),(0,[(3,1,2),(1,0,2)]),(0,[(0,2,4)]),(0,[(2,2,3),(3,5,4)]),(15,[]),(0,[(2,2,4)]),(0,[(1,1,2),(1,0,2)]),(0,[(1,1,2)]),(0,[(3,1,4)]),(0,[(1,1,3)]),(0,[(1,1,2),(2,5,3)]),(0,[(3,1,4),(1,5,3)]),(0,[(3,1,2)]),(0,[(1,1,4)]),(0,[(1,2,4),(0,5,1)]),(0,[(2,3,4),(3,5,1)]),(0,[(2,0,2),(2,1,3)]),(0,[(2,1,3),(1,0,2)]),(0,[(1,1,2),(0,5,3)]),(0,[(2,1,3),(2,0,1)]),(0,[(2,1,3)]),(0,[(3,1,4),(3,5,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[8,9,10,11,12,13,14,15,17,18,19,24,25,26,27,28,29,33,34,35,36,37,38,39,41,42,43,44,45,46,47,49,50,51,57,58,59],[0,1,2,3,4,5,6,7,16,20,21,22,23,30,31,32,40,48,52,53,54,55,56,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,16777216,33554432,67108864,134217728,268435456,536870912,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,562949953421312,1125899906842624,2251799813685248,144115188075855872,288230376151711744,576460752303423488]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,65536,1048576,2097152,4194304,8388608,1073741824,2147483648,4294967296,1099511627776,281474976710656,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 83 83 134217727 37 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656,18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0,2,3,5,4,6,7,8,12,13,10,11,9,26,24],[16,17,21,18,25,19,14,15,20,22,31,83,23,84,85,65],[30,86,88,91,92,94,109,37,112,123,27,29,87,89,93,95],[102,110,119,124,160,100,105,108,116,130,151,152,28,33,42,90],[99,107,113,115,118,122,125,126,129,146,34,97,101,103,106,128],[136,139,144,147,148,149,153,154,155,159,248,36,96,104,111,114],[117,120,131,134,137,138,140,143,145,157,188,218,281,345,457,459],[460,461,32,40,43,44,98,121,127,135,141,142,158,181,200,204],[210,224,242,301,312,374,404,424,132,133,156,161,163,166,167,168],[169,171,175,178,186,187,203,209,216,219,223,226,227,231,233,234],[238,240,243,247,254,260,270,271,282,295,310,311,316,321,333,346],[363,371,379,384,386,389,390,393,402,403,406,423,427,439,454,455],[46,150,165,179,182,184,185,193,194,195,196,197,206,213,214,220],[221,222,229,230,237,241,244,245,255,258,259,268,269,273,275,279],[283,286,289,293,296,298,309,315,317,323,325,329,332,334,336,337],[339,340,344,348,351,353,357,361,362,370,380,385,387,391,392,394],[405,408,421,425,426,435,438,451,452,453,456]]
def stop_d_2 : List (List Nat) := [[Jg,Jj,Vy]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_2 : 1 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[Jg,JX,Jb,Jl],[Jg,JE,JG,Jh],[Jg,JE,Jb,JQ],[Jg,JG,Jj,JQ],[Jg,Jb,Jj,Qg],[Jg,Jj,KM,Jl],[Jg,Jd,Vy,Ja],[Jo,Ja,KQ,Ji],[Jo,Kr,Jn,Ji],[JX,Jr,Jq,Jc],[JX,Je,Jn,Jl],[JX,Ja,Jn,Ji]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 3 [789548]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 12 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[Jg,Jp,Jo,Jb,Jl],[Jg,JC,Jm,Jb,Jh],[Jg,J4,Jb,Jj,Jl],[Jg,Jo,Km,Ja,Jc],[Jg,Jo,JP,Ja,Jc],[Jg,Jo,Jd,Ja,KR],[Jg,JX,Jb,Ja,Jc],[Jg,Jm,KM,Ja,Jc],[Jg,Jt,Jb,JQ,Ja],[Jg,JE,Jf,JG,Jd],[Jg,JE,Jf,Jb,Jv],[Jg,JE,Jb,Jj,Jh],[Jg,JE,Jb,Jh,Ja],[Jg,JE,Jb,Jh,Jl],[Jg,0x0f0fffffff0f0000,Jf,Jb,Jd],[Jg,Js,Jk,Jj,Jl],[Jg,JL,Jb,Jj,Jl],[Jg,Jy,Jj,Jh,Jl],[Jg,Jf,Jj,KB,Jl],[Jg,JM,Jb,Jj,Jl],[Jg,JG,Jj,Jh,Jl],[Jg,JG,Jd,JQ,Ja],[Jg,Jb,Jj,Kp,Jl],[Jg,Jb,Jj,KK,Jl],[Jg,Jb,Jj,JQ,Jl],[Jg,Jb,Jj,Ke,Jl],[Jg,Jb,Jj,Jh,JB],[Jg,Jb,Jj,Jh,JV],[Jg,Jb,Jj,KL,Jl],[Jg,Jb,Jj,Jz,Jl],[Jg,Jb,K6,Jh,Jl],[Jg,Jb,Jd,Qg,Ja],[Jg,Jb,Qd,Jh,Ja],[Jg,Jj,KM,Ja,Jc],[Jg,Jd,KM,Ja,Jl],[Jp,Jo,Jr,Jq,Jc],[Jp,Jo,Je,Jn,Jl],[Jp,Jo,Ja,Jn,Ji],[KV,Jk,Jd,Ja,Jc],[KV,Jk,Jd,Ja,Jn],[QS,Jb,Jj,Je,JB],[Jo,J9,Ja,Jn,Ji],[Jo,JO,Ja,Jn,Ji],[Jo,Km,Ja,Jc,Ji],[Jo,Jb,Kr,Jc,Ji],[Jo,JP,Ja,Jc,Ji],[Jo,JP,Ja,Jn,Ji],[Jo,JS,Ja,Jn,Ji],[Jo,Jd,Qe,Ja,Ji],[Jo,Jd,J6,Ja,Jn],[Jo,Je,Ja,KQ,Jc],[Jo,Ja,Jx,Jn,Ji],[QT,Jd,Ja,Jn,Ji],[KE,Jd,Ja,Jn,Ji],[JX,Jr,Je,Ja,Jc],[JX,Jb,Je,Jq,Jc],[JX,Jb,Je,Jc,Jl],[JX,Jb,Ja,Jc,Ji],[JX,Vc,Je,Ja,Jc],[JX,Je,Ja,Jc,Jn],[Jm,Jz,Ja,Jn,Ji],[JE,JG,Jh,Je,Jc],[JE,Jb,JQ,Je,Jc],[Jr,Jj,Jz,Jq,Jc],[Kb,Jb,Jj,Jh,Jl],[JG,Jj,JQ,Je,Jc],[Jb,Jj,Qg,Je,Jc],[Jb,0xf1f10101f1f10000,Je,JF,Jc],[KH,Jd,Ja,Jn,Ji],[Jk,Kd,Jd,Jn,Ji],[Jk,KI,Ja,Jn,Ji],[Jk,Jd,Qe,Ja,Ji],[Jk,Jd,Ja,KQ,Ji],[Jk,Jd,Ja,VH,Ji],[Jk,Jd,Kr,Jn,Ji],[Jk,KJ,Ja,Jn,Ji],[Jj,Jz,Je,Jn,Jl],[Jj,Jz,Ja,Jn,Ji]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 12) (nx := stop_x_3) (decHints stop_P 43 [0x2c3c2c2c0cdb0c4d,0x1d1d0c3c6c7c6c6c,0xc40fac3d9c2d7c7c,0xc0c3d9c9c040f8c8,0xf1d6c9c3c2c3daca,2889714752]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 78 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[Jg,JN,Jb,Jj,Jh,Jc],[Jg,Jp,Jo,Jb,Ja,Jc],[Jg,Jp,Jf,Jb,Jd,JB],[Jg,Jp,Jf,Jb,Jd,JV],[Jg,Jp,JR,Jb,Jd,Jl],[Jg,Jp,Jb,Jk,Jd,Jl],[Jg,Jp,Jb,Jd,Jh,Jl],[Jg,QP,Jf,Jb,Jd,Jl],[Jg,Qn,Jf,Jb,Jd,Jl],[Jg,Kk,Jm,Jb,Jh,Jc],[Jg,Kk,Jb,Jd,Jh,Jl],[Jg,JA,Jo,Jb,Jd,Ja],[Jg,JA,Jm,Jb,Jh,Ja],[Jg,JA,QY,Jf,Jb,Jd],[Jg,JA,Jb,Jj,Jh,Ja],[Jg,JA,Jb,Jd,Kp,Ja],[Jg,JC,Jm,Jf,Jb,Jd],[Jg,JC,Jb,Jd,Jh,Ja],[Jg,KW,Jb,Jd,Jh,Ja],[Jg,JJ,Jb,Jj,Jh,Jc],[Jg,J4,Jt,Jb,Ja,Jc],[Jg,J4,Jt,Jb,Ja,Jl],[Jg,J4,Jb,Jd,Ja,Jl],[Jg,Jo,Js,Jd,Ja,Jc],[Jg,Jo,Jw,Jd,Ja,Jc],[Jg,Jo,Jb,Jd,Ja,Jl],[Jg,Jo,Jb,Ja,Jx,Jc],[Jg,Jo,Jd,Ja,Jc,Jn],[Jg,KE,Jb,Jd,Ja,Jc],[Jg,Jm,Js,Jk,Ja,Jc],[Jg,Jm,JL,Jb,Ja,Jc],[Jg,Jm,Jf,KB,Ja,Jc],[Jg,Jm,JM,Jb,Ja,Jc],[Jg,Jm,Jb,Jj,Jh,Jc],[Jg,Jm,Jb,Qc,Jh,Ja],[Jg,Jm,Jb,Ko,Jh,Jc],[Jg,Jm,Jb,Kp,Ja,Jc],[Jg,Jm,Jb,KK,Ja,Jc],[Jg,Jm,Jb,Jh,Ja,JV],[Jg,Jm,Jb,Jh,Ja,Ji],[Jg,Jm,Jb,Jh,Ja,Jl],[Jg,Jm,Jb,KL,Ja,Jc],[Jg,Jm,Jb,Jz,Ja,Jc],[Jg,QX,Jb,Jh,Ja,Jc],[Jg,KY,Jb,Jh,Ja,Jc],[Jg,Jt,Jf,Jb,Jj,Jc],[Jg,Jt,Jf,Jb,Jj,Jl],[Jg,Jt,Jf,Jb,Jv,Ja],[Jg,Jt,Jb,Jh,Ja,Jc],[Jg,Jt,Jb,Jh,Ja,Jl],[Jg,KZ,Jf,Jb,Jd,Jc],[Jg,K1,Jb,Jj,Jh,Ja],[Jg,Qr,Jf,Jb,Jd,Ja],[Jg,JE,Jf,Jb,Jj,Jd],[Jg,JE,Jf,Jb,Jd,Ja],[Jg,JE,Jf,Jb,Jd,Jl],[Jg,Js,Jf,Jb,Jj,Jl],[Jg,Js,Jk,Jj,Ja,Jc],[Jg,Js,Jk,Jd,Ja,Jl],[Jg,JL,Jb,Jj,Ja,Jc],[Jg,JL,Jb,Jd,Ja,Jl],[Jg,Jw,Jk,Jd,Ja,Jl],[Jg,Jy,Jf,Jj,Jd,Jl],[Jg,Jy,Jd,Jh,Ja,Jl],[Jg,JZ,Jb,Jj,Jd,Jl],[Jg,Jf,JG,Jj,Jd,Jl],[Jg,Jf,Jb,Vk,Jd,Jl],[Jg,Jf,Jb,Jj,J0,Jl],[Jg,Jf,Jb,Jj,Jv,Jl],[Jg,Jf,Jb,Jj,Jd,JB],[Jg,Jf,Jb,Jj,Jd,JV],[Jg,Jf,Jb,Jj,JT,Jl],[Jg,Jf,Jb,Jj,Ju,Jl],[Jg,Jf,Jb,K6,Jd,Jl],[Jg,Jf,Jb,Kd,Jd,Jc],[Jg,Jf,Jb,Vn,Jd,Jl],[Jg,Jf,Jb,Qz,Jd,Jl],[Jg,Jf,Jb,Jd,QA,Ja],[Jg,Jf,Jb,Jd,Qd,Ja],[Jg,Jf,Jb,Jd,KA,Jl],[Jg,Jf,Jj,KB,Ja,Jc],[Jg,Jf,Jd,KB,Ja,Jl],[Jg,JR,Jb,Jj,Jd,Jl],[Jg,JM,Jb,Jj,Ja,Jc],[Jg,JM,Jb,Jd,Ja,Jl],[Jg,Km,Jk,Jd,Ja,Jc],[Jg,JG,Jd,Jh,Ja,Jl],[Jg,Jb,KH,Jd,Ja,Jc],[Jg,Jb,Jk,Jj,Jd,Jl],[Jg,Jb,Jk,KI,Ja,Jc],[Jg,Jb,Jk,KJ,Ja,Jc],[Jg,Jb,Jj,Jd,JH,Jl],[Jg,Jb,Jj,Jd,Jh,Jl],[Jg,Jb,Jj,Kp,Ja,Jc],[Jg,Jb,Jj,KK,Ja,Jc],[Jg,Jb,Jj,Jh,Je,Jl],[Jg,Jb,Jj,Jh,J1,Jc],[Jg,Jb,Jj,Jh,Ja,Kj],[Jg,Jb,Jj,Jh,Ja,Ji],[Jg,Jb,Jj,Jh,Ja,Jl],[Jg,Jb,Jj,Jh,Ki,Jc],[Jg,Jb,Jj,Jh,Jq,Jc],[Jg,Jb,Jj,Jh,Jc,Jl],[Jg,Jb,Jj,Jh,Jl],[Jg,Jb,Jj,KL,Ja,Jc],[Jg,Jb,Jj,Jz,Ja,Jc],[Jg,Jb,K6,Jh,Ja,Jc],[Jg,Jb,Qa,Jh,Ja,Jc],[Jg,Jb,Jv,Ke,Ja,Jc],[Jg,Jb,Jv,Ke,Ja,Jl],[Jg,Jb,Jv,Jh,Ja,Jc],[Jg,Jb,Jv,Jh,Ja,Jl],[Jg,Jb,Jd,Ko,Jh,Jl],[Jg,Jb,Jd,JH,Ja,Kj],[Jg,Jb,Jd,JH,Ja,Jl],[Jg,Jb,Jd,Kp,Ja,Jl],[Jg,Jb,Jd,KK,Ja,Jl],[Jg,Jb,Jd,JQ,Ja,Jc],[Jg,Jb,Jd,JQ,Ja,Jl],[Jg,Jb,Jd,Ke,Ja,Jl],[Jg,Jb,Jd,Jh,J1,Jl],[Jg,Jb,Jd,Jh,Ja,JB],[Jg,Jb,Jd,Jh,Ja,JV],[Jg,Jb,Jd,Jh,Ja,Kj],[Jg,Jb,Jd,Jh,Ja,VR],[Jg,Jb,Jd,Jh,Ki,Jl],[Jg,Jb,Jd,KL,Ja,Jl],[Jg,Jb,Jd,Jz,Ja,Jl],[Jg,KG,Jk,Jd,Ja,Jc],[Jg,Jk,JP,Jd,Ja,Jc],[Jg,Jk,Jd,Kg,Ja,Jc],[Jg,Jk,Jd,Ja,KR],[Jg,Jd,KM,Ja,Jc],[JN,Jb,Jj,Jh,Jc,Ji],[KT,Jb,Jj,Jh,Je,Jc],[Kw,Jk,Jd,Ja,Jn,Ji],[Jp,Jo,Jr,Je,Ja,Jc],[Jp,Jo,Jb,Je,Jq,Jc],[Jp,Jo,Jb,Je,Jc,Jl],[Jp,Jo,Jb,Ja,Jc,Ji],[Jp,Jo,Je,Ja,Jc,Jn],[Jp,Jr,Jk,Jd,Jq,Jc],[Jp,Qu,Jb,Jd,Je,JB],[Jp,Jk,Jd,Je,Jn,Jl],[Jp,Jk,Jd,Ja,Jn,Ji],[Kk,Jm,Jb,Jh,Jc,Ji],[JA,Jo,Jd,Je,Ja,Jn],[Ks,Jm,Jb,Jh,Je,Jc],[Ks,Jk,Jd,Ja,Jn,Ji],[JC,Jm,Jb,Jh,Je,Jc],[JC,Jm,Jb,Jh,Jc,Ji],[JC,Jr,Jk,Jd,Ja,Jc],[JC,Ka,Jf,Jd,Ja,Jn],[JC,Ka,Jk,Jd,Ja,Jc],[JC,Jk,Jd,Je,Ja,Jn],[JC,Jk,Jd,Ja,Jn,Ji],[KV,Jf,Jb,Jd,Ja,Jc],[KV,Jf,Jb,Jd,Ja,Jn],[KW,Jf,Jb,Jd,JT,Ja],[KW,JR,Jb,Jd,Ja],[J3,Jo,Jd,Je,Ja,Jn],[QS,Jb,Jd,Je,Ja,JB],[J4,Jt,Jy,Je,Ja,Jc],[J4,Jt,Jb,Ja,Jc,Ji],[J4,Jb,Jj,Je,Jc,Jl],[J4,Jb,Jv,Je,Ja,Jc],[Jo,J9,Je,Ja,Jc,Jn],[Jo,JO,Jb,Ja,Jc,Ji],[Jo,Js,Jd,Ja,Jc,Ji],[Jo,Jr,Jd,Ja,Jq,Jc],[Jo,Jr,Jd,Ja,Jc,Ji],[Jo,Jr,Je,Ja,Jx,Jc],[Jo,Jw,Jd,Ja,Jc,Ji],[Jo,Qt,Jd,Je,Ja,Jc],[Jo,Ka,Jd,Je,Ja,Jc],[Jo,Ka,Jd,Ja,Jc,Ji],[Jo,Jy,Jd,Je,Ja,Jc],[Jo,0x3f0e3f0e3f0e3f0e,Jd,Je,Ja,Jc],[Jo,Km,Je,Ja,Jc],[Jo,Jb,JS,Ja,Jc,Ji],[Jo,Jb,Jd,Vt,Ja,Ji],[Jo,Jb,Jd,J6,Ja,Jc],[Jo,Jb,Jd,0xfff1fff1ff00ff00,Ja,Jc],[Jo,Jb,Jd,Ja,VM,Ji],[Jo,Jb,0xfefefefe0e0e0e0e,Je,Ja,Jc],[Jo,Jb,Je,Ja,JF,Jc],[Jo,Jb,Je,JF,Jc],[Jo,Jb,Ja,Jx,Jc,Ji],[Jo,JW,Je,Ja,Jc],[Jo,Qx,Jd,Je,Ja,Jc],[Jo,Qy,Jd,Je,Ja,Jc],[Jo,Jk,JP,Je,Ja,Jc],[Jo,Jk,Jd,Ja,Jn,Ji],[Jo,JP,Je,Ja,Jc],[Jo,JP,Je,Ja,Jc,Jn],[Jo,Jd,Qe,Je,Ja,Jc],[Jo,Jd,Je,Ja,Jc,QJ],[Jo,Jd,Je,Ja,Jc,KR],[Jo,Jd,Je,Ja,Jn,Ji],[Jo,Jd,Je,Ja,Jn,Jl],[Jo,Jd,Ja,Jc,Jn,Ji],[Jo,Jd,Ja,Jn,Ji],[Jo,Kq,Je,Ja,Jc],[Jo,Je,Ja,Jx,Jc,Jn],[QT,Jb,Jd,Ja,Jc,Ji],[KE,Jr,Jd,Je,Ja,Jc],[KE,Jb,Jd,Ja,Jc,Ji],[KE,Jd,Je,Ja,Jc,Jn],[JX,Jb,Je,Ja,Jc],[QU,Jm,Jb,Jh,Ja,Jc],[Jm,Js,Jk,Ja,Jc,Ji],[Jm,JL,Jb,Ja,Jc,Ji],[Jm,Jr,Jz,Je,Ja,Jc],[Jm,JD,Jb,Jh,Ja,Ji],[Jm,Jy,Jh,Je,Ja,Jc],[Jm,Jf,Ju,Ja,Jn,Ji],[Jm,JM,Jb,Ja,Jc,Ji],[Jm,Kb,Jb,Jh,Ja,Jc],[Jm,Jb,Jj,Jh,Jc,Ji],[Jm,Jb,Ko,Jh,Jc,Ji],[Jm,Jb,Qf,Ja,Jc,Ji],[Jm,Jb,Jh,KN,Ja,Jc],[Jm,Jb,Jh,J6,Ja,Jc],[Jm,Jb,Jh,KO,Ja,Jc],[Jm,Jb,Jh,VD,Ja,Jc],[Jm,Jb,Jh,Kh,Jc,Ji],[Jm,Jb,Jh,Ja,Jn,Ji],[Jm,Jb,Jz,Ja,Jc,Ji],[Jm,Jk,Jd,Ja,Jn,Ji],[Jm,Jz,Je,Ja,Jc,Jn],[Qq,JR,Jb,Jd,Ja,Jc],[QZ,Jf,Jb,Jj,Je,JB],[J9,Jk,Jd,Ja,Jn,Ji],[JO,Jk,Jd,Ja,Jn,Ji],[Jt,Jw,Jk,Je,Ja,Jc],[Jt,Jy,Jf,Jj,Je,Jc],[Jt,Jy,Jh,Je,Ja,Jc],[Jt,Jf,Jb,Jj,Jc,Ji],[Jt,Jb,JQ,Je,Ja,Jc],[Jt,Jb,Jh,Ja,Jc,Ji],[KZ,Jf,Jb,Jd,Jc,Ji],[K0,Jb,Jj,Jh,Je,Jc],[K0,Jb,Jh,Je,Ja,Jc],[JE,Jf,JG,Jd,Je,Jc],[JE,Jf,Jb,Jv,Je,Jc],[JE,Jb,Jj,Jh,Je,Jc],[JE,Jb,Jh,Je,Ja,Jc],[JE,Jb,Jh,Je,Jc,Jl],[Q1,Jf,Jb,Jj,Je,Jc],[Js,Jk,Jj,Je,Jq,Jc],[Js,Jk,Jj,Je,Jc,Jl],[Js,Jk,Jj,Ja,Jc,Ji],[0x3131313131313030,Jd,Je,Ja,Jc],[JL,Jb,Jj,Je,Jq,Jc],[JL,Jb,Jj,Je,Jc,Jl],[JL,Jb,Jj,Ja,Jc,Ji],[Jr,Jf,Jj,Ju,Jq,Jc],[Jr,Jb,Jj,Jh,Jq,Jc],[Jr,KH,Jd,Je,Ja,Jc],[Jr,Jk,Jj,Jd,Jq,Jc],[Jr,Jk,KI,Je,Ja,Jc],[Jr,Jk,KJ,Je,Ja,Jc],[Jr,Jj,Jz,Je,Ja,Jc],[Jr,Jd,Jz,Ja,Jq,Jc],[JD,Jf,Jb,Kd,Jd,Ji],[JD,Jb,Jj,Jh,Je,Jl],[JD,Jb,Jj,Jh,Ja,Ji],[Jy,Jj,Jh,Je,Ja,Jc],[Jy,Jj,Jh,Je,Jc,Jl],[Jy,Jv,Ke,Je,Ja,Jc],[Jy,Jv,Jh,Je,Ja,Jc],[Jy,Jd,0xf1f1f1f1f1f1f0f0,Je,Ja,Jc],[Jy,Jd,JQ,Je,Ja,Jc],[Qu,Jb,Jj,Jd,Je,JB],[Jf,Kb,Jb,Jj,Jd,Jl],[Jf,Jb,Kd,Jd,Jn,Ji],[Jf,Jb,Jd,Ja,KQ,Ji],[Jf,Jb,Jd,Kr,Jn,Ji],[Jf,Jj,Ju,Je,Jn,Jl],[Jf,Jj,Ju,Ja,Jn,Ji],[Jf,Jd,Vx,Ja,Jn,Ji],[JM,Jb,Jj,Je,Jq,Jc],[JM,Jb,Jj,Je,Jc,Jl],[JM,Jb,Jj,Ja,Jc,Ji],[Km,Jk,Jd,Ja,Jc,Ji],[Kb,Jb,Jj,Jh,Ja,Jc],[Kb,Jb,Jd,Jh,Ja,Jl],[Q8,Jk,Jd,Je,Ja,Jc],[JG,Jj,Jh,Je,Jc,Jl],[JG,Jd,JQ,Je,Ja,Jc],[Jb,KH,Jd,Ja,Jc,Ji],[Jb,Jk,Jj,Je,JF,Jc],[Jb,Jk,Kd,Jd,Jc,Ji],[Jb,Jk,KI,Ja,Jc,Ji],[Jb,Jk,Jd,Kr,Jc,Ji],[Jb,Jk,KJ,Ja,Jc,Ji],[Jb,Vh,Jj,Jh,Ja,Jc],[Jb,K5,Jj,Jh,Ja,Jc],[Jb,Jj,JH,Je,JF,Jc],[Jb,Jj,Qf,Ja,Jc,Ji],[Jb,Jj,JQ,Je,Jc,Jl],[Jb,Jj,Ke,Je,Jc,Jl],[Jb,Jj,Jh,KN,Ja,Jc],[Jb,Jj,Jh,Kf,Je,Jl],[Jb,Jj,Jh,Je,Ki,Jc],[Jb,Jj,Jh,Je,Qi,Jc],[Jb,Jj,Jh,Je,Kv,Jc],[Jb,Jj,Jh,Je,JF,Jc],[Jb,Jj,Jh,Je,Qj,Jc],[Jb,Jj,Jh,Je,Qk,Jc],[Jb,Jj,Jh,Je,Ql,Jc],[Jb,Jj,Jh,Je,Jc,JB],[Jb,Jj,Jh,Je,Jc,JV],[Jb,Jj,Jh,Je,JB],[Jb,Jj,Jh,Je,Jn,Jl],[Jb,Jj,Jh,J6,Ja,Jc],[Jb,Jj,Jh,KS,Ja,Jc],[Jb,Jj,Jh,VA,Ja,Jc],[Jb,Jj,Jh,KO,Ja,Jc],[Jb,Jj,Jh,Ja,Jn,Ji],[Jb,Jj,Jh,Jc,Ji,Jl],[Jb,Jj,Jz,Je,Jq,Jc],[Jb,Jj,Jz,Je,Jc,Jl],[Jb,Jj,Jz,Ja,Jc,Ji],[Jb,Vl,Jh,Ja,Jc,Ji],[Jb,Kd,Jd,Jh,Jc,Ji],[Jb,K8,Jh,Ja,Jc,Ji],[Jb,Jv,Ke,Ja,Jc,Ji],[Jb,Jv,Jh,Ja,Jc,Ji],[Jb,Jd,JT,Kp,Ja,Jc],[Jb,Jd,Ku,Jh,Jc,Ji],[Jb,Jd,0xf1f1f1f1f1f10000,Je,Ja,Jc],[Jb,Jd,0xfafa0a0afafa0000,Je,JF,Jc],[Jb,Jd,Kp,Ja,Jc,Ji],[Jb,Jd,JQ,Ja,Jc,Ji],[Jb,Jd,Jh,Ja,Qm,Ji],[Jb,Jd,Jh,Ja,VJ,Ji],[Jb,Jd,Jh,Kv,Jc,Ji],[Jb,Jd,Jh,Kr,Jc,Ji],[Jb,Jd,Qg,Je,Ja,Jc],[Jb,Vo,Jh,Je,Ja,Jc],[Jb,Qb,Jh,Ja,Jc,Ji],[Jb,Qd,Jh,Je,Ja,Jc],[Jb,Vr,Jh,Ja,Jc,Ji],[Q9,Jk,Jd,Je,Ja,Jc],[K3,Jk,Jd,Je,Ja,Jc],[K3,Jk,Jd,Ja,Jc,Ji],[Vc,Jj,Je,Ja,Jc],[KG,Jk,Jd,Ja,Jc,Ji],[K4,Jk,Jj,Je,Ja,Jc],[Ve,Jk,Jd,Ja,Jc,Ji],[Ky,Jk,Jd,Ja,Jn,Ji],[Kz,Jk,Jd,Ja,Jn,Ji],[KH,Jd,Je,Ja,Jc,Jn],[Vg,Jk,Jd,Ja,Jn,Ji],[Jk,Jj,Jd,Je,Jn,Jl],[Jk,Jj,Jd,Ja,Jn,Ji],[Jk,KI,Je,Ja,Jc,Jn],[Jk,JP,Jd,Ja,Jc,Ji],[Jk,JP,Jd,Ja,Jn,Ji],[Jk,JS,Jd,Ja,Jn,Ji],[Jk,Jd,Vp,Je,Ja,Jc],[Jk,Jd,Qe,Je,Ja,Jc],[Jk,Jd,Je,VE,Jc],[Jk,Jd,Je,Ja,KQ,Jc],[Jk,Jd,Je,Ja,VH,Jc],[Jk,Jd,Je,Ja,VP],[Jk,Jd,J6,Ja,Jn],[Jk,Jd,VB,Ja,Jn],[Jk,Jd,Kg,Ja,Jc,Ji],[Jk,Jd,Kg,Ja,Jn,Ji],[Jk,Jd,Kh,Ja,Jn,Ji],[Jk,Jd,Ja,Jx,Jn,Ji],[Jk,KJ,Je,Ja,Jc,Jn],[Jj,Jz,Je,Ja,Jc,Jn],[Jd,KM,Je,Ja,Jc],[Jd,Jz,Je,Ja,Jn,Jl],[Jd,Jz,Ja,Jn,Ji]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 78) (nx := stop_x_4) (decHints stop_P 378 [0xd1eb0c0c12deb05f,0x2c2c8b1eb80f01f4,0x37c6cfb3c3c8cbc1,0xc6d40f6deb1d0d0c,0xf4dac8ceb33c80f2,0x50f0eb3f5d3d9c12,0x9c21f3cadad5b50f,0xdbc3dcd11f31f01f,0xf11f80f70fdc32f6,0x2f21f6c5d5d32f11,0x31fbddd3ebdcb3f2,0xcbd32f4ddbebbcdb,0x2fac3ad21f50fdcb,0x70fdc2d32f3c60f1,0xf22f31fbd52febcd,0x32f70f6dbccd8c60,0xd1a7c121d1242fdc,0x1b1f14fdb52f40fd,0x90fa2f90f092ff4f,0x4f62fb2f0c7d161f,0xfd7d90f7d62fe4f0,0x22c2cdbd4f62fd1f,0xf1a0fc3f5b15b25b,0xd3f8d03cec0d730d,0x0f1c0fab90f9bb0f,0x1bd4f1430dfed6cc,0x4168f4145c1430df,0x1d41fc1f101082f1,0x7dab7c1ab72f0d0f,0xf82f72f430df41f1,0xab0db0fed8dd0f62,0xf051fe3f1082f101,0x2f04f092f5cf3f51,0xec2ec2f61f2db2fa,0x71f8cb0f00fe2f8d,0x2fd2f71f4dac3d9c,0xf00ee0f50f1b3f41,0xec1ad81fe0fe0f92,0xde1fe2fd1f00f81f,0x71f81f81fc0f25d9,0xf4fd22f91f21f91f,0x1f14fd3fe2fb1f00,0xdbcdbebcd60fd2f9,0xb9de1fbcdbec0b06,0xa1f61fe1fa2fe0fe,0x42fa1f141b2f9ddc,0xd0d43903f3f0a80f,0x1fb1f9d51f9be1ff,0xede3f9bd0f430df4,0x0f4fd1fe4f1b0c1f,0xa0fc3f2d4f11b202,0xe1f9d04f4b14f82f,0x2f9d9b0d0e1f10b1,28]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 378 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[QK,Jk,Jd,Je,Ja,Jc],[QL,Jk,Jd,Je,Ja,Jc],[QN,Jk,Jd,Je,Ja,Jn],[J7,Jg,Jb,Jd,Jh,Ja,Jc],[J7,Jb,Jd,Jh,Ja,Jc,Ji],[Jg,JN,Jf,Jb,Jj,Jd,Jc],[Jg,JN,Jb,Jd,Jh,Ja,Jc],[Jg,Kw,Jb,Jk,Jd,Ja,Jc],[Jg,Jp,JJ,Jf,Jb,Jd,Jc],[Jg,Jp,Jm,Jf,Jb,Jd,Jc],[Jg,Jp,Jf,Jb,Jd,J1,Jc],[Jg,Jp,Jf,Jb,Jd,Jl],[Jg,Jp,JR,Jb,Jd,Ja,Jc],[Jg,Jp,Jb,Jk,Jd,Ja,Jc],[Jg,Jp,Jb,Jd,Jh,Ja,Jc],[Jg,QP,Jf,Jb,Jd,Ja,Jc],[Jg,Qn,Jf,Jb,Jd,Ja,Jc],[Jg,Kk,Jb,Jd,Jh,Ja,Jc],[Jg,JA,Jm,Jf,Jb,Jd,Ja],[Jg,JA,Jf,Jb,Jj,Jd,Ja],[Jg,JA,Jf,Jb,J0,Jd,Ja],[Jg,JA,Jf,Jb,Jd,JT,Ja],[Jg,JA,Jf,Jb,Jd,J1,Ja],[Jg,JA,JR,Jb,Jd,Ja],[Jg,JA,Jb,Jk,Jd,Ja],[Jg,JA,Jb,Jd,Jh,Je,Ja],[Jg,JA,Jb,Jd,Jh,Ja],[Jg,JC,Jf,Jb,Jd,Ja],[Jg,KW,Jf,Jb,Jd,Ja],[Jg,Kl,Jb,Jd,Jh,Ja,Jc],[Jg,JJ,Jf,Jb,Jj,Jd,Jc],[Jg,JJ,Jb,Jd,Jh,Ja,Jc],[Jg,Jo,Jb,Jk,Jd,Ja,Jc],[Jg,Jo,Jb,Jd,Ja,Jc],[Jg,0x0f0f0000000f0000,Jf,Jb,Jd,Ja,Jc],[Jg,Jm,Js,Jf,Jb,Ja,Jc],[Jg,Jm,Jf,Jb,Jj,Jd,Jc],[Jg,Jm,Jf,Jb,J0,Ja,Jc],[Jg,Jm,Jf,Jb,Jd,Qc,Ja],[Jg,Jm,Jf,Jb,Jd,Ja,JV],[Jg,Jm,Jf,Jb,Jd,Ja,Ji],[Jg,Jm,Jf,Jb,Jd,Ja,Jl],[Jg,Jm,Jf,Jb,JT,Ja,Jc],[Jg,Jm,Jf,Jb,Ju,Ja,Jc],[Jg,Jm,JR,Jb,Jd,Ja,Jc],[Jg,Jm,Jb,Jk,Jd,Ja,Jc],[Jg,Jm,Jb,Jd,Jh,Ja,Jc],[Jg,Jm,Jb,Jh,Je,Ja,Jc],[Jg,Jm,Jb,Jh,Ja,Jc],[Jg,QX,Jf,Jb,Jd,Ja,Jc],[Jg,QY,Jf,Jb,Jd,Ja,Jc],[Jg,Qq,Jf,Jb,Jd,Ja,Jc],[Jg,KX,Jf,Jb,Jd,Ja,Jc],[Jg,KY,Jf,Jb,Jd,Ja,Jc],[Jg,J9,Jf,Jb,Jd,Ja,Jc],[Jg,JO,Jf,Jb,Jd,Ja,Jc],[Jg,Jt,Jf,Jb,Jd,Ja,Jc],[Jg,Jt,Jf,Jb,Jd,Ja,Jl],[Jg,Jt,Jf,Jb,Ja,Jc],[Jg,Jt,Jf,Jb,Ja,Jl],[Jg,K1,Jf,Jb,Jj,Jd,Ja],[Jg,Js,Jf,Jb,Jj,Ja,Jc],[Jg,Js,Jf,Jb,Jd,Ja,Jl],[Jg,Js,Jk,Jd,Ja,Jc],[Jg,JL,Jb,Jd,Ja,Jc],[Jg,Jw,Jf,Jb,Jd,Ja,Jl],[Jg,Jw,Jk,Jd,Ja,Jc],[Jg,Jy,Jf,Jd,Ja,Jc],[Jg,Jy,Jf,Jd,Ja,Jl],[Jg,JZ,Jb,Jd,Ja,Jc],[Jg,JZ,Jb,Jd,Ja,Jl],[Jg,Jf,Km,Jb,Jd,Ja,Jc],[Jg,Jf,JG,Jd,Ja,Jl],[Jg,Jf,Jb,KG,Jd,Ja,Jc],[Jg,Jf,Jb,Vi,Jd,Ja,Jc],[Jg,Jf,Jb,Vk,Jd,Ja,Jc],[Jg,Jf,Jb,Jj,J0,Ja,Jc],[Jg,Jf,Jb,Jj,Jd,Je,Jl],[Jg,Jf,Jb,Jj,Jd,J1,Jc],[Jg,Jf,Jb,Jj,Jd,Ja,Kj],[Jg,Jf,Jb,Jj,Jd,Ja,Ji],[Jg,Jf,Jb,Jj,Jd,Ja,Jl],[Jg,Jf,Jb,Jj,Jd,Ki,Jc],[Jg,Jf,Jb,Jj,Jd,Jx,Jc],[Jg,Jf,Jb,Jj,Jd,Jq,Jc],[Jg,Jf,Jb,Jj,Jd,Jc,Jl],[Jg,Jf,Jb,Jj,Jd,Jl],[Jg,Jf,Jb,Jj,JT,Ja,Jc],[Jg,Jf,Jb,Jj,Ju,Ja,Jc],[Jg,Jf,Jb,K6,Jd,Ja,Jc],[Jg,Jf,Jb,Vn,Jd,Ja,Jc],[Jg,Jf,Jb,Qz,Jd,Ja,Jc],[Jg,Jf,Jb,K9,Jd,Ja,Jc],[Jg,Jf,Jb,Qa,Jd,Ja,Jc],[Jg,Jf,Jb,J0,Jd,Ja,Jl],[Jg,Jf,Jb,JP,Jd,Ja,Jc],[Jg,Jf,Jb,JS,Jd,Ja,Jc],[Jg,Jf,Jb,Jv,Jd,Ja,Jc],[Jg,Jf,Jb,Jv,Jd,Ja,Jl],[Jg,Jf,Jb,Jv,Ja,Jc],[Jg,Jf,Jb,Jv,Ja,Jl],[Jg,Jf,Jb,Jd,JT,Ja,Jl],[Jg,Jf,Jb,Jd,Vs,Ja,Jc],[Jg,Jf,Jb,Jd,QB,Ja,Jc],[Jg,Jf,Jb,Jd,KA,Ja,Jc],[Jg,Jf,Jb,Jd,Ju,Ja,Jl],[Jg,Jf,Jb,Jd,QE,Ja,Jc],[Jg,Jf,Jb,Jd,VC,Ja,Jc],[Jg,Jf,Jb,Jd,J1,Ja,JB],[Jg,Jf,Jb,Jd,J1,Ja,Jl],[Jg,Jf,Jb,Jd,J1,Jl],[Jg,Jf,Jb,Jd,QH,Ja,Jc],[Jg,Jf,Jb,Jd,Kg,Ja,Jc],[Jg,Jf,Jb,Jd,Qh,Ja,Jc],[Jg,Jf,Jb,Jd,Kh,Ja,Jc],[Jg,Jf,Jb,Jd,Ja,0xfffff0f000ff00f0,Jc],[Jg,Jf,Jb,Jd,Ja,0xfffff0f0f0fff0f0,Jc],[Jg,Jf,Jb,Jd,Ja,JB],[Jg,Jf,Jb,Jd,Ja,JV],[Jg,Jf,Jb,Jd,Ja,KR],[Jg,Jf,Jb,Jd,Ja,Kj],[Jg,Jf,Jb,Jd,Ki,Jl],[Jg,Jf,JW,Jd,Ja,Jc],[Jg,Jf,KF,Jd,Ja,Jc],[Jg,Jf,J0,Jd,KB,Ja,Jc],[Jg,Jf,Jd,KB,Ja,Jc],[Jg,K2,Jb,Jd,Ja,Jc],[Jg,JR,Jb,Jj,Jd,Ja,Jc],[Jg,JR,Jb,Jd,Ja,Jx,Jc],[Jg,JR,Jb,Jd,Ja,Jl],[Jg,Kx,Jb,Jd,Ja,Jc],[Jg,Q6,Jb,Jd,Ja,Jc],[Jg,JM,Jb,Jd,Ja,Jc],[Jg,Jb,Ky,Jk,Jd,Ja,Jc],[Jg,Jb,Kz,Jk,Jd,Ja,Jc],[Jg,Jb,Jk,Jj,Jd,Ja,Jc],[Jg,Jb,Jk,Jd,Ja,Jx,Jc],[Jg,Jb,Jk,Jd,Ja,Jl],[Jg,Jb,Jj,Jd,JH,Ja,Jc],[Jg,Jb,Jj,Jd,Jh,Ja,Jc],[Jg,Jb,Jj,Jh,Je,Ja,Jc],[Jg,Jb,Jj,Jh,Ja,Jc],[Jg,Jb,J0,Jd,KK,Ja,Jc],[Jg,Jb,J0,Jd,Jh,Ja,Jc],[Jg,Jb,Jd,JT,Jh,Ja,Jc],[Jg,Jb,Jd,JT,KL,Ja,Jc],[Jg,Jb,Jd,Ko,Jh,Ja,Jc],[Jg,Jb,Jd,JH,Ja,Jc],[Jg,Jb,Jd,Kp,Ja,Jc],[Jg,Jb,Jd,KK,Ja,Jc],[Jg,Jb,Jd,Jh,Je,Ja,Jl],[Jg,Jb,Jd,Jh,JU,Ja,Jc],[Jg,Jb,Jd,Jh,J1,Ja,Jc],[Jg,Jb,Jd,Jh,Ja,Ki,Jc],[Jg,Jb,Jd,Jh,Ja,Jx,Jc],[Jg,Jb,Jd,Jh,Ja,Jq,Jc],[Jg,Jb,Jd,Jh,Ja,Jc,JI],[Jg,Jb,Jd,Jh,Ja,Jc,Ji],[Jg,Jb,Jd,Jh,Ja,Jc,Jl],[Jg,Jb,Jd,Jh,Ja,Ji],[Jg,Jb,Jd,Jh,Ja,Jl],[Jg,Jb,Jd,KL,Ja,Jc],[Jg,Jb,Jd,Jz,Ja,Jc],[Jg,Jk,Jd,Ja,Jc,Jn],[QO,Jb,Jd,Jh,Je,Ja,Jc],[JN,Jf,Jb,Jj,Jd,Jc,Ji],[JN,Jb,Jj,Jh,Je,Jc],[JN,Jb,Jd,Jh,Ja,Jc,Ji],[KT,Jf,Jb,Jj,Jd,Je,Jc],[KT,Jb,Jd,Jh,Je,Ja,Jc],[Kw,Jr,Jk,Jd,Je,Ja,Jc],[Kw,Jw,Jk,Jd,Je,Jc],[Kw,Jb,Jk,Jd,Ja,Jc,Ji],[Kw,Jk,Jd,Je,Ja,Jc,Jn],[Jp,Jo,Jb,Je,Ja,Jc],[Jp,Jm,Jf,Jb,Jd,Jc,Ji],[Jp,Jr,Jf,Jb,Jd,Jq,Jc],[Jp,Jr,Jk,Jd,Je,Ja,Jc],[Jp,Jf,Jb,Jd,Je,Jc,JB],[Jp,Jf,Jb,Jd,Je,Jc,JV],[Jp,Jf,Jb,Jd,Je,JB],[Jp,Jf,Jb,Jd,Je,Jn,Jl],[Jp,Jf,Jb,Jd,Ja,Jn,Ji],[Jp,JR,Jb,Jd,Je,Ja,Jc],[Jp,Jb,Jk,Jd,Je,Jq,Jc],[Jp,Jb,Jk,Jd,Je,Jc,Jl],[Jp,Jb,Jk,Jd,Ja,Jc,Ji],[Jp,Jb,Jd,Jh,Je,Jq,Jc],[Jp,Jb,Jd,Jh,Je,Jc,Jl],[Jp,Jb,Jd,Jh,Ja,Jc,Ji],[Jp,Jk,Jd,Je,Ja,Jc,Jn],[Qn,Jf,Jb,Jd,Je,Ja,Jc],[Kk,Jm,Jb,Jh,Je,Jc],[Kk,Jb,Jd,Jh,Je,Jq,Jc],[Kk,Jb,Jd,Jh,Je,Jc,Jl],[Kk,Jb,Jd,Jh,Ja,Jc,Ji],[J2,Jm,Jb,Jh,Je,Ja,Jc],[J2,Jf,Jb,Jd,Ja,JB],[J2,Jb,Jj,Jh,Je,Ja,Jc],[J2,Jb,Jd,Jh,Ja,Jc,Ji],[Qo,Jf,Jb,Jd,Ja,Jl],[Qo,Jb,Jd,Jh,Ja,Jc],[Qp,Jb,Jk,Jd,Je,Ja,Jc],[Qp,Jb,Jd,Jh,Je,Ja,Jc],[0x0000fff0fff0fff0,Jf,Jb,Jd,Je,Ja,Jc],[JA,Jo,Jb,Jd,Je,Ja,Jc],[JA,Jm,Jb,Jh,Je,Ja,Jc],[JA,Jf,Jb,Jd,Ku,Je,Jc],[JA,Jb,Jj,Jh,Je,Ja,Jc],[JA,Jk,Jd,Je,Ja,Jn],[Ks,Jm,Jf,Jb,Jd,Je,Jc],[Ks,Jf,Jb,Jd,Ja,Jn,Ji],[Ks,Jb,Jd,Jh,Je,Ja,Jc],[Ks,Jk,Jd,Je,Ja,Jc,Jn],[KU,Jb,Jk,Jd,Je,Ja,Jc],[KU,Jb,Jd,Jh,Je,Ja,Jc],[JC,Jm,Jf,Jb,Jd,Je,Jc],[JC,Jm,Jf,Jb,Jd,Jc,Ji],[JC,Jr,Jf,Jb,Jd,Ja,Jc],[JC,Ka,Jf,Jb,Jd,Ja,Jc],[JC,Jf,Jb,Jd,Je,Ja,Jn],[JC,Jf,Jb,Jd,Ja,Jn,Ji],[JC,Jb,Jk,Jd,Je,Ja,Jc],[JC,Jb,Jk,Jd,Ja,Jc,Ji],[JC,Jb,Jd,Jh,Je,Ja,Jc],[JC,Jb,Jd,Jh,Ja,Jc,Ji],[0x0000ffffffff0000,Jf,Jb,Jd,Je,Ja],[QR,Jr,Jk,Jd,Ja,Jc],[JJ,JK,Jf,Jb,Jj,Je,Jc],[JJ,Jb,Jj,Jh,Je,Jc],[J3,Jo,Jb,Jd,Je,Ja,Jc],[J3,Jm,Jb,Jh,Je,Ja,Jc],[J3,Jb,Jj,Jh,Je,Ja,Jc],[J3,Jk,Jd,Je,Ja,Jn],[0x00ffff0000ffff00,Jf,Jb,Jd,Ja,Jc],[0x05000500ff00ff00,Jb,Jd,Jh,Ja,Jc],[J4,Jt,Jb,Je,Ja,Jc],[J4,Jt,Jb,Je,Ja,Jc,Jl],[J4,Jb,Jd,Je,Ja,Jc,Jl],[0x0a0afafa0a0afafa,Jb,Jj,Je,Ja,Jc],[Jo,JK,Jb,Je,Ja,Jc],[Jo,Js,Jk,Je,Ja,Jc],[Jo,Js,Jd,Je,Ja,Jc],[Jo,Jr,Jk,Jd,Je,Ja,Jc],[Jo,Jr,Jd,Je,Ja,Jc],[Jo,Jw,Jd,Je,Ja,Jc],[Jo,Jb,Jk,Jd,Ja,Jc,Ji],[Jo,Jb,Kn,Je,Ja,Jc],[Jo,Jb,Jd,Vt,Je,Ja,Jc],[Jo,Jb,Jd,Je,0xff0eff0eff0eff0e,Ja,Jc],[Jo,Jb,Jd,Je,Ja,Jq,Jc],[Jo,Jb,Jd,Je,Ja,Jc,VM],[Jo,Jb,Jd,Je,Ja,Jc,Ji],[Jo,Jb,Jd,Je,Ja,Jc,Jl],[Jo,Jb,Jd,Ja,Jc,Ji],[Jo,Jb,Je,Ja,Jx,Jc],[Jo,Jk,Jd,Je,Ja,Jc,Jn],[Jo,Jd,Je,Ja,Jc,Jn],[0x0e0e0e0eeeeeeeee,Jb,Jd,Je,Ja,Jc],[KE,Jb,Jd,Je,Ja,Jc],[QU,Jm,Jf,Jb,Jd,Ja,Jc],[JY,Jb,Jj,Jh,Je,Ja,Jc],[JY,Jb,Jd,Jh,Ja,Jc,Ji],[QV,Jb,Jd,Jh,Ja,Jc],[QW,Jb,Jj,Jh,Je,Ja,Jc],[0x0f00fff00f00fff0,Jf,Jb,Jd,Je,Ja,Jc],[0x0f00ffff00000000,Jf,Jb,Jd,Ku,Je,Jc],[0x0f00ffff0f000f00,Jf,Jb,Jd,Je,Ja,Jc],[0x0f0f00000f000000,Jf,Jb,Jd,Ja,Jc,Ji],[Jm,JO,Jf,Jb,Ja,Jc,Ji],[Jm,Js,Jf,Jb,Ja,Jc,Ji],[Jm,Js,Jk,Je,Ja,Jc],[Jm,JL,Jb,Je,Ja,Jc],[Jm,Jr,Jf,Ju,Je,Ja,Jc],[Jm,Jr,Jb,Jh,Je,Ja,Jc],[Jm,Jr,Jk,Jd,Je,Ja,Jc],[Jm,JD,Jf,Jb,Jd,Ja,Ji],[Jm,JD,Jb,Jh,Je,Ja,Jc],[Jm,Jy,Jf,Jd,Je,Ja,Jc],[Jm,Jf,Kb,Jb,Jd,Ja,Jc],[Jm,Jf,Jb,Jj,Jd,Jc,Ji],[Jm,Jf,Jb,JS,Ja,Jc,Ji],[Jm,Jf,Jb,Jd,KN,Ja,Jc],[Jm,Jf,Jb,Jd,J6,Ja,Jc],[Jm,Jf,Jb,Jd,KO,Ja,Jc],[Jm,Jf,Jb,Jd,VD,Ja,Jc],[Jm,Jf,Jb,Jd,Kh,Jc,Ji],[Jm,Jf,Jb,Jd,Ja,Jn,Ji],[Jm,Jf,Jb,Ju,Ja,Jc,Ji],[Jm,Jf,JW,Je,Ja,Jc],[Jm,Jf,Kq,Je,Ja,Jc],[Jm,Jf,Ju,Je,Ja,Jc,Jn],[Jm,Kx,Jb,Je,Ja,Jc],[Jm,JM,Jb,Je,Ja,Jc],[Jm,Jb,Jk,Jd,Ja,Jc,Ji],[Jm,Jb,Vj,Jh,Je,Ja,Jc],[Jm,Jb,Jj,Jh,Je,Jc],[Jm,Jb,Jd,Jh,Ja,Jc,Ji],[Jm,Jb,Qc,Jh,Je,Ja,Jc],[Jm,Jb,Ko,Jh,Je,Jc],[Jm,Jb,QC,Je,Ja,Jc],[Jm,Jb,Jh,Kf,Je,Ja,Jc],[Jm,Jb,Jh,Je,Vz,Ja,Jc],[Jm,Jb,Jh,Je,KC,Ja,Jc],[Jm,Jb,Jh,Je,Ja,Jq,Jc],[Jm,Jb,Jh,Je,Ja,Jc,JV],[Jm,Jb,Jh,Je,Ja,Jc,Jn],[Jm,Jb,Jh,Je,Ja,Jc,Ji],[Jm,Jb,Jh,Je,Ja,Jc,Jl],[Jm,Jb,Jh,Ja,Jc,Ji],[Jm,Jb,Jz,Je,Ja,Jc],[Jm,Jk,Jd,Je,Ja,Jc,Jn],[0x0f0f00000fff0000,Jf,Jb,Jd,Ja,Jc,Ji],[Qq,Jf,Jb,Jd,Je,Ja,Jc],[0x0f0f03030f0f0000,Jf,Jb,Je,Ja,Jc],[KX,Jf,Jb,Jd,Ja,Jc,Ji],[KX,Jb,Jh,Je,Ja,Jc],[KY,Jb,Jh,Je,Ja,Jc],[JK,Jf,Jb,Jd,Je,Ja,JB],[JK,Jb,Jk,Jj,Je,Ja,Jc],[JK,Jb,Jj,JH,Je,Ja,Jc],[JK,Jb,Jj,Jh,Je,Ja,Jc],[QZ,Jf,Jb,Jd,Je,Ja,JB],[J9,Jf,Jb,Jj,Je,Ja,Jc],[J9,Jf,Jb,Jd,Ja,Jc,Ji],[J9,Jf,Jb,Jd,Ja,Jn,Ji],[J9,Jk,Jd,Je,Ja,Jc,Jn],[JO,JD,Jf,Jb,Jd,Ja,Ji],[JO,Jf,Jb,Jj,Je,Ja,Jc],[JO,Jf,Jb,Jj,Ja,Jc,Ji],[JO,Jf,Jb,Kd,Jd,Jc,Ji],[JO,Jf,Jb,JS,Jd,Ja,Jc],[JO,Jf,Jb,Jd,Ja,Jn,Ji],[JO,Jf,Jb,Jd,Kr,Jc,Ji],[JO,Jb,Jk,Jd,Ja,Jc,Ji],[JO,Jb,Jd,Jh,Ja,Jc,Ji],[Jt,Jw,Jf,Jb,Je,Ja,Jc],[Jt,Jy,Jf,Jd,Je,Ja,Jc],[Jt,Jy,Jf,Je,Ja,Jc],[Jt,JZ,Jb,Je,Ja,Jc],[Jt,Jf,JG,Je,Ja,Jc],[Jt,Jf,Jb,Jj,Je,Ja,Jc],[Jt,Jf,Jb,Jj,Je,Jc],[Jt,Jf,Jb,Jj,Je,Jc,Jl],[Jt,Jf,Jb,Jv,Je,Ja,Jc],[Jt,Jf,Jb,Jd,Ja,Jc,Ji],[Jt,Jf,Jb,Je,JF,Jc],[Jt,Jf,Jb,Ja,Jc,Ji],[Jt,Jb,Jk,Je,Ja,Jc],[Jt,Jb,Jh,Je,Ja,Jc],[Jt,Jb,Jh,Je,Ja,Jc,Jl],[0x0f0f0f0f0f0f0c0c,Jf,Jb,Je,Ja,Jc],[0x0f0f0f0ff0f0f0f0,Jf,Jb,Jd,Je,Ja],[KZ,Jf,Jb,Jd,Je,Jc],[KZ,Jf,Jb,Je,Ja,Jc],[K0,Jf,Jb,Jj,Jd,Je,Jc],[K0,Jf,Jb,Jd,Je,Ja,Jc],[K1,Jb,Jj,Jh,Je,Ja,Jc],[0x0f0fffff0c0ccccc,Jf,Jb,Jd,Je,Ja,Jc],[Qr,Jf,Jb,Jd,Je,Ja,Jc],[Qr,Jf,Jb,Jd,Ja,Jc,Ji],[JE,Jf,Jb,Jj,Jd,Je,Jc],[JE,Jf,Jb,Jd,Je,Ja,Jc],[JE,Jf,Jb,Jd,Je,Jc,Jl],[0x0ff00ff00ff00ff0,Jf,Jb,Jd,Ja,Jc],[Q0,Jf,Jb,Jd,Ja,Jc,Ji],[Q1,Jf,Jb,Jd,Je,Ja,Jc],[0x1111111111110000,Jy,Jd,Je,Ja,Jc],[Q2,Jk,Jd,Je,Ja,Jc],[Js,Jf,Jb,Jj,Je,Jq,Jc],[Js,Jf,Jb,Jj,Je,Jc,Jl],[Js,Jf,Jb,Jj,Ja,Jc,Ji],[Js,Ky,Jk,Je,Ja,Jc],[Js,Jk,Jj,Je,Ja,Jc],[Js,Jk,Jd,Je,Ja,Jq,Jc],[Js,Jk,Jd,Je,Ja,Jc,Ji],[Js,Jk,Jd,Je,Ja,Jc,Jl],[Js,Jk,Jd,Ja,Jc,Ji],[Js,Jd,Jz,Je,Ja,Jc],[JL,Jb,Jj,Je,Ja,Jc],[JL,Jb,Jd,Je,Ja,Jq,Jc],[JL,Jb,Jd,Je,Ja,Jc,Ji],[JL,Jb,Jd,Je,Ja,Jc,Jl],[JL,Jb,Jd,Ja,Jc,Ji],[JL,Jd,Ju,Je,Ja,Jc],[Jr,Jf,Jb,Jj,Jd,Jq,Jc],[Jr,Jf,Jj,Ju,Je,Ja,Jc],[Jr,Jf,Jd,Ju,Ja,Jq,Jc],[Jr,Jb,Jj,Jh,Je,Ja,Jc],[Jr,Jb,Jd,Jh,Ja,Jq,Jc],[Jr,Ky,Jk,Jd,Je,Ja,Jc],[Jr,Kz,Jk,Jd,Je,Ja,Jc],[Jr,Jk,Jj,Jd,Je,Ja,Jc],[Jr,Jk,Jd,Je,Ja,Jx,Jc],[Jr,Jk,Jd,Ja,Jq,Jc],[Jr,Jk,Jd,Ja,Jc,Ji],[Jr,Jd,Jz,Je,Ja,Jc],[Q3,Jk,Jd,Je,Ja,Jc],[Jw,JD,Jf,Jd,Ja,Ji],[Jw,Jf,Jd,Vu,Je,Ja,Jc],[Jw,Kz,Jk,Jd,Je,Jc],[Jw,Jk,Jd,Je,JU,Ja,Jc],[Jw,Jk,Jd,Je,Ja,Jq,Jc],[Jw,Jk,Jd,Je,Ja,Jc,JI],[Jw,Jk,Jd,Je,Ja,Jc,Ji],[Jw,Jk,Jd,Je,Ja,Jc,Jl],[Jw,Jk,Jd,Ja,Jc,Ji],[Jw,Jd,Jz,Je,Ja,Jc],[Q4,Jf,Jd,Je,Ja,Jc],[Q4,Jf,Jd,Je,JF,Jc],[Qs,Jk,Jd,Je,Ja,Jc],[Qt,Jk,Jd,Je,Ja,Jc],[JD,Jf,Jb,Jj,Jd,Je,Jl],[JD,Jf,Jb,Jj,Jd,Ja,Ji],[JD,Jf,Jb,JS,Jd,Ja,Ji],[JD,Jf,Jb,Jd,Kh,Ja,Ji],[JD,Jb,Jj,Jh,Je,Ja,Jc],[JD,Jb,Jd,Jh,Je,Ja,Jl],[JD,Jb,Jd,Jh,Ja,Ji],[Q5,Jk,Jd,Je,Ja,Jc],[Ka,Jf,Jd,Ja,Jn,Ji],[Ka,Jk,Jd,Je,Ja,Jc],[Ka,Jk,Jd,Ja,Jc,Ji],[Jy,JZ,Jd,Je,Ja,Jc],[Jy,Jf,Jj,Jd,Je,Ja,Jc],[Jy,Jf,Jj,Jd,Je,Jc,Jl],[Jy,Jf,Jv,Jd,Je,Ja,Jc],[Jy,Jf,Jv,Je,Ja,Jc],[Jy,Jf,Jd,Ja,Jc,Ji],[Jy,Jk,Jd,Je,Ja,Jc],[Jy,Jd,Jh,Je,Ja,Jc],[Jy,Jd,Jh,Je,Ja,Jc,Jl],[0x3333333333333030,Jf,Jd,Je,Ja,Jc],[0x5555050555550000,Jb,Jd,Je,JF,Jc],[Qu,Jb,Jd,Je,Ja,JB],[JZ,Jb,Jj,Jd,Je,Ja,Jc],[JZ,Jb,Jj,Jd,Je,Jc,Jl],[JZ,Jb,Jv,Jd,Je,Ja,Jc],[JZ,Jb,Jv,Je,Ja,Jc],[JZ,Jb,Jd,Ja,Jc,Ji],[Jf,Km,Jb,Jd,Ja,Jc,Ji],[Jf,Kb,Jb,Jj,Jd,Ja,Jc],[Jf,Kb,Jb,Jd,Ja,Jl],[Jf,Q8,Jb,Jd,Je,Ja,Jc],[Jf,0xcccc0c0ccccc0000,Jd,Je,JF,Jc],[Jf,JG,Jj,Jd,Je,Jc,Jl],[Jf,JG,Jv,Je,Ja,Jc],[Jf,Jb,Q9,Jd,Je,Ja,Jc],[Jf,Jb,K3,Jd,Je,Ja,Jc],[Jf,Jb,K3,Jd,Ja,Jc,Ji],[Jf,Jb,KG,Jd,Ja,Jc,Ji],[Jf,Jb,K4,Jj,Je,Ja,Jc],[Jf,Jb,Ve,Jd,Ja,Jc,Ji],[Jf,Jb,Vh,Jj,Jd,Ja,Jc],[Jf,Jb,Kc,Jd,Je,JF,Jc],[Jf,Jb,K5,Jj,Jd,Ja,Jc],[Jf,Jb,0xf000fffff000f000,Jd,Je,Ja,Jc],[Jf,Jb,0xf0f00000f0000000,Jd,Ja,Jc,Ji],[Jf,Jb,Jj,JS,Ja,Jc,Ji],[Jf,Jb,Jj,Jv,Je,Jc,Jl],[Jf,Jb,Jj,Jd,KN,Ja,Jc],[Jf,Jb,Jj,Jd,Kf,Je,Jl],[Jf,Jb,Jj,Jd,Je,Ki,Jc],[Jf,Jb,Jj,Jd,Je,Qi,Jc],[Jf,Jb,Jj,Jd,Je,Kv,Jc],[Jf,Jb,Jj,Jd,Je,JF,Jc],[Jf,Jb,Jj,Jd,Je,Qj,Jc],[Jf,Jb,Jj,Jd,Je,Qk,Jc],[Jf,Jb,Jj,Jd,Je,Ql,Jc],[Jf,Jb,Jj,Jd,Je,Jc,JB],[Jf,Jb,Jj,Jd,Je,Jc,JV],[Jf,Jb,Jj,Jd,Je,JB],[Jf,Jb,Jj,Jd,Je,Jn,Jl],[Jf,Jb,Jj,Jd,J6,Ja,Jc],[Jf,Jb,Jj,Jd,KS,Ja,Jc],[Jf,Jb,Jj,Jd,VA,Ja,Jc],[Jf,Jb,Jj,Jd,KO,Ja,Jc],[Jf,Jb,Jj,Jd,Ja,Jn,Ji],[Jf,Jb,Jj,Jd,Jx,Jc,Ji],[Jf,Jb,Jj,Jd,Jc,Ji,Jl],[Jf,Jb,Jj,JT,Je,Ja,Jc],[Jf,Jb,Jj,Ju,Je,Jq,Jc],[Jf,Jb,Jj,Ju,Je,Jc,Jl],[Jf,Jb,Jj,Ju,Ja,Jc,Ji],[Jf,Jb,Jj,Je,Ja,VG,Jc],[Jf,Jb,Jj,Je,JF,Jc],[Jf,Jb,Vl,Jd,Ja,Jc,Ji],[Jf,Jb,Kd,Jd,Je,Jc],[Jf,Jb,Kd,Jd,Ja,Jc,Ji],[Jf,Jb,Kd,Jd,Jc,Ji],[Jf,Jb,Qz,Jd,Je,Ja,Jc],[Jf,Jb,K8,Jd,Ja,Jc,Ji],[Jf,Jb,0xf0f03030f0f00000,Je,Ja,Jc],[Jf,Jb,K9,Jd,Ja,Jc,Ji],[Jf,Jb,J0,Jd,JT,Ja,Jc],[Jf,Jb,J0,Jd,Ja,Jc,Ji],[Jf,Jb,JP,Jd,Ja,Jc,Ji],[Jf,Jb,JP,Jd,Ja,Jn,Ji],[Jf,Jb,JS,Jd,Ja,Jn,Ji],[Jf,Jb,Jv,Jd,Ja,Jc,Ji],[Jf,Jb,Jv,Ja,Jc,Ji],[Jf,Jb,0xf0f0f0f0f0f0c0c0,Je,Ja,Jc],[Jf,Jb,Jd,JT,Ja,Jc,Ji],[Jf,Jb,Jd,Vo,Je,Ja,Jc],[Jf,Jb,Jd,Qb,Ja,Jc,Ji],[Jf,Jb,Jd,Vp,Je,Ja,Jc],[Jf,Jb,Jd,QA,Je,Ja,Jc],[Jf,Jb,Jd,QA,Ja,Jc,Ji],[Jf,Jb,Jd,Qd,Je,Ja,Jc],[Jf,Jb,Jd,Vr,Ja,Jc,Ji],[Jf,Jb,Jd,Ku,Ja,Jc,Ji],[Jf,Jb,Jd,Ku,Jc,Ji],[Jf,Jb,Jd,QB,Ja,Jc,Ji],[Jf,Jb,Jd,KA,Je,Jq,Jc],[Jf,Jb,Jd,KA,Je,Jc,Jl],[Jf,Jb,Jd,KA,Ja,Jc,Ji],[Jf,Jb,Jd,Vx,Ja,Jc,Ji],[Jf,Jb,Jd,Je,VE,Jc],[Jf,Jb,Jd,Je,Ja,0xffff0f000f000f00,Jc],[Jf,Jb,Jd,Je,Ja,KQ,Jc],[Jf,Jb,Jd,Je,Ja,VG,Jc],[Jf,Jb,Jd,Je,Ja,VP],[Jf,Jb,Jd,Je,0xffff0000ffff3030,Jc],[Jf,Jb,Jd,Je,Kr,Jc],[Jf,Jb,Jd,J6,Ja,Jn],[Jf,Jb,Jd,J1,Ja,Jc,Ji],[Jf,Jb,Jd,QH,Ja,Jc,Ji],[Jf,Jb,Jd,Kg,Ja,Jc,Ji],[Jf,Jb,Jd,Kg,Ja,Jn,Ji],[Jf,Jb,Jd,Qh,Ja,Jc,Ji],[Jf,Jb,Jd,Kh,Ja,Jn,Ji],[Jf,Jb,Jd,Ja,Jx,Jn,Ji],[Jf,Jb,Jd,Ja,Qm,Ji],[Jf,Jb,Jd,Kv,Jc,Ji],[Jf,Jb,Jd,Kr,Jc,Ji],[Jf,0xccccccccccccfcfc,Jd,Je,Ja,Jc],[Jf,JW,Jj,Je,Ja,Jc],[Jf,JW,Jd,Je,Ja,Jc,JI],[Jf,JW,Jd,Ja,Jc,Ji],[Jf,0xccfcfcfcccfcfcfc,Jd,Je,Ja,Jc],[Jf,Jj,Kq,Je,Ja,Jc],[Jf,Jj,Ju,Je,Ja,Jc,Jn],[Jf,Jd,Kq,Je,JU,Ja,Jc],[Jf,Jd,0xfcfcfcfcccccfcfc,Je,Ja,Jc],[Jf,Jd,KB,Je,Ja,Jc],[Jf,Jd,Ju,Je,Ja,Jn,Jl],[Jf,Jd,Ju,Ja,Jn,Ji],[K2,Jb,Jd,Ja,Jc,Ji],[JR,Jb,Jj,Jd,Je,Ja,Jc],[JR,Jb,Jd,Ja,Jc,Ji],[Kx,Jb,Jj,Je,Ja,Jc],[Kx,Jb,Jd,Ja,Jc,Ji],[Kx,JW,Jd,Je,Ja,Jc],[JM,Jb,Jj,Je,Ja,Jc],[JM,Jb,Jd,Je,Ja,Jq,Jc],[JM,Jb,Jd,Je,Ja,Jc,Ji],[JM,Jb,Jd,Je,Ja,Jc,Jl],[JM,Jb,Jd,Ja,Jc,Ji],[Km,Jk,Jd,Je,Ja,Jc],[Q7,Jk,Jd,Je,Ja,Jc],[Kb,Jb,Jd,Jh,Ja,Jc],[JG,Jd,Jh,Je,Ja,Jc,Jl],[Jb,Ky,Jk,Jd,Ja,Jc,Ji],[Jb,0xee0eee0eee0eee0e,Jd,Je,Ja,Jc],[Jb,Kz,Jk,Jd,Ja,Jc,Ji],[Jb,KH,Jd,Je,Ja,Jc],[Jb,0xeeeeeeee0e0e0e0e,Jd,Je,Ja,Jc],[Jb,Vg,Jk,Jd,Ja,Jc,Ji],[Jb,0xeeeeeeeeeeee0000,Jd,Je,Ja,Jc],[Jb,Jk,Jj,Jd,Je,Jq,Jc],[Jb,Jk,Jj,Jd,Je,Jc,Jl],[Jb,Jk,Jj,Jd,Ja,Jc,Ji],[Jb,Jk,K7,Jd,Je,Jc],[Jb,Jk,KI,Je,Ja,Jc],[Jb,Jk,JS,Jd,Ja,Jc,Ji],[Jb,Jk,Jv,Je,Ja,Jc],[Jb,Jk,Jd,Je,QD,Ja],[Jb,Jk,Jd,Je,Ja,JF,Jc],[Jb,Jk,Jd,Je,Ja,JB],[Jb,Jk,Jd,Je,JF,Jc],[Jb,Jk,Jd,J6,Ja,Jc],[Jb,Jk,Jd,KS,Ja,Jc],[Jb,Jk,Jd,VB,Ja,Jc],[Jb,Jk,Jd,QG,Ja,Jc],[Jb,Jk,Jd,Kh,Ja,Jc,Ji],[Jb,Jk,Jd,Ja,Jx,Jc,Ji],[Jb,Jk,Jd,Ja,QI,Jc],[Jb,Jk,KJ,Je,Ja,Jc],[Jb,Kc,Jd,Jh,Ja,Jc,Ji],[Jb,K5,Jd,Jh,Ja,Jc],[Jb,Jj,Jd,JH,Je,Jq,Jc],[Jb,Jj,Jd,JH,Je,Jc,Jl],[Jb,Jj,Jd,JH,Ja,Jc,Ji],[Jb,Jj,Jd,Jh,Je,Jq,Jc],[Jb,Jj,Jd,Jh,Je,Jc,Jl],[Jb,Jj,Jd,Jh,Ja,Jc,Ji],[Jb,Jj,QC,Je,Ja,Jc],[Jb,Jj,Jh,Kf,Je,Ja,Jc],[Jb,Jj,Jh,Je,KC,Ja,Jc],[Jb,Jj,Jh,Je,QF,Ja,Jc],[Jb,Jj,Jh,Je,JU,Ja,Jc],[Jb,Jj,Jh,Je,Ja,Jq,Jc],[Jb,Jj,Jh,Je,Ja,Jc,Jn],[Jb,Jj,Jh,Je,Ja,Jc,Kj],[Jb,Jj,Jh,Je,Ja,Jc,JI],[Jb,Jj,Jh,Je,Ja,Jc,Ji],[Jb,Jj,Jh,Je,Ja,Jc,Jl],[Jb,Jj,Jh,Je,Jq,Jc],[Jb,Jj,Jh,Je,Jc,Jl],[Jb,Jj,Jh,Ja,Jc,Ji],[Jb,Jj,Jz,Je,Ja,Jc],[Jb,Vm,Jh,Je,Ja,Jc],[Jb,K7,Jd,Jh,Je,Jc],[Jb,K8,Jh,Je,Ja,Jc],[Jb,K9,Jh,Je,Ja,Jc],[Jb,Qa,Jh,Je,Ja,Jc],[Jb,JS,Jd,Qf,Ja,Jc,Ji],[Jb,JS,Jd,Jh,Ja,Jc,Ji],[Jb,Jv,Ke,Je,Ja,Jc],[Jb,Jv,Ke,Je,Ja,Jc,Jl],[Jb,Jv,Jh,Je,Ja,Jc],[Jb,Jv,Jh,Je,Ja,Jc,Jl],[Jb,Jd,Ku,Jh,Je,Jc],[Jb,Jd,0xf5f5f5f5f5f5f0f0,Je,Ja,Jc],[Jb,Jd,Vv,Jh,Ja,Jc,Ji],[Jb,Jd,Vw,Ja,Jc,Ji],[Jb,Jd,Ko,Jh,Je,Jq,Jc],[Jb,Jd,Ko,Jh,Je,Jc,Jl],[Jb,Jd,Ko,Jh,Ja,Jc,Ji],[Jb,Jd,JH,Je,QF,Ja,Jc],[Jb,Jd,JH,Je,Ja,Jq,Jc],[Jb,Jd,JH,Je,Ja,Jc,Kj],[Jb,Jd,JH,Je,Ja,Jc,Ji],[Jb,Jd,JH,Je,Ja,Jc,Jl],[Jb,Jd,JH,Ja,Jc,Ji],[Jb,Jd,Kp,Je,Ja,Jc],[Jb,Jd,0xfafafafafa00fa00,Jh,Ja,Jc,Ji],[Jb,Jd,Qf,Ja,Jc,Ji],[Jb,Jd,JQ,Je,Ja,Jc],[Jb,Jd,JQ,Je,Ja,Jc,Jl],[Jb,Jd,Ke,Je,Ja,Jc,Jl],[Jb,Jd,Jh,J5,Ja,Jc,Ji],[Jb,Jd,Jh,KN,Ja,Jc],[Jb,Jd,Jh,Kf,Je,Ja,Jl],[Jb,Jd,Jh,Je,QD,Ja],[Jb,Jd,Jh,Je,Ja,Ki,Jc],[Jb,Jd,Jh,Je,Ja,Qi,Jc],[Jb,Jd,Jh,Je,Ja,Kv,Jc],[Jb,Jd,Jh,Je,Ja,JF,Jc],[Jb,Jd,Jh,Je,Ja,Qj,Jc],[Jb,Jd,Jh,Je,Ja,Qk,Jc],[Jb,Jd,Jh,Je,Ja,Ql,Jc],[Jb,Jd,Jh,Je,Ja,Jc,Qm],[Jb,Jd,Jh,Je,Ja,Jc,VJ],[Jb,Jd,Jh,Je,Ja,Jc,VK],[Jb,Jd,Jh,Je,Ja,Jc,VL],[Jb,Jd,Jh,Je,Ja,Jc,JB],[Jb,Jd,Jh,Je,Ja,Jc,VN],[Jb,Jd,Jh,Je,Ja,Jc,JV],[Jb,Jd,Jh,Je,Ja,Jc,VQ],[Jb,Jd,Jh,Je,Ja,Jc,Kj],[Jb,Jd,Jh,Je,Ja,Jc,0xfffffffffa00fa00],[Jb,Jd,Jh,Je,Ja,Jc,VR],[Jb,Jd,Jh,Je,Ja,Jc,VS],[Jb,Jd,Jh,Je,Ja,JB],[Jb,Jd,Jh,Je,Ja,Jn,Jl],[Jb,Jd,Jh,Je,Kv,Jc],[Jb,Jd,Jh,Je,JF,Jc],[Jb,Jd,Jh,J6,Ja,Jc],[Jb,Jd,Jh,KS,Ja,Jc],[Jb,Jd,Jh,KO,Ja,Jc],[Jb,Jd,Jh,QG,Ja,Jc],[Jb,Jd,Jh,0xfffafffaff00ff00,Ja,Jc],[Jb,Jd,Jh,Kh,Ja,Jc,Ji],[Jb,Jd,Jh,Ja,Jx,Jc,Ji],[Jb,Jd,Jh,Ja,QI,Jc],[Jb,Jd,Jh,Ja,Jc,JI,Ji],[Jb,Jd,Jh,Ja,Jc,Ji,Jl],[Jb,Jd,Jh,Ja,Jn,Ji],[Jb,Jd,Jz,Je,Ja,Jq,Jc],[Jb,Jd,Jz,Je,Ja,Jc,Ji],[Jb,Jd,Jz,Je,Ja,Jc,Jl],[Jb,Jd,Jz,Ja,Jc,Ji],[Jb,Qb,Jh,Je,Ja,Jc],[Jb,Vq,Jh,Je,Ja,Jc],[JW,Jk,Jd,Je,Ja,Jc],[JW,0xeeeefefeeeeefefe,Jd,Je,Ja,Jc],[JW,Jd,Jh,Je,Ja,Jc],[0xccccfefeccccfefe,Jd,Jh,Je,Ja,Jc],[Qx,Jk,Jd,Je,Ja,Jc],[KF,Jk,Jd,Je,Ja,Jc],[KF,0xeefeeefeeefeeefe,Jd,Je,Ja,Jc],[KF,Jd,Jh,Je,Ja,Jc],[0xccfeccfeccfeccfe,Jd,Jh,Je,Ja,Jc],[Va,Jk,Jd,Je,Ja,Jc],[Vb,Jk,Jd,Je,Ja,Jc],[Qy,Jk,Jd,Je,Ja,Jc],[KG,Jk,Jd,Je,Ja,Jc],[Vd,Jk,Jd,Je,Ja,Jc],[K4,Jk,Jd,Je,Ja,Jc],[Ky,Jk,Jd,Je,Ja,Jc,Jn],[Kz,Jk,Jd,Je,Ja,Jc,Jn],[Vf,Jk,Jd,Je,Ja,Jn],[Jk,Jj,Jd,Je,Ja,Jc,Jn],[Jk,JP,Jd,Je,Ja,Jc],[Jk,JP,Jd,Je,Ja,Jc,Jn],[Jk,Jd,Kq,Je,Ja,Jc],[Jk,Jd,Je,Kg,Ja,Jc],[Jk,Jd,Je,Kg,Ja,Jc,Jn],[Jk,Jd,Je,Ja,VI,Jc],[Jk,Jd,Je,Ja,Jx,Jc,Jn],[Jk,Jd,Je,Ja,Jc,VO],[Jk,Jd,Je,Ja,Jc,QJ],[Jk,Jd,Je,Ja,Jc,KR],[Jk,Jd,Je,Ja,Jn,Ji],[Jk,Jd,Je,Ja,Jn,Jl],[Jk,Jd,Ja,Jc,Jn,Ji],[Jk,Jd,Ja,Jn,Ji],[Jd,Jh,Kq,Je,Ja,Jc],[Jd,Jh,0xfefefefecccccccc,Je,Ja,Jc],[Jd,Kq,0xfefefefeeeeeeeee,Je,Ja,Jc],[Jd,Jz,Je,Ja,Jc,Jn]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 378) (nx := stop_x_5) (decHints stop_P 2723 [0x02eb1df4b205063f,0xeb3b424b12020501,0xdfda0df20c20f10c,0x8c3c26ce4f3c1ca0,0x21512d7c3eb3c1d3,0xfb7c2caa0df1211d,0xb18c31940f312dfc,0xb05f4d92f3d9cfcf,0xf12f35b3b101f31e,0xdf12374f15b231a9,0x5b15b1215b15b730,0x3b20fb3f111f6ac1,0x50f3ad5b25b4d01f,0x5b3a9f5b74f730df,0xd00f5fb1730df11f,0x0df0dab125d144f5,0xc6d60f31fab1abd4,0xfdc80f12accd12cb,0x1f52f42f62f2ddb1,0xeb50fa0f9d2c3f1b,0x931dfb0f8d2ec05f,0xddc0dfb0fdc128d1,0x2fa0f7d8da0f0b4d,0x0fb0f52fc3fddfc0,0x2c0f124dec9c90f7,0xd3f1b12931df12f1,0xbd41f372f215e2f3,0x21f32edd0f3d4feb,0xdd0f22f32323241f,0x2f25f82f31eb232e,0x51761ff3f35f61fb,0xfdcb2f31f3d0df12,0x70f04ffb1fb9baf3,0xb245f1771f5b1c2f,0x0f231a71f60f39f3,0x81fbd323132d2f9e,0x391f2355f245f3b1,0xa1f123b13123d0df,0x5f8b68f215f1b0df,0xb0dff8f00f1b88f8,0x9fe3f8b24f5aeb14,0x8b27b0df92f98f30,0x78f41f3b8fa8fe4f,0x8b68fc1fa1fe1feb,0x75fea0dfeb65f00f,0xf91f61fd1f81f95f,0x5fd0ffda2f51f3d2,0xdf1b1d1ff2fc1f2a,0xf1614f11bf4f1db0,0x7c0dfeb0df1b13e1,0x0df68f3a1f24a0df,0xdf3c8f1b1511b14d,0xdf2edfd3ebd8fac0,0xdfd30c0df231bfb0,0x1b13b514fc1fc5fe,0x0dfd1f954f2a0df1,0x1f1bb5f2325b322a,0x21229f5b925b40fa,0x213c00f1b44f2329,0x9fa36cb1f1bdc0df,0xf23211b19f2123b3,0x1261731af4f30d0d,0xa0df42f15f3b173b,0x2378f1a5f1b12524,0x5231a11d78f1bc5f,0x1235f80f25f3b1a9,0xf2f32fb2f12121ab,0xff3f232bc1265f12,0x8f3b7c65fcd54f71,0xdd119f3ea0dffc1f,0xf5da8f1cf0b5c75f,0x0df0b0dfa5f85f24,0x4ff2f10f24f88f7b,0xf82f4b0dff0fdd30,0xfb101f0c95fb8f98,0xcc91dfc91df5fb13,0x31ae8f1fc0df90ff,0xf0a1dfac91df109f,0xc0df7d0b0df57d0d,0xdf62f1b0df31b3f6,0x44f88f0b85f617c0,0x0fdb0df7b0dfb5f1,0xdfa8ff0f160d0dfc,0x1fb0a1df16d3feb0,0x6a1534f72fc8fb8f,0x6c0dfc5fada0f24f,0x2f54f44fb5f0d0df,0x5f98f75f3e0f55fc,0x3de8fd4fd8fec2d9,0xa5f1ab1a1bd9c0df,0x1ab1fb1fb1ac5f8d,0xf6da6b754fb0ff2f,0xd5f361329f124d0d,0x5f0cd5f0b01c0db0,0x269d0df18b9d0dfd,0xdf2144b751df7bf1,0xffcf03f1871dfa71,0x4b03f0c1df148b1d,0xf4b1c6f0321df4b0,0x59f2c69f49ff5fe5,0x5f0551df1264feaf,0x1e0df906c3c964fe,0xf761df173b106f3c,0xf06f49f64f421516,0x6f12571df9b17c59,0xb2d11c5030df69f1,0xf4b1df12a1df10f9,0xb9306f16ff5ffb1d,0x3d41c4db9c4e0df0,0xe0df13a1df10f9b1,0xc4fdb08f1b02faf4,0xf4b410b11b0991df,0x79f1ab801df1011d,0xd031df131df0bfac,0xc0cfe81df8cf58b4,0x9f1212c1df2101f1,0x189f0426f89f05b7,0xf8e0df8b041226f0,0xb246f5b250f36f50,0xb99f1be0dfce0df5,0x9f46f21be0df56f5,0x45bce0df56f215b9,0x91df9cfad8e0df10,0xf0b41df2a0ad36f7,0xb0bc81df4cf0030d,0xf02f76f10d2af5dd,0x6f11b6b10481df10,0xf6f0df5c40b15027,0xfc9f4f1f86f27f21,0x3bd4f1f86f140b22,0xaf0af43903ea1df0,0x40ab2b102b141411,0x1050df231fbf0df0,0xf96fab4af01a6fab,0xbdf0dfabcf0df1e5,0x4b811dfab501df04,0x1df03af1260fd9f1,0x30df10101d11dfb0,0x6701dfab901df145,0x1df0cf0df3050df0,0xf414530df1b49f00,0xf13fdf0df0d5a01d,0xfe91df43ab40101d,0x40dfcd4059ff9fd6,0x0d701dfa01df10de,0xc11df5afd9fbf0df,0xf601df169fb6fe9f,0x6f6af096f4abaf0d,0xf211df4db1df1bcb,0x6af611df530df13a,0xf411df511df01f5f,0xdc11df5af13f9f0d,0x104b79fd6fab76f6,0x21df021df04b5414,0xa7f421df32f7af42,0xdb0b1d91df4a1df0,0xfb21df8b5b15b8b0,0x621df0dc8af0b48a,0x6f1b212e6fe6f70f,0xafc21df231df9afe,0xf84fc21df1921df9,0xdf131df031dff21d,0x7f431df2331df231,0x030aaff6faafbaf0,0xfb21df030aaf94f3,0xdb0f6f07f8af2180,0xf84fdd84f40b81df,0xf40b52f421df331d,0x8fdbf0f3090fe21d,0xaf94fc3f43b81df0,0xf1c8e0dfa0f89f0b,0x10fec40b921df08c,0xafbaf621dff6f84f,0x431df4e0dfe21df9,0xe6f45c4a0ff0f36f,0xdf12b0ff6f494f0b,0x10134107f094fcb1,0x0b1df091bd3f6404,0xbff81dfd71df4a4f,0xdf091b2b9f0bb7ff,0xf0df0caf3b21ba31,0xdf12b51df321caf9,0xf218b17f661df861,0xf0df17f771df971d,0x1df3a3daf6cf7cfa,0x2e31dfc9fe31dff3,0xf47b347b35c2427b,0x31df7b86f41f041d,0xf13ed47bf1f3d0fe,0x37b34041df1b241d,0xf24232041df6f0df,0x01c72f241df404da,0xaf01d4f27ff31df4,0x1dffaf441df3e4fe,0xe3f8b82f01c77f09,0xbf2151f841df4e3f,0xdf641dfa41df92f0,0xf1b41df014a2f741,0xf102050512b2261d,0x37f4d61df1bfc61d,0x107b2bf2e61df61f,0x337fb2f2bf1bf4b0,0xf14137415401bf41,0xfa1df1261f3f4037,0x8af2bfbf0df1b1df,0xf3bf00b10104a547,0x4a43bf4bf04f251d,0xdf9b19bc2f404bf1,0x651df10a621df251,0x47f5bf23f05bf6bf,0xf47f6bf23f2cf5bf,0x23f021df1052ab6b,0x47f296f0b651df52,0x1b64f651df4cf0df,0x46f2df0df1252121,0x47fe6f23faab1010,0x7ebf143b17242121,0x4bcc0ca1dfa518f0,0x17f61df171fdaf01,0x14b10a07d9fda1df,0x1df1021017531319,0x31d51df38bfbbf00,0xdf03cf071df191df,0xb18bf171df8bfd51,0x129afd51df3b19bf,0x21be0df1b1212142,0xf17212172101df10,0xe51df313ce0df2e9,0xabf31d2fe31df9bf,0x9f3b02a913061df2,0x9bf01921dfe51dff,0x0f1361dff31dfabf,0x61dfb9f1b237b1be,0x7b86f5c1b21e0df4,0x1f1f32f1f330f81f,0xf1b12f61df3b1213,0x1b171df2bbf1071d,0x67f3417b4ebf3bbf,0xdf18f2091f641df4,0xdffa1dfda1dfaca1,0x313177f31b1df0b1,0xf87fe71df315bfbf,0xb97f0cf31fd4741d,0x31a7f3a481df1cfe,0x4cfc7f3cf2cf4b7f,0xb1f4b81df00f8b40,0xdf0461dfc81df0b0,0xd81dfbcf00f8ba31,0x81df31e81df31cbf,0xf191df31091df31f,0xfeafdbf2d7f3b128,0xbfb4f5ceb041dfe7,0xdbff7fd1fcbf5cf5,0x1df3134d71dfa4f3,0x771dfe2fc30df079,0xe2fb51df661df6cf,0x13120991df31418b,0x1df9b3b9b1df123b,0x39b3bbb1df123bab,0x61023a91df2b91df,0x9d9dcb1dfc4f08f3,0x5d91df79cf05f8cf,0x7f1b1312a0df43b7,0xffb1df31beb1df05,0x20b21c1df00b761d,0xb2c1df137b101b20,0x3ecffe0df2dcf323,0x32a1df48f38f66f2,0x971df531b4a1df4c,0x1390109861df7cf3,0xdbf33f303010933b,0xb10cbf43f1030cbf,0xaafdbf1430df53f3,0x121515c5a316b57f,0xc61df03a91313902,0x1dfd61df25fe61df,0xf40d61df140ba4c6,0x0b21dfe61dfa3135,0xf04501df04b0274b,0xb1520205445ff61d,0x71dfc21df071df1a,0x1255f471df4067f1,0xcf12020640d2b1df,0xf44b1df0b551df4a,0x201b0b5aa0df571d,0x41b4b1b45b1df124,0xf37fb4f651df1bf2,0x8f2bf1265f45cfbc,0x1df031010f7f7af2,0xa0df871df8b1df75,0x1dff11dfbb1df12c,0x1020b4c0201b0b60,0x60ba4f7b40af1014,0x7b1af41414202020,0x1df2c1df12121a4f,0x4ccf124741245b80,0x48f1238f120120b7,0xcf4b7bf41020bb6f,0xa6da0dfa71df7b4f,0xea0df7b1cdbfbf41,0x3084f375f434310f,0xfafdb97f0c7ffc30,0x4b0dfd81dfd7f33f,0xfe51df024fdb01c0,0x3bfb4f098f5c0b0b,0xa8fdb441df36bfdb,0xd81df4bf5cf9d0df,0xf841df39bf67f8bf,0xf97f86ff71dfa41d,0x7f0db95fb8f85fe7,0xf3d51dfd7f251dff,0xffcdbd5fe7f02f84,0x1df5c33f23f00b24,0xff2ff7f0b4f5c432,0x991dfa0ba1010b5c,0xf030eb0df60b010b,0x7f061dffb0dfa91d,0x0300c0dff1f0b7b8,0x0b41cabfc8fb91df,0xdf4d91df50d8ff1f,0xfe8f41c4db513f41,0xb01fbf8f0e21df10,0x0bac1dfa309f10b7,0x1dfe71df3150a1df,0x1df34f1a1df0baf2,0xb27ff71df361df47,0x10b7b087f19c0df2,0xf6031df0cf3ac0df,0xf1401cf103b97f20,0x0b7f140a7f40481d,0xb403cf1402cf10b4,0xa1df2a1df40c7f10,0x1544f610b4cf1653,0xf01dc0dfa34b81df,0x015fc0df0b301519,0x3f44f6b9fc81df0b,0x54a1dfa7f4d81df4,0x1df61f91dfb7f414,0xd1f81df45131dfe8,0xb10b231df191df10,0x9b103b02f431df10,0xdf241dfb91dfe7f1,0x19b153f9b120f1a1,0x147ffbbafd7f9b0d,0x1043fa0a19b40b4f,0x19b54f6a1df405cf,0xf7f9b0d19b53f19b,0x5b0b1015c4f0af6f,0x6f01fb0b101c6f01,0xdf15b010b103b01c,0x3b0a20b20a20b011,0x501c1df250410b10,0xa42af120b20a20b2,0xa4713d0dffa1df42,0x073f10b1df4a4710,0xf24b1acf4122b1df,0x01233f221df14bcc,0x1df211df04bcf28f,0xd0df9b1df2020541,0x1df1511df530df14,0x4b010105d11df0ab,0x0207029fdcf25050,0xaf0a0101021ecf72,0x51b24af14b2448f6,0x3fa039f2811df102,0xf43f799f25272721,0x72cc2006fbcf24d6,0xcf129b1df125af10,0xdf3af53f12b1df2d,0xb25b1df03facfc11,0x1df07f16f48f28f9,0xcf17fbb1dfcaf2ab,0x10b76b56f38f26fe,0x0a0d11df1010b10b,0x3f1a094f33f173f1,1327013]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 722 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[61680,Jf,Jb,Jd,Je,Ja,Jc],[252641280,Jf,Jb,Jd,Je,Ja,Jc],[QK,Jf,Jb,Jd,Je,Ja,Jc],[QL,Jf,Jb,Jd,Je,Ja,Jc],[QN,Jb,Jk,Jd,Je,Ja,Jc],[4042260480,Jf,Jb,Jd,Je,Ja,Jc],[J7,Jg,Jf,Jb,Jd,Ja,Jc],[J7,JK,Jf,Jb,Jd,Je,Ja],[J7,Jf,Jb,Jd,Je,Ja,JI],[J7,Jf,Jb,Jd,Ja,Jc,Ji],[J7,K2,Jb,Jd,Je,Ja,Jc],[J7,Jb,Jk,Jd,Je,Ja,Jc],[J7,Jb,Jd,Jh,Je,Ja,Jc],[4210752250,Jb,Jd,Jh,Je,Ja,Jc],[4244438268,Jf,Jb,Jd,Je,Ja,Jc],[Jg,JN,Jf,Jb,Jd,Ja,Jc],[Jg,Jp,Jf,Jb,Jd,Je,Ja,Jc],[Jg,Jp,Jf,Jb,Jd,Ja,Jc],[Jg,JA,Jf,Jb,Jd,Je,Ja],[Jg,JA,Jf,Jb,Jd,Ja],[Jg,Kl,Jf,Jb,Jd,Ja,Jc],[Jg,JJ,Jf,Jb,Jd,Ja,Jc],[Jg,Jm,Jf,Jb,Jd,Je,Ja,Jc],[Jg,Jm,Jf,Jb,Jd,Ja,Jc],[Jg,Js,Jf,Jb,Jd,Ja,Jc],[Jg,Jw,Jf,Jb,Jd,Ja,Jc],[Jg,Jf,Jb,Jj,Jd,Je,Ja,Jc],[Jg,Jf,Jb,Jj,Jd,Ja,Jc],[Jg,Jf,Jb,J0,Jd,Ja,Jc],[Jg,Jf,Jb,Jd,JT,Ja,Jc],[Jg,Jf,Jb,Jd,Ju,Ja,Jc],[Jg,Jf,Jb,Jd,Je,Ja,Jx,Jc],[Jg,Jf,Jb,Jd,Je,Ja,Jl],[Jg,Jf,Jb,Jd,JU,Ja,Jc],[Jg,Jf,Jb,Jd,J1,Ja,Jc],[Jg,Jf,Jb,Jd,Ja,Ki,Jc],[Jg,Jf,Jb,Jd,Ja,KD,Jc],[Jg,Jf,Jb,Jd,Ja,Jx,Jc],[Jg,Jf,Jb,Jd,Ja,Jq,Jc],[Jg,Jf,Jb,Jd,Ja,Jc,Jn],[Jg,Jf,Jb,Jd,Ja,Jc,JI],[Jg,Jf,Jb,Jd,Ja,Jc,Ji],[Jg,Jf,Jb,Jd,Ja,Jc,Jl],[Jg,Jf,Jb,Jd,Ja,Ji],[Jg,Jf,Jb,Jd,Ja,Jl],[Jg,JR,Jb,Jd,Ja,Jc],[Jg,Jb,Jk,Jd,Ja,Jc],[Jg,Jb,Jd,Jh,Je,Ja,Jc],[Jg,Jb,Jd,Jh,Ja,Jc],[QO,Jf,Jb,Jd,Je,Ja,Jc],[JN,Jp,Jf,Jb,Jd,Je,Jc],[JN,JA,Jf,Jb,Jd,Je,Ja],[JN,Jf,Jb,Jj,Jd,Je,Jc],[JN,Jf,Jb,Jd,Je,Ja,Jl],[JN,Jf,Jb,Jd,Ja,Jc,Ji],[JN,Jb,Jk,Jd,Je,Ja,Jc],[JN,Jb,Jd,Jh,Je,Ja,Jc],[4294954188,Jf,Jb,Jd,Je,Ja,Jc],[4294963440,Jf,Jb,Jd,Je,Ja,Jc],[KT,Jf,Jb,Jd,Je,Ja,Jc],[0x0000303000003030,Jf,Jb,Jd,Je,Ja,Jc],[Kw,Jb,Jk,Jd,Je,Ja,Jc],[Jp,JJ,Jf,Jb,Jd,Je,Jc],[Jp,JY,Jf,Jb,Jd,Je,Ja,Jc],[Jp,Jm,Jf,Jb,Jd,Je,Jc],[Jp,Jm,Jf,Jb,Je,Ja,Jc],[Jp,Jr,Jf,Jb,Jd,Je,Ja,Jc],[Jp,Jf,0xcccc0c0ccccc0c0c,Jd,Je,Ja,Jc],[Jp,Jf,Jb,Jj,Je,Ja,Jc],[Jp,Jf,Jb,Jd,Je,Ja,Jc,Jn],[Jp,Jf,Jb,Jd,Je,Ja,Jc,JI],[Jp,Jf,Jb,Jd,Je,Jx,Jc],[Jp,Jf,Jb,Jd,Je,Jq,Jc],[Jp,Jf,Jb,Jd,Je,Jc,Jl],[Jp,Jf,Jb,Jd,Ja,Jc,Ji],[Jp,Jf,JW,Jd,Je,Ja,Jc],[Jp,Kx,Jb,Jd,Je,Ja,Jc],[Jp,Jb,Jk,Jd,Je,Ja,Jc],[Jp,Jb,Jd,Jh,Je,Ja,Jc],[0x0000f0f0f0f0f0f0,Jf,Jb,Jd,Je,Ja,Jc],[Kk,Jb,Jd,Jh,Je,Ja,Jc],[QQ,Jf,Jb,Jd,Je,Ja,Jc],[J2,JJ,Jf,Jb,Jd,Ja,Jc],[J2,Jm,Jf,Jb,Jd,Je,Ja,Jc],[J2,Jf,Jb,Jj,Jd,Je,Ja,Jc],[J2,Jf,Jb,Jd,Ja,Jc,Ji],[J2,Jb,Jd,Jh,Je,Ja,Jc],[Qo,Jf,Jb,Jd,Ja,Jc],[Qp,Jf,Jb,Jd,Je,Ja,Jc],[JA,JY,Jf,Jb,Jd,Je,Ja,Jc],[JA,Jm,Jf,Jb,Jd,Je,Ja,Jc],[JA,Jf,Jb,Kc,Jd,Je,Ja,Jc],[JA,Jf,Jb,Jj,Jd,Je,Ja,Jc],[JA,Jf,Jb,Jd,Je,Ja,Jn],[JA,Jb,Jk,Jd,Je,Ja,Jc],[JA,Jb,Jd,Jh,Je,Ja,Jc],[Ks,Jf,Jb,Jd,Je,Ja,Jc],[Ks,Jf,Jb,Jd,Je,Ja,Jc,Jn],[KU,Jf,Jb,Jd,Je,Ja,Jc],[KU,Jf,Jb,Jd,Je,Ja,Jc,JI],[JC,Jf,Jb,Jd,Je,Ja,Jc],[JC,Jf,Jb,Jd,Ja,Jc,Ji],[QR,Jb,Jk,Jd,Je,Ja,Jc],[Kl,JY,Jf,Jb,Jd,Ja,Jc],[Kl,JK,Jf,Jb,Jd,Je,Ja,Jc],[Kl,Jb,Jk,Jd,Je,Ja,Jc],[Kl,Jb,Jd,Jh,Je,Ja,Jc],[0x00f000f0f0f0f0f0,Jf,Jb,Jd,Je,Ja,Jc],[0x00f0f0f000f0f0f0,Jf,Jb,Jd,Je,Ja,Jc],[0x00fa00fa00fa00fa,Jb,Jd,Jh,Je,Ja,Jc],[JJ,JK,Jf,Jb,Jd,Je,Ja,Jc],[JJ,Jf,Jb,Jj,Jd,Je,Jc],[JJ,Jb,Jk,Jd,Je,Ja,Jc],[JJ,Jb,Jd,Jh,Je,Ja,Jc],[0x00ff0000ffff0000,Jf,Jb,Jd,Je,Ja,Jc],[J3,Jm,Jf,Jb,Jd,Je,Ja,Jc],[J3,Jf,Jb,Jj,Jd,Je,Ja,Jc],[J3,Jf,Jb,Jd,Je,Ja,Jn],[J3,Jb,Jk,Jd,Je,Ja,Jc],[J3,Jb,Jd,Jh,Je,Ja,Jc],[0x0303000003030000,Jf,Jb,Jd,Je,Ja,Jc],[Jo,Jb,Jk,Jd,Je,Ja,Jc],[Jo,Jb,Jd,Je,Ja,Jc],[JY,Jf,Jb,Jj,Jd,Je,Ja,Jc],[JY,Jf,Jb,Kn,Jd,Je,Ja,Jc],[JY,Jf,Jb,Jd,Je,KP,Ja,Jc],[JY,Jf,Jb,Jd,Ja,Jc,Ji],[JY,Jb,Jd,Jh,Je,Ja,Jc],[QV,Jf,Jb,Jd,Ja,Jc],[QW,Jf,Jb,Jj,Jd,Je,Ja,Jc],[Jm,JK,Jf,Jb,Je,Ja,Jc],[Jm,Js,Jf,Jb,Je,Ja,Jc],[Jm,Jr,Jf,Jb,Jd,Je,Ja,Jc],[Jm,JD,Jf,Jb,Jd,Je,Ja,Jc],[Jm,Jf,Jb,Vj,Jd,Je,Ja,Jc],[Jm,Jf,Jb,Jj,Jd,Je,Jc],[Jm,Jf,Jb,Kn,Je,Ja,Jc],[Jm,Jf,Jb,Jd,Qc,Je,Ja,Jc],[Jm,Jf,Jb,Jd,Kf,Je,Ja,Jc],[Jm,Jf,Jb,Jd,Je,Vz,Ja,Jc],[Jm,Jf,Jb,Jd,Je,KC,Ja,Jc],[Jm,Jf,Jb,Jd,Je,Ja,Jq,Jc],[Jm,Jf,Jb,Jd,Je,Ja,Jc,JV],[Jm,Jf,Jb,Jd,Je,Ja,Jc,Jn],[Jm,Jf,Jb,Jd,Je,Ja,Jc,Ji],[Jm,Jf,Jb,Jd,Je,Ja,Jc,Jl],[Jm,Jf,Jb,Jd,Ja,Jc,Ji],[Jm,Jf,Jb,Ju,Je,Ja,Jc],[Jm,Jf,Jb,Je,Ja,Jx,Jc],[Jm,Jb,Jk,Jd,Je,Ja,Jc],[Jm,Jb,Jd,Jh,Je,Ja,Jc],[Jm,Jb,Jh,Je,Ja,Jc],[0x0f0f0000ffff0000,Jf,Jb,Jd,Je,Ja,Jc],[KX,Jf,Jb,Jd,Je,Ja,Jc],[KY,Jf,Jb,Jd,Je,Ja,Jc],[JK,Jf,Jb,Kc,Jd,Je,Ja,Jc],[JK,Jf,Jb,Jj,Jd,Je,Ja,Jc],[JK,Jf,Jb,Jj,Je,Ja,Jc],[JK,Jf,Jb,Jd,J5,Je,Ja,Jc],[JK,Jb,Jk,Jd,Je,Ja,Jc],[JK,Jb,Jd,Jh,Je,Ja,Jc],[J9,Jf,Jb,Jd,Je,Ja,Jc],[J9,Jf,Jb,Jd,Je,Ja,Jc,Jn],[JO,Jf,Jb,Jd,Je,Ja,Jc],[JO,Jf,Jb,Jd,Ja,Jc,Ji],[Jt,Jf,Jb,Jd,Je,Ja,Jc],[Jt,Jf,Jb,Jd,Je,Ja,Jc,Jl],[Jt,Jf,Jb,Je,Ja,Jc],[Jt,Jf,Jb,Je,Ja,Jc,Jl],[K1,Jf,Jb,Jj,Jd,Je,Ja,Jc],[Q0,Jf,Jb,Jd,Je,Ja,Jc],[Q2,Jf,Jb,Jd,Je,Ja,Jc],[Js,Jf,Jb,Jj,Je,Ja,Jc],[Js,Jf,Jb,Jd,Je,Ja,Jq,Jc],[Js,Jf,Jb,Jd,Je,Ja,Jc,Ji],[Js,Jf,Jb,Jd,Je,Ja,Jc,Jl],[Js,Jf,Jb,Jd,Ja,Jc,Ji],[Js,Jf,Jd,Ju,Je,Ja,Jc],[Js,JM,Jb,Jd,Je,Ja,Jc],[Js,Jb,Jd,Jh,Je,Ja,Jc],[Js,Jk,Jd,Je,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 722) (nx := stop_x_6) (decHints stop_P 2332 [0xa62df0502b0523df,0x41b0201b03283f27,0x2dfd52df020502b2,0x2c3b0201b0c01b85,0x12b4b2451b2b010b,0x01b020502b243c12,0x6c2d8f32125c5f1b,0x0847b0acf408281b,0x62df32126672df1b,0x1b02051b821b1d21,0x982df402b0c071b0,0x0df020201b0b4021,0xb6c1d10b04056093,0x020502b10b10b160,0xc32d220f32321b04,0x5a0a01df32211df7,0xd4d350f298c3527a,0x73dc0df13529f393,0x5bac9c01f12f3fc3,0x5b95b9cd5b9695b8,0xf5b31fb30df32f89,0x30df20f8bd321f22,0x135b15b15bbc60fb,0xf7639f524211f35d,0x9295dc2db0df3219,0xf2834f25e2fb8f25,0xbc81df298c70f542,0x82f2eced81b25047,0xc62fb0ff0fd3f52f,0x1fc7d3212f0f02fe,0x41f8c3f9c0df2a0f,0xd90fc0f72fd0ff0f,0x7d0df1711f8d9c37,0xf73be0f1f4f31215,0x1f95f171d2f90f71,0x73ba1f18ac0df12c,0xdf2bb772df91f173,0x5a122df332df0d32,0x15f70f35f81b2f5f,0x14fea0df2fc54f9d,0x5f05f78fe1faa0df,0xf89f59ffc03f10f1,0x371f65f121264f69,0xfb5f22a0df1f0f7d,0x5f4a0df7d325f8c2,0xdf142df75d7c55f4,0xdf1e0df5242df142,0xd0dffc0df706f8e0,0x62fe1f12e4f314f0,0xf142df721f1b0df2,0x0df516f942df142d,0xf2b0faa0df7b9f4e,0x22fa8f3252f3da0d,0x5f2171715c9f3b17,0x0b7bf2f13a5fc0f6,0x0f36f26202923503,0x6f2029699d1b24c2,0x73235923eb0df754,0xf14f75be0df062df,0x13d05f52fb3f7c0d,0xc0df8bd34f2fb0df,0x0df793537bdc8f20,0xd4fca0df378f73ce,0x75f3733b1783644f,0x96c0df323d0dfe3f,0x0f325f13299f3e5f,0xdf335f2356f2023f,0x6f0dfa6b2651f0b0,0xf23e8f192f85f23b,0x2f8f8212821bfe0d,0xdf942df2872df623,0x82566f2062df3242,0x209f828a2f288f82,0x8f2700f220fa9f23,0xf98f4b0df32345f6,0xf774f578738f3f61,0x4d0df20f6d6ec915,0x0df44f31b0dfa8f2,0x9f20f34f262c8f0c,0xf3d2ff2f2b1f76f4,0x55f4a0dffdd1f291,0xb2f7b0df24f8dac3,0xb9f5872df7fc804f,0x21d3f4d3d0df54f7,0x756b731f14d0df21,0xf1d5f6f0dfa1fe0f,0xf40f9d0dfdd80fc9,0x9f21241f12fe5f03,0xc2dfa2b504a60f14,0xc46faaba608d2dfe,0xf66f42f56fedf5fd,0xf06f16facd36f174,0xfbe0dfce0df26fb9,0x1fb1fb620df74f66,0x69f51fb1fb81fc9f,0x172fd0f01f99f64f,0xfa9fad79f6cfe0df,0x25215262b2bc2d76,0x090926461b86f203,0x1c08b08030baf301,0x827cf1f39f0df04b,0xbaf0df2323234b20,0x202c4b71b32f1f31,0x1020201b0b920df0,0xdf0b0920df0560b0,0x3036012daf0df9f0,0xf0df236534230360,0x3502b363bf0df23c,0xdf42bbb43194b93f,0xdf412152092dfe92,0x404001df96f4bdf0,0x01df03450140fd9f,0x4a5a8bf8c9701df5,0x9f0601df94b1df03,0x4b771df35b1df9ce,0xf0323b12303471df,0x93f0c40df2bf9fa6,0x2df0972df390394b,0x2df1023b139035b6,0xb801df901df2afa5,0x0450b52dfc62df47,0x9fb6f9b01df598b3,0xfc6f30af831c394f,0xa72df39ac394801d,0x310f36b3d62df136,0xf011df1af98762df,0xb72df939e9f3901d,0x39039b62df07093f,0x9972df02bb72df05,0x402b07003df03903,0xa6f03120520882df,0x1df04101df04b2af,0x203df0af12f1afb0,0xd2df0560bb0bb02b,0x01f011dfb6f0b01f,0x0b8080520502bc6f,0x0bbb0b58f303df2b,0xaf0b2b10e2df0b56,0x1dfad611df411df3,0x94b7093f3502b051,0xdf1b02daf0390403,0xba42df4af28f0811,0x32dfb42df713f6a8,0xf2df4a073d6f4c2e,0x1e2df56a8b2df05e,0x765d6f04af13f5a1,0x50135af807c11df5,0xdf3246afd11df360,0xdf5b221df3565e51,0xafd61dfe61df3db1,0x5b31560b12df11f7,0xf12dfc22df3f42df,0x2df25d321df3b11c,0xb1cc3b421df121f5,0xf210417403df10b5,0xcc1cc1cc1271792d,0x0f15b021df421df1,0x6b2df01ff2df4106,0xf15d2df51fe2df61,0xd17af321df31920d,0x6fcc390401310bcc,0x1df9af0138af913e,0xf921df3904013262,0xf3960401320324aa,0x1df84f6331df131d,0xf3216d36b21df3f2,0xf231df6932df052d,0xe21df63031df431d,0x42bbb6d632c21df3,0xdf5024af6f2424b1,0x243b11b0241b6fb1,0xdf402b07503df095,0xf0202050b2045682,0x012e2df0452b703d,0x2080752b0dc6050b,0x0120e62df70b52b0,0xa0b10b803df2b659,0xc1df0a62b0b50ba6,0x0507f0952191df11,0x22df822df4b030df,0x670f8b07f0594f0a,0x592df2704ba03df7,0x0b02702050b392df,0x2df1be2df3e2df06,0x0342f60594f0b07d,0x31df02f011b30625,0x10222df10f011b1a,0x23b17f11b6bcaf3b,0x14c16b4c417b03df,0x15931df17f121210,0x109d2df1620df104,0xa840df1a31dfcaf6,0x4b5242b150df3b10,0xf4b641df441df412,0xb42b4b2b42b42b5b,0xf150df80f0bf14b2,0xf2bf4bab1bf42b73,0xf741dffaf73fb41d,0x51df040406bf841d,0xaf404a41df101df2,0xbff41dfab037fabe,0x21df3bf0931dfdd4,0x0327bf5a0322df90,0x15603952df564a5a,0xf152df4c862df352,0x2df54707523f252d,0xdf51c2df0de2dfad,0x76523f47bf5414e2,0x51df5a08b80747f5,0xb03434243430f40b,0xabf261df40871df4,0xfbbf661dfa21290f,0xdbff61df3212461d,0x71df02761df861df,0x77f04b922df8b05a,0x71df07b0207d57f4,0xf3d71df423571dff,0x11b2c3f751df071d,0x7170cf8b50f0f87f,0x2df1cfa42df8b97f,0x0f407b4481df1092,0xa7f4cfc42df1012a,0x05258af0ebf40a4f,0xdf0ec40b7fd42df2,0x7b42cff42df1cb21,0x7f321202f8d40cbf,0xe42df29bf12110f5,0x7f3cffbf02f971df,0x357f761dfebfabf6,0x1df061dfc61dfe9f,0xb74becf0fc21df17,0x7f3a4f461dfc7f04,0x47d03df03450c0f6,0x661df261df412052,0xf971df4c7f04cf4b,0x4040415e2df05641,0xb45d0ffbf40477f0,0x4bb77fa71df0cf0b,0x1dfc7fd71df481df,0x61dfa7f0bbf97f36,0xafe71df0b40b40b8,0x87f4af1cf0b40b43,0xa31df72fed3cfb7f,0x20524803207af2cf,0xfe81df4f81df04b1,0x091df412104546e3,0x0912df56251f6342,0x12dfd22dfb52df31,0xdf34b4f310422dfa,0xd7f832df732df612,0x10b9560907f34e7f,0x171892df247e03df,0xf82df0692df492df,0xf643bd7feaf41414,0xd2df10a2df510f2d,0xb4f47b2df0ee2dfb,0x740df41210305241,0x192f791df24f7f21,0x454646cf3b991df0,0x121a32df04e52df3,0x212a2f624b91df24,0xdf962df30a1df9bf,0xf12c32dfb32dfd91,0xf2a1df1a1df6e91d,0xdfc91dfa91dff91d,0x30fa2f6e91df2061,0x2104a30df45242b4,0xf421b430f0b1df41,0xfca1df323438cfc4,0x30f1b1df01c27f61,0x2f18f39cf4a1df7b,0xf341b24f31df30fb,0xf30f328cfc4fda1d,0xf234c3a1df92fa1d,0x9cf041df3f3fea1d,0x6a1df230f283f18f,0x22df32304f7cf08f,0x8b1df3101c812dfe,0xc1df7012150c2f0b,0x10ccf3b4a0502b00,0xfcf4b3070c72df0b,0x72dfecf71f38fdcf,0x2df40dcf33f4213d,0xdf7ac1df421525e7,0xecf12b43f4213f72,0x91216082df1d2f40,0x53f1712df21512df,0x0b417aabf38f6b3b,0xb063f3b0a45163f0,0xb51063f410a73f43,0xccf05a7630df63f2,0xf7b0ca13df1c03df,0x10afaf441df63f48,0x4261dffcf0404014,0x53fac1df7033f710,4366212623]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[JL,Jb,Jd,Je,Ja,Jc],[Jr,Jf,Jb,Jj,Jd,Je,Ja,Jc],[Jr,Jf,Jb,Jd,Je,Ja,Jx,Jc],[Jr,Jf,Jb,Jd,Ja,Jq,Jc],[Jr,Jf,Jb,Jd,Ja,Jc,Ji],[Jr,Jf,Jd,Ju,Je,Ja,Jc],[Jr,Jb,Jd,Jh,Je,Ja,Jc],[Jr,Jk,Jd,Je,Ja,Jc],[Q3,Jf,Jb,Jd,Je,Ja,Jc],[Jw,JD,Jf,Jd,Je,Ja,Jc],[Jw,Jf,Jb,Jd,Je,JU,Ja,Jc],[Jw,Jf,Jb,Jd,Je,Ja,Jq,Jc],[Jw,Jf,Jb,Jd,Je,Ja,Jc,JI],[Jw,Jf,Jb,Jd,Je,Ja,Jc,Ji],[Jw,Jf,Jb,Jd,Je,Ja,Jc,Jl],[Jw,Jf,Jb,Jd,Ja,Jc,Ji],[Jw,Jf,Jd,Ju,Je,Ja,Jc],[Jw,Jf,Jd,Je,Ja,KD,Jc],[Jw,Jb,Jd,Jh,Je,Ja,Jc],[Jw,Jk,Jd,Je,Ja,Jc],[Qs,Jf,Jb,Jd,Je,Ja,Jc],[Qt,Jf,Jb,Jd,Je,Ja,Jc],[JD,Jf,Jb,Jj,Jd,Je,Ja,Jc],[JD,Jf,Jb,Jd,Je,Ja,Ji],[JD,Jf,Jb,Jd,Je,Ja,Jl],[JD,Jf,Jb,Jd,Ja,Ji],[JD,Jb,Jd,Jh,Je,Ja,Jc],[Q5,Jf,Jb,Jd,Je,Ja,Jc],[Ka,Jf,Jb,Jd,Je,Ja,Jc],[Ka,Jf,Jb,Jd,Ja,Jc,Ji],[Jy,Jf,Jb,Jd,Je,Ja,Jc],[Jy,Jf,Jd,Je,Ja,Jc],[Jy,Jf,Jd,Je,Ja,Jc,Jl],[JZ,Jb,Jd,Je,Ja,Jc],[JZ,Jb,Jd,Je,Ja,Jc,Jl],[Jf,0xc0c0c0c0f0f0f0f0,Jb,Jd,Je,Ja,Jc],[Jf,Km,Jb,Jd,Je,Ja,Jc],[Jf,Q7,Jb,Jd,Je,Ja,Jc],[Jf,Kb,Jb,Jd,Ja,Jc],[Jf,0xcccc0000ffff0000,Jb,Jd,Je,Ja,Jc],[Jf,JG,Jd,Je,Ja,Jc,Jl],[Jf,Jb,0xccccccccfcfcfcfc,Jd,Je,Ja,Jc],[Jf,Jb,0xccccccccffffcccc,Jd,Je,Ja,Jc],[Jf,Jb,JW,Jd,Je,Ja,Jc],[Jf,Jb,Qx,Jd,Je,Ja,Jc],[Jf,Jb,KF,Jd,Je,Ja,Jc],[Jf,Jb,Va,Jd,Je,Ja,Jc],[Jf,Jb,Vb,Jd,Je,Ja,Jc],[Jf,Jb,Qy,Jd,Je,Ja,Jc],[Jf,Jb,KG,Jd,Je,Ja,Jc],[Jf,Jb,Vd,Jd,Je,Ja,Jc],[Jf,Jb,K4,Jd,Je,Ja,Jc],[Jf,Jb,Kc,Jd,JU,Ja,Jc],[Jf,Jb,Kc,Jd,Ja,Jc,Ji],[Jf,Jb,0xf000f000f0f0f0f0,Jd,Je,Ja,Jc],[Jf,Jb,K5,Jd,Ja,Jc],[Jf,Jb,Vi,Jd,Je,Ja,Jc],[Jf,Jb,Jj,Kn,Je,Ja,Jc],[Jf,Jb,Jj,Jd,Kf,Je,Ja,Jc],[Jf,Jb,Jj,Jd,Je,KC,Ja,Jc],[Jf,Jb,Jj,Jd,Je,QF,Ja,Jc],[Jf,Jb,Jj,Jd,Je,JU,Ja,Jc],[Jf,Jb,Jj,Jd,Je,Ja,Jq,Jc],[Jf,Jb,Jj,Jd,Je,Ja,Jc,Jn],[Jf,Jb,Jj,Jd,Je,Ja,Jc,Kj],[Jf,Jb,Jj,Jd,Je,Ja,Jc,JI],[Jf,Jb,Jj,Jd,Je,Ja,Jc,Ji],[Jf,Jb,Jj,Jd,Je,Ja,Jc,Jl],[Jf,Jb,Jj,Jd,Je,Jx,Jc],[Jf,Jb,Jj,Jd,Je,Jq,Jc],[Jf,Jb,Jj,Jd,Je,Jc,Jl],[Jf,Jb,Jj,Jd,Ja,Jc,Ji],[Jf,Jb,Jj,Ju,Je,Ja,Jc],[Jf,Jb,Jj,Je,Ja,Jx,Jc],[Jf,Jb,Vm,Jd,Je,Ja,Jc],[Jf,Jb,K7,Jd,Je,Ja,Jc],[Jf,Jb,K7,Jd,Je,Jc],[Jf,Jb,K8,Jd,Je,Ja,Jc],[Jf,Jb,K9,Jd,Je,Ja,Jc],[Jf,Jb,Qa,Jd,Je,Ja,Jc],[Jf,Jb,Kn,Jd,Je,JU,Ja,Jc],[Jf,Jb,Kn,Jd,Je,Ja,JI],[Jf,Jb,0xf0f0f0f00000f0f0,Jd,Je,Ja,Jc],[Jf,Jb,J0,Jd,Je,Ja,Jc],[Jf,Jb,JP,Jd,Je,Ja,Jc],[Jf,Jb,JP,Jd,Je,Ja,Jc,Jn],[Jf,Jb,JS,Jd,Je,Ja,Jc],[Jf,Jb,JS,Jd,Ja,Jc,Ji],[Jf,Jb,Jv,Jd,Je,Ja,Jc],[Jf,Jb,Jv,Jd,Je,Ja,Jc,Jl],[Jf,Jb,Jv,Je,Ja,Jc],[Jf,Jb,Jv,Je,Ja,Jc,Jl],[Jf,Jb,Jd,JT,Je,Ja,Jc],[Jf,Jb,Jd,0xf0f0f0f0fffff0f0,Je,Ja,Jc],[Jf,Jb,Jd,Qb,Je,Ja,Jc],[Jf,Jb,Jd,Vq,Je,Ja,Jc],[Jf,Jb,Jd,Ku,Je,Ja,Jc],[Jf,Jb,Jd,Ku,Je,Jc],[Jf,Jb,Jd,Vs,Je,Ja,Jc],[Jf,Jb,Jd,0xf0fff0fff0f0f0f0,Je,Ja,Jc],[Jf,Jb,Jd,0xf3f0f3f0f3f0f3f0,Je,Ja,Jc],[Jf,Jb,Jd,QB,Je,Ja,Jc],[Jf,Jb,Jd,Vu,Je,Ja,Jc],[Jf,Jb,Jd,KA,Je,Ja,Jc],[Jf,Jb,Jd,0xfcfcccccfcfccccc,Je,Ja,Jc],[Jf,Jb,Jd,Kq,Je,Ja,Jc],[Jf,Jb,Jd,Ju,Je,Ja,Jq,Jc],[Jf,Jb,Jd,Ju,Je,Ja,Jc,Ji],[Jf,Jb,Jd,Ju,Je,Ja,Jc,Jl],[Jf,Jb,Jd,Ju,Ja,Jc,Ji],[Jf,Jb,Jd,J5,Ja,Jq,Jc],[Jf,Jb,Jd,J5,Ja,Jc,Ji],[Jf,Jb,Jd,KN,Ja,Jc],[Jf,Jb,Jd,0xff000000ffff0000,Je,Ja,Jc],[Jf,Jb,Jd,Kf,Je,Ja,Jl],[Jf,Jb,Jd,Je,QD,Ja],[Jf,Jb,Jd,Je,QE,Ja,Jc],[Jf,Jb,Jd,Je,VC,Ja,Jc],[Jf,Jb,Jd,Je,0xfff0f0f0fff0f0f0,Ja,Jc],[Jf,Jb,Jd,Je,0xfff0fff0f0f0f0f0,Ja,Jc],[Jf,Jb,Jd,Je,JU,KP,Ja,Jc],[Jf,Jb,Jd,Je,KP,Ja,Jl],[Jf,Jb,Jd,Je,J1,Ja,Jc],[Jf,Jb,Jd,Je,QH,Ja,Jc],[Jf,Jb,Jd,Je,Kg,Ja,Jc],[Jf,Jb,Jd,Je,Kg,Ja,Jc,Jn],[Jf,Jb,Jd,Je,Qh,Ja,Jc],[Jf,Jb,Jd,Je,Qh,Ja,Jc,JI],[Jf,Jb,Jd,Je,Kh,Ja,Jc],[Jf,Jb,Jd,Je,Ja,0xffff0000fffff0f0,Jc],[Jf,Jb,Jd,Je,Ja,Ki,Jc],[Jf,Jb,Jd,Je,Ja,VF,Jc],[Jf,Jb,Jd,Je,Ja,Qi,Jc],[Jf,Jb,Jd,Je,Ja,Kv,Jc],[Jf,Jb,Jd,Je,Ja,JF,Jc],[Jf,Jb,Jd,Je,Ja,0xffff3030ffff3030,Jc],[Jf,Jb,Jd,Je,Ja,Qj,Jc],[Jf,Jb,Jd,Je,Ja,Qk,Jc],[Jf,Jb,Jd,Je,Ja,VI,Jc],[Jf,Jb,Jd,Je,Ja,KD,Jc,JI],[Jf,Jb,Jd,Je,Ja,0xfffff000fffff000,Jc],[Jf,Jb,Jd,Je,Ja,0xfffff0f0f0f0f0f0,Jc],[Jf,Jb,Jd,Je,Ja,0xfffff0f0ffff0000,Jc],[Jf,Jb,Jd,Je,Ja,Jx,Jc,Jn],[Jf,Jb,Jd,Je,Ja,0xfffffcfcfffffcfc,Jc],[Jf,Jb,Jd,Je,Ja,Ql,Jc],[Jf,Jb,Jd,Je,Ja,Jc,Qm],[Jf,Jb,Jd,Je,Ja,Jc,VK],[Jf,Jb,Jd,Je,Ja,Jc,VL],[Jf,Jb,Jd,Je,Ja,Jc,JB],[Jf,Jb,Jd,Je,Ja,Jc,VN],[Jf,Jb,Jd,Je,Ja,Jc,JV],[Jf,Jb,Jd,Je,Ja,Jc,VO],[Jf,Jb,Jd,Je,Ja,Jc,QJ],[Jf,Jb,Jd,Je,Ja,Jc,KR],[Jf,Jb,Jd,Je,Ja,Jc,VQ],[Jf,Jb,Jd,Je,Ja,Jc,Kj],[Jf,Jb,Jd,Je,Ja,Jc,0xfffffffffcfcfcfc],[Jf,Jb,Jd,Je,Ja,Jc,VS],[Jf,Jb,Jd,Je,Ja,Jc,0xffffffffffffcccc],[Jf,Jb,Jd,Je,Ja,Jc,0xfffffffffffff0f0],[Jf,Jb,Jd,Je,Ja,JB],[Jf,Jb,Jd,Je,Ja,Jn,Ji],[Jf,Jb,Jd,Je,Ja,Jn,Jl]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 722) (nx := stop_x_6) (decHints stop_P 1945 [0x03d1df2b52b523df,0x04361dfec1df0404,0xdf0d1dfa0fc1dfa1,0x12101d1df181f2d1,0xdf3b1bd1df522df0,0x34d1df55d1df27d1,0xfdd1df2525cd1df2,0x4d1df76d1df58d1d,0xdf12523121212f9f,0xb10610184f23bed1,0xd1dfa050dffd1df3,0xfa0416d1df461df5,0xdf5fd1dffb10cd2d,0x5bb518d1dfbbf7d1,0xfb13df903df282df,0xf641dffd1df19d1d,0xdf1ad1dff6f5741d,0x6fcd1dfbd1df5df0,0xfdd1df5121661dfa,0xe1df42317121ed1d,0x192e1df123a3f170,0xfe02df211e1df3a3,0x2df215e1df704e1d,0x2df2152106e1df21,0x1dfcc0a0a7e1df31,0x1f3a1df010310b8e,0xf212b02df352df19,0x916b3b9e1df1412d,0xb793f0716b1e1df1,0xa030b71ae1df00b3,0x1510b10ae1df2b14,0xf17a5182dfccf0bb,0xf4bae1df102cc13d,0x196f3e1df4ba841d,0xf716e1df074e1df0,0x9e1df7e1df705e1d,0x3b0a4108e1df1a1f,0xdf17041010bde1df,0x22df32121923bee1,0xdf310622dfc02dff,0x2fe1df0f1df123f1,0xf232372a2e30dfa7,0xf37234f1df28d02d,0x30df6b786b82fe1d,0x1df1e1df6b5f1dfe,0xdf21f1df761df30f,0x2dfa04132f1dfa91,0x2b0bdd2df382df1f,0x1861df3f1dfa73f1,0xf423a44f1df5f1df,0xdf103a6b04126f1d,0x231212172a23b8f1,0x1df123b9f1df176b,0x12412b25e21df27f,0x123b1a3f002df103,0x1212c1dfa3f13212,0xb21b102dfa3f2312,0xdf2912cbf3bf1df1,0x3f202df72368fff1,0xf1dfcf1dfaf1df3a,0xd27cf4a1dfef1dfd,0xdf1b21b2c2df2b3f,0xa02df291217b3602,0xdf22b2527f32300f,0xdf802df3702dfaf1,0xb3b1f6a1df27b902,0xdf2b0b202050b2b0,0x0b250df182df0250,0xb02df0b12052093f,0x2076282df052bc1f,0xc02df76382df5720,0xb73603d02df8dbf3,0x2b2b40df482df234,0x12df203012dfa3f2,0x0512b13d1f08f241,0x3df1360a03b320a2,0x010a093f2b193f00,0x03cc3b403df1010a,0x062b16503df130a4,0x250903df4b107192,0xa03df4b2508c52df,0x423bb03df1017010,0x12152c03df41301b,0xd03df3bf4f512df4,0x30a414e03df3b0a0,0x2fb1df4014612df1,0x27f92df64c2df54c,0x2b0b4c41b0c1df95,0xf870a2df571b0606,0x06062b0b0843a12d,0xa2df05c0e2f60212,0xf31303083ff62df7,0x0722dffc11b28a2d,0xb7179a2df61022df,0x8b50aa2df68c2df8,0x9c2df8bfba2df47b,0x1213df028fca2df3,0x101072df2da2df3b,0xdf032dff7f09b1df,0x0ea2df1bac2dfb22,0xdf47b1c02a0df301,0x0b2df5bc2df43fa2,0xbb91df0ab1df2052,0x1b2df1ccc2df15f8,0xdb1dfbf1df0602df,0xb4b1df4a0dfc4f03,0xc82df0425f132df8,0xf4a2df1a2df030df,0xdf8bdcf432df2b2d,0x35f8b34bcf8b34d1,0xa2df1cd82dfbf0df,0x702df3b2df5a2df2,0x1dfb22dfecf532df,0x1df3cf1df012dffe,0x9cf4e12dfeb1dfcb,0xf9d232df022df8cf,0x10fe82df08b55f45,0xf6a2dfdc2df3a2df,0x38f632df12124b2d,0x2f57f30f1df032df,0xfbb1df2c12df1210,0x1dfd12df57f3132d,0x5ffc8bf1f232dfc9,0xdf5d1df5b2df04b1,0x632df4b432df3072,0xb05b1df3532df65f,0x0526b2df0150b2b0,0x0df80303200b0898,0x10107b2dff82df04,0x052b0b7840403030,0x32df53512058b2df,0x29b2df0150b2b4be,0xb0b075f042df3205,0xf6321206ab2df062,0x1b52172df57b0b0d,0x72df0532b30acf40,0x2df052b0b7352072,0x2df2050120502b37,0xf2b0b313df00b524,0x052080f40df0f40d,0x3df85f342df20212,0xb0442df14123b141,0xf6206120506062b0,0xd2dfbb2df192df88,0xf542df1212cb2df0,0x1b81dfc12df91f1d,0x1dfd12df6e91df12,0xb0b088fe91df62c6,0x52083ffb2df083f2,0xf642df3201b20120,0x0b0c2df3d2df4b0d,0xf411cdf1df0802df,0xdf83f24f18f3e12d,0x1b24c020db2df292,0xf2398f742df29320,0x2df902df283feb2d,0x18f3e12dfef1df11,0x4752b437b0df230f,0xdf120305452332df,0xf2df438420345942,0x5b42df121030535e,0x5080305253ff2df4,0xdf1b0152df512150,0x1b05071c2df57221,0x5252dfd51df1b054,0x01b4b8f612054204,0x20840df0230241b3,0xe1df95f352df4205,0xb50b2b0b4b230282,0x2df0452df1215200,0x0512b1552dfa5f65,0x30df513df10a0a01,0xa010a0830df2b108,0xf106d1df3af2df10,0xf1203452df40432d,0x2012510a16b5bf2d,0x1472df2b43cf2dfa,0x1203552df40532df,0xb16b16df2df3bf2f,0x632df216b572df16,0x2752df13652df67f,0x9764d2df7daf30a1,0x2df75d2df5731b25,0xc6030898d61df9f1,0x0f3022df236d2df4,0x207d2df392df6932,0xb0df60603680864b,0x1eb0df606090121d,0x5230254205954212,0xf5af39030f11df21,0x60062df5053050ba,0xdf1b2520300b4b29,0x13df4b2121d8f162,0x2df25056020300b6,0x13df0201070e8f26,0x0b4b2cc362dfa237,0x21f8f462df252030,0x092109f960602321,0x22df738d2df73903,0xf4c3603035943031,0x4303222df4c39d2d,0x3322df73ad2df736,0xbd2df492df354304,0x1df3137301342b35,0x3034832df422dfbe,0xdf23947043930f34,0x594203522df25cd2,0x3f2322b353dd2df2,0x94f32df203622dfa,0x104b813df13d81df,0x4b435030120101a0,0x39083f0308080401,0x041030662df913df,0x3722df23ed2df23a,0x2021bfd2df259420,0x231e2df23762df21,0x262e2df230625323,0x2df232095261201b,0x01df822df22b263e,0x4f263420191df205,0x54e2df2120920253,0xf232026252421427,0x22df22b1b51b5e2d,0xf230f24034601df9,0x212a13df41209c0d,0x51b212123bb13df1,0x2b151bc13df1216b,0x20ac0df2421a3f21,0x2521205256e2df23,0x2021b7e2df232026,0x40120b5f21283f20,0x942025ae2df23102,0x10a3f12b153a9625,0x35432b1df24842df,0x63230f302df4722b,0x0502dfbe2df592df,0x2701dfa22df06206,0xa92034f811df65cf,0x5272724ca1bd13df,0xfe13df21b5f21df2,0x22df2472df1bce2d,0x000072cc20801dfb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Jf,Jb,Jd,Je,Kv,Jc],[Jf,Jb,Jd,Je,JF,Jc],[Jf,Jb,Jd,J6,Ja,Jc],[Jf,Jb,Jd,KS,Ja,Jc],[Jf,Jb,Jd,KO,Ja,Jc],[Jf,Jb,Jd,QG,Ja,Jc],[Jf,Jb,Jd,Kh,Ja,Jc,Ji],[Jf,Jb,Jd,Ja,KD,Jc,Ji],[Jf,Jb,Jd,Ja,Jx,Jc,Ji],[Jf,Jb,Jd,Ja,QI,Jc],[Jf,Jb,Jd,Ja,Jc,Jn,Ji],[Jf,Jb,Jd,Ja,Jc,JI,Ji],[Jf,Jb,Jd,Ja,Jc,Ji,Jl],[Jf,Jb,Jd,Ja,Jn,Ji],[Jf,JW,Jd,Je,Ja,Jc],[Jf,KF,Jd,Je,Ja,Jc],[Jf,Jd,Kq,Je,Ja,Jc],[Jf,Jd,Ju,Je,Ja,Jc,Jn],[K2,Jb,Jd,Je,Ja,Jc],[JR,Jb,Jd,Je,Ja,Jc],[Kx,Jb,Jd,Je,Ja,Jc],[Q6,Jb,Jd,Je,Ja,Jc],[JM,Jb,Jd,Je,Ja,Jc],[Jb,Ky,Jk,Jd,Je,Ja,Jc],[Jb,Kz,Jk,Jd,Je,Ja,Jc],[Jb,Vf,Jk,Jd,Je,Ja,Jc],[Jb,Jk,Jj,Jd,Je,Ja,Jc],[Jb,Jk,Kn,Jd,Je,Ja,Jc],[Jb,Jk,Jd,Je,JU,Ja,Jc],[Jb,Jk,Jd,Je,KP,Ja,Jc],[Jb,Jk,Jd,Je,Ja,Jx,Jc],[Jb,Jk,Jd,Je,Ja,Jq,Jc],[Jb,Jk,Jd,Je,Ja,Jc,JI],[Jb,Jk,Jd,Je,Ja,Jc,Ji],[Jb,Jk,Jd,Je,Ja,Jc,Jl],[Jb,Jk,Jd,Ja,Jc,Ji],[Jb,Kc,Jd,Jh,Je,Ja,Jc],[Jb,Jj,Jd,JH,Je,Ja,Jc],[Jb,Jj,Jd,Jh,Je,Ja,Jc],[Jb,Jj,Jh,Je,Ja,Jc],[Jb,Kn,Jd,Jh,Je,Ja,Jc],[Jb,Jd,Vv,Jh,Je,Ja,Jc],[Jb,Jd,Vw,Je,Ja,Jc],[Jb,Jd,Ko,Jh,Je,Ja,Jc],[Jb,Jd,JH,Je,Ja,Jc],[Jb,Jd,0xfafafafa00000000,Jh,Je,Ja,Jc],[Jb,Jd,QC,Je,Ja,Jc],[Jb,Jd,Jh,Ju,Je,Ja,Jc],[Jb,Jd,Jh,J5,Je,Ja,Jc],[Jb,Jd,Jh,Kf,Je,Ja,Jc],[Jb,Jd,Jh,Je,KC,Ja,Jc],[Jb,Jd,Jh,Je,JU,Ja,Jc],[Jb,Jd,Jh,Je,KP,Ja,Jc],[Jb,Jd,Jh,Je,Ja,KD,Jc],[Jb,Jd,Jh,Je,Ja,Jx,Jc],[Jb,Jd,Jh,Je,Ja,Jq,Jc],[Jb,Jd,Jh,Je,Ja,Jc,Jn],[Jb,Jd,Jh,Je,Ja,Jc,JI],[Jb,Jd,Jh,Je,Ja,Jc,Ji],[Jb,Jd,Jh,Je,Ja,Jc,Jl],[Jb,Jd,Jh,Ja,Jc,Ji],[Jb,Jd,Ju,Jz,Je,Ja,Jc],[Jb,Jd,Jz,Je,Ja,Jc],[Jk,Jd,Je,Ja,Jc,Jn]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 722) (nx := stop_x_6) (decHints stop_P 1206 [0x2df7de2df57523df,0xf3862df531b34332,0xdfee2df692dfa30d,0xdf13f02df4194402,0xf422df49912dfce1,0xf6898da1df43832d,0x1321212fe2df792d,0x1df9c22df68f52df,0x0f2df892df6868e6,0xb89843d22df61324,0x9f22df66b1f2df66,0xdfa92df6898f61df,0x92df8980613202f2,0xf562df1924f2df6b,0x1df9bf9c12df2f1d,0xf16b3109f9232117,0x92df793e81df042d,0x3662df1325f2df3c,0xdf69393902f132df,0x186860206f2dfd92,0xf1216b86b3bf13df,0x262df12791df342d,0x28212821b7f2df23,0xf3638f2df23462df,0x2dfff1df26b2a02d,0x1df742df642df323,0x0df220f29ea1dfca,0xdf340df023df6b34,0x1df6b8572df6b9f2,0x01df662df032df7f,0x2df6cf2442dfebf9,0x21df362dff91df54,0x3f76b031df562df6,0x010a0203df103df9,0x2df471dfb62df0a9,0xc0dfad62df9191c6,0x920703df603df63d,0x30df12119f612061,0x72df0323df123df8,0x0a8571dff62df0a1,0xdf2423df3b180301,0x572df1a810a4f072,0x202b52b0b1472df7,0xf672df21b201201b,0x7b772df752b121c5,0x21872df5121a01df,0xf972df0a902b52b1,0xa72df919107b771d,0x612062bbb2b329fa,0x040402b52b92139f,0xdfa104871dfc72df,0xf082dfe72dfa0d72,0x502b10f72df17d0d,0xf03df9d1df48f00b,0x582df4012052073f,0xfad1df4b0b507d5f,0xb121520013df3e1d,0x9d0df782df42b4b2,0x24113df14142bbb1,0x4b1414a4b71992df,0x3dfbd1dffcfccf07,0xdf0651df4b2b4b21,0xdfd7f012052045b2,0xd82df03fe82dfc82,0xdf12b10107513df1,0x1a92df2a41df0551,0x1df0e1df27410107,0x101d11df2025244e,0x2df1204b107813df,0xd1df0310121715d9,0x1df913dfde1df47c,0x312e5fc92df04025,0xf25e1dfdd1df33f7,0xf12437faf2dfee1d,0x2527420b01dfc82d,0xf26f1df476e1df24,0xf6b5921df202d30d,0xf7e1dfed1df2ac1d,0x2df8f1df4c2bd13d,0x072712412f41dfbf,0x3131df2017672742,0x27e13df8e1df43f2,0xf243bfcf2df002df,0x0afd82df2b21b82d,0x9ffa1df24292df20,0x9e1df53f6b601204,0xf9f1df023dff13df,0x4bf0bfdf2df1582d,0xf12a82dfd9f782df,0x71df1afc92dfe82d,0x211a1df2192df129,0x46a7231df6b92df1,0xf92df060b16e2df0,0xc2df0a8c2df0bb05,0x2df1a2dfe7f0bb1a,0x56058f2a2df59f3a,0xfba2df0bb17e2df0,0x2dfb4ffa2df77f7b,0xc5a2df69f6a2df4a,0x9a2dfec1df5b2df5,0x3f1dfda2df07d1df,0xaa2df058f241df0b,0xf0bd20df77fb51df,0xb5c0b5c8b1dfea2d,0x2dfca2df05c0b5c0,0x2df8a2df94f13f2b,0xcaf64ff5f4b2df0b,0xf9f0df3b2df1b2df,0x20df02b123df321d,0xb1047f512f2df61f,0x518e2df0b10b2b10,0x2df511b052b3c2df,0xdf0b50bb2b11b14c,0x2b0b19e2df056e71,0xf79f7c2df0b5c2df,0x07b0a07b052b6c2d,0xbc2dfa09c2dfa2b1,0x10cc2df189fdc2df,0x13f2df60b2b223df,0x052b10b10be31df5,0x8f71df7a2df0a07b,0xb1413d1df480302b,0xf050ba10a640df03,0x045a4d2df051ae2d,0xf1320df87f8a2df1,0x052b6d2df160ed2d,0x101a697f9a2dffb1,0x046f6ba2df4541fb,0xdf160b186f416af4,0x1130dfc11df156f2,0xaf81df9b2df01010,0xdf040bd20df04141,0xdfaf2df10499f5f2,0x2df31608d1df6fc1,0xfb6f2b2dfca2df4a,0x091df64ab2df601c,0x60a60b411df5c2df,0xdf2b1cf0df61556f,0x10a7fda2df1b1423,0x01ce2dfa9f2df1a4,0xf2df41fa2df4e6fa,0xf0aaf40645fe0df7,0x60a169b0d1dfbf2d,0xf0b2df23ff92df61,0x160b163c2df460b7,0x4f66f61d6f64d2df,0xdfcf2df5331df607,0xf2b4f1dfce2df1d1,0x02df202df101482d,0xb2df1b2df5a2df31,0x2df0c2df02cfc6f3,0xf0b1df1b1df404fb,0x2d2df0b511df6c2d,0x2df27f2b0b11d2df,0x76fa9f36f8f2df6d,0xf19b19b010106565,0xf19b19b2d1dfdf2d,0xdf6169b5f1df9f2d,0x1df5f2df4b2df6a2,0x1d7f2df13cffbf01,0x7c2df2a1df6cb2df,0x2df16fc2df611df1,0x1df64f2dfaf0df8f,0x3f474f320df66f43,0xdf073f4a413d1df6,0xfd1df63f2b10a640,0x02b73f423dfae1df,0xb104c7f5b2df0404,0xdfbf2dfa0af2dfa2,0xdf10cf2df1c9fdf2,0xfa6bf5bf423dff03,0xc113df1001df013d,0xdf213df72a440df3,0x13df1214cf2af913,0x727991df0c313df4,0x023dff13dfd13df2,0xdf21251517f6f0df,0xdf713df421df1e13,32664372755]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 409 = stop_d_7.length := rfl
def stop_d_8 : List (List Nat) := [[J7,Jf,Jb,Jd,Je,Ja,Jc],[Jg,Jf,Jb,Jd,Je,Ja,Jc],[Jg,Jf,Jb,Jd,Ja,Jc],[JN,Jf,Jb,Jd,Je,Ja,Jc],[Jp,Jf,Jb,Jd,Je,Ja,Jc],[J2,Jf,Jb,Jd,Je,Ja,Jc],[JA,Jf,Jb,Jd,Je,Ja,Jc],[Kl,Jf,Jb,Jd,Je,Ja,Jc],[JJ,Jf,Jb,Jd,Je,Ja,Jc],[J3,Jf,Jb,Jd,Je,Ja,Jc],[JY,Jf,Jb,Jd,Je,Ja,Jc],[Jm,Jf,Jb,Jd,Je,Ja,Jc],[JK,Jf,Jb,Jd,Je,Ja,Jc],[Js,Jf,Jb,Jd,Je,Ja,Jc],[Jr,Jf,Jb,Jd,Je,Ja,Jc],[Jw,Jf,Jb,Jd,Je,Ja,Jc],[JD,Jf,Jb,Jd,Je,Ja,Jc],[Jf,Jb,Kc,Jd,Je,Ja,Jc],[Jf,Jb,Jj,Jd,Je,Ja,Jc],[Jf,Jb,Kn,Jd,Je,Ja,Jc],[Jf,Jb,Jd,Ju,Je,Ja,Jc],[Jf,Jb,Jd,J5,Je,Ja,Jc],[Jf,Jb,Jd,Kf,Je,Ja,Jc],[Jf,Jb,Jd,Je,KC,Ja,Jc],[Jf,Jb,Jd,Je,JU,Ja,Jc],[Jf,Jb,Jd,Je,KP,Ja,Jc],[Jf,Jb,Jd,Je,Ja,KD,Jc],[Jf,Jb,Jd,Je,Ja,Jx,Jc],[Jf,Jb,Jd,Je,Ja,Jq,Jc],[Jf,Jb,Jd,Je,Ja,Jc,Jn],[Jf,Jb,Jd,Je,Ja,Jc,JI],[Jf,Jb,Jd,Je,Ja,Jc,Ji],[Jf,Jb,Jd,Je,Ja,Jc,Jl],[Jf,Jb,Jd,Ja,Jc,Ji],[Jb,Jk,Jd,Je,Ja,Jc],[Jb,Jd,Jh,Je,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 409) (nx := stop_x_7) (decHints stop_P 1408 [0xb1df3df20dfce1df,0x250873c131df070e,0x1cf0cc7f7c052606,0xdacf20df230df8c2,0xf88c2801b24c0204,0xf58202d9c21b2040,0x51df461df7bbfb1d,0xed57620df97f4cfb,0xbd50f42fbc21fdd7,0x8c0f8d22fc3f5828,0x41f320df11f880f2,0x0f8d52f90f32fdc7,0x2fd0f320df620dfc,0x8a0fcd7d60f70f77,0x0f2dec31fad62f6d,0x70130df5db3fd3fb,0xcbbf7c076c231df0,0x51f28526062547f2,0x61fa2f130df920df,0x2e4fe3f01b24c020,0x851f28b3f92f2303,0x700c1dfe1f58f82f,0x2fab1df331df14f0,0x06950bbfd0cb68fc,0xf380330dfc1f0596,0x005f9d58f80ca91d,0xd0e0f90300f0a1f9,0xf93b1f91f81fc1ff,0x3ad50fe2f93d2fd1,0x1df661df75e4ff4f,0x755f578b91df5655,0x5f78f531b25f335f,0xf87431df8240df34,0x8ea1df6251df761d,0x0df8920df8871df5,0x1cc1cc85f1b0df24,0xdf80b0df13cc19cc,0xa0df75fca0df9ea0,0x1df682f5d11f898d,0x5cbbb1dfbaf6bb1c,0x68c91dffbfb81df6,0x95f62060db0dff2f,0x07f692021f6a5f20,0x91df65041dfdbf67,0x0f8fe8f677f88cfd,0x6c8f2d2fd8f06206,0xf8794f692022f78f,0x1df8620dfe31df57,0x0df9c0df6971dfc8,0xdf6834f1321212ac,0x56758686c0df97c0,0xf861dfca1dfd81df,0x5f754f578e91dfcb,0x41bfc0dfe0f419f9,0xca0df1b0d0dfc5f5,0xb5fa31df070d20df,0x669f50330df26f07,0x80bb03f059d0df60,0x49f2c0f91df1e0df,0x6f36f8e0dfd20df8,0x7d0dff5f39f89f04,0x26f03f0404d5f06f,0x029f404e5f91f81f,0xd79f16f59f25f64f,0xdf4e0df6c0df31fb,0xdf87caf8d30dfda0,0x31df58fa1df68230,0xf5bfda1dfe81df8f,0x41476f74fd30df6b,0xfe0dfa5f456f1341,0x3a9f40f829f4366f,0xdf501df630df8c8f,0xf0761647a6fcb2c1,0x8931dfc2ff81df96,0xcb630df83c0a1df1,0xb601df630df701df,0x439fd9f04040a6fc,0xf101df70001df710,0x1df7510e9f160ff9,0x1dff6f091df84fc6,0x1af7b6f5c6f7581a,0x0dfa1fa01df901df,0x210afb01df51217d,0xf96f013fcb540df1,0x16a5c21dfb5fd61d,0x0df86c2a1df18176,0xbd6f540df5afcb54,0x1df02af13f811dfc,0x703af71411df0721,0x611df1cd4af511df,0xe61df8cb8940df10,0x1df580b1df6b21df,0xfcbf21df191df8e2,0xb82afcb221df940d,0xf2378d5f36af727c,0xf57021df7af8f11d,0xf5670d1df5bb6d1d,0x7f583a1dfdf0dfb4,0xdf1b0daf556f1b01,0x1df1d1df38fbbea0,0xf0703d1df2d1df8d,0xfd9f3bf96f07071d,0xd6af741df901dfea,0xdf606441df5058ff,0xf80d20df03f054d0,0xf0df7c04a1df841d,0xd4bf1bf19ffaf08c,0xffe0df0bf27f03ff,0xd8f35f37f641df66,0xcf41dfa41df241df,0x2bfb41df7c0df6db,0xf848f930df75fe3f,0xf84d1df930dfad1d,0x108cb87cb1df171d,0x1b1df68f20df8010,0xbe0dff7f83d0df58,0x8e5f27ffc0df7bf0,0xdf640dfcb803023f,0xfcbae1df9e1dfbd1,0x1df811df1afa6fa6,0x10489f3bf04040db,0xf6cff61df0760617,0x801f7cf18b5f4a0d,0x0f571df67f70ebf7,0xcd1df5710471df17,0x9f1b0fb0dfe71df7,0xdfa4f586a1df565a,0xf7dd1df5791b0771,0xf3241dfeb0dff71d,0x9f991df8320df859,0x7ed1df67a71df850,0x7676121f5f9eaf76,0xdffcf61216768676,0x1df92011df674fd1,0x7bf49faf517f6221,0xf6865fd71dfdd642,0xf33ff30df9287fd4,0x1087d7f810100e1d,0x0df5cf80d0df87f0,0x0df855b1df86802a,0xb0cf8130df8030aa,0x13fcb1e1dfa40dfc,0xf6cf651df079013f,0x761591e7fce0dfc2,0xf183717d7acf9160,0xac1df330df8b2f08,0xf070a01df902e1df,0x03791dfc11df076c,0xf26fc1f4bf1bf049,0x36359304026fd20d,0x62f42f4b1df93605,0x8f3fc4f383c1f58f,0x1dfebf23e1df43f6,0xf673af32b01df600,0xf337f641df62d11d,0x2399f751df664fd1,0xf04f6835c3fa4f63,0x440dfbe1dfcb440d,0x7278db1dfcb4e1df,0x06f00f791df741df,0x3c7cf8bfd51df121,0xbcf9cf2727b9fc9f,0x2761534fa0f9b1df,0xfa7f0b0df118f216,0x8f4b0df6c08f481d,0x45e1df53f230df78,0xc77cf27411dfe7f2,0xf8b1f0bf42321df4,0xc28f21b21b88c223,0x7f2cf8286252625e,0x0df24f98f2cc4f2b,0xf6b6e1df63f68cf2,0x1df920af6101df67,0x1df67f11df9cf251,0x6f9a41dfc5fdaf42,0xf6f0dfe51df68281,0x28c0f8d5845f771d,0x920df57b0df3cf68,0x1dfaaf7e1dfec1df,0x11df9e9f471df292,0x31dfcb021df18f26,0x9af621df4c708f20,0xf32bfb41df1b2e6f,0x61dfabf824e0dff4,0xcc4f9261df361df0,0xdfbf0dff1f9f0df0,0x0f8b1dfa71df2af0,0xf86252625d3fb0f8,0x51f130df2851f20c,0xb8e1dffc1df620df,0xf4afacff9f571df6,0xaf66b7af89b1dfbc,0x9fe2f4b1dff41df8,0xf886f69bf9c28f87,0xa8f62b1df92f8b1d,0x01dfcbc0f320df8d,0xbccfbe1df5afc6f7,0xb7dc0df44fae1df2,0x71decf71fdcfb8f2,0x9dac1df38ff2ffcf,0x74fac53f48f8e0df,0x0ffc1df63fe8f43f,0x2fec1df33f9c0dfd,0x1dfbd1df2b1b0dfa,0xd1df801dfae1df60,0xe1dfd6f1e1dfb6fe,0x1df0d1dfbb221df4,0xf2d1df54fdb0dffd,0xf36f05f2e1df3d1d,0x6f4d5e1df4d1df46,0x1df0c0df2b5d1df7,0x1df12f9d1df15f7d,0x1dff8f55f3e1dfcd,0x2fed8e1df6e1dfdd,0x7e1df0e1dfac0df7,8779295]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 36 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[Jf,Jb,Jd,Je,Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 36) (nx := stop_x_8) (decHints stop_P 39 [0xfcb90f52f720df7d,0xb3fbc01f31f12f21,0xf3d40f60fad50fdc,0xd0c70f5dac1d6d11,0x42fbd8c7c32f22f4,0xd6c80fcd9c3c2cdd,2]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 17433716739571515647
def wit : Circuit := ⟨[⟨.and, [2,4]⟩,⟨.and, [1,6]⟩,⟨.not, [3]⟩,⟨.or, [7,8]⟩,⟨.or, [9,5]⟩,⟨.or, [0,2]⟩,⟨.or, [4,5]⟩,⟨.or, [1,11]⟩,⟨.and, [13,12]⟩,⟨.not, [14]⟩,⟨.or, [6,15]⟩,⟨.and, [10,16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 0) (p1 := 8) (p2 := 40) (p3 := 41) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133771__k12

theorem PEqualNP.Outside.V_meta_133771__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433716739571515647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433716739571515647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133771__k12.upper, PEqualNP.Outside.V_meta_133771__k12.lower⟩
