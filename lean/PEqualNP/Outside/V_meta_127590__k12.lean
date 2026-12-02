import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127590__k12

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w3:=0xffffffff00000000ffffffff00000000
def w4:=0xcccccccccccccccccccccccccccccccc
def w5:=0xffff0000ffff0000ffff0000ffff0000
def w6:=0xcccccccc00000000cccccccc00000000
def w7:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w8:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w9:=0xf0f0f0f000000000f0f0f0f00000000
def w10:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w11:=0x88888888888888888888888888888888
def w12:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w13:=0xc0c0c0c000000000c0c0c0c00000000
def w14:=0xaaaaaaaa00000000aaaaaaaa00000000
def w15:=0xcccccccc00000000cccccccc
def w16:=0x33333333000000003333333300000000
def w17:=0x33003300ff00ff0033003300ff00ff00
def w18:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w19:=0xccccccccc0c0c0c0ccccccccc0c0c0c0
def w20:=0xeecceeccaa00aa00eecceeccaa00aa00
def w21:=0xfffffffffffff0f0fffffffffffff0f0
def w22:=0xffffaaaaffff0000ffffaaaaffff0000
def w23:=0xf3f3f3f300000000f3f3f3f300000000
def w24:=0xaaaaaaaa00000000aaaaaaaa
def w25:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w26:=0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
def w27:=0xfafafafafafafafafafafafafafafafa
def w28:=0xfffffafafffff0f0fffffafafffff0f0
def w29:=0xf0f0000000000000f0f00000000
def w30:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w31:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w32:=0x88888888000000008888888800000000
def w33:=0x33333333f0f0f0f033333333f0f0f0f0
def w34:=0xc0c0c0c0ccccccccc0c0c0c0cccccccc
def w35:=0xcccccccc44444444cccccccc44444444
def w36:=0xfafafafaf0f0f0f0fafafafaf0f0f0f0
def w37:=0xa0a00000a0a00000a0a00000a0a
def w38:=0xaaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0
def w39:=0xf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfc
def w40:=0xccccccccccccc0c0ccccccccccccc0c0
def w41:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w42:=0xc0c0c0c000000000c0c0c0c
def w43:=0xf0f0a0a0f0f00000f0f0a0a0f0f0000
def w44:=0xffff8888ffff0000ffff8888ffff0000
def w45:=0x22222222222222222222222222222222
def w46:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w47:=0xc0c00000c0c00000c0c00000c0c
def w48:=0xa0a0a0a000000000a0a0a0a00000000
def w49:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w50:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w51:=0xf0f0f0f0fafafafaf0f0f0f0fafafafa
def w52:=0xf300f300ff00ff00f300f300ff00ff00
def w53:=0xffff3333fffff0f0ffff3333fffff0f0
def w54:=0xfffff3f3ffff0000fffff3f3ffff0000
def w55:=0xf000f000f000f000f000f000f000f0
def w56:=0xf0f0f0f0f0f00000f0f0f0f0f0f0000
def w57:=0x22222222aaaaaaaa22222222aaaaaaaa
def w58:=0x44444444cccccccc44444444cccccccc
def w59:=0x50505050505050505050505050505050
def w60:=0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w61:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w62:=0xf5f5f5f500000000f5f5f5f500000000
def w63:=0xffffaaaaffffa0a0ffffaaaaffffa0a0
def w64:=0xffffffff0c0c0c0cffffffff0c0c0c0c
def w65:=0x8080808080808080808080808080808
def w66:=0x88aa88aa00aa00aa88aa88aa00aa00aa
def w67:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w68:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w69:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w70:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w71:=0xff000000ff000000ff000000ff000000
def w72:=0xff00ff00ff00f000ff00ff00ff00f000
def w73:=0xc0c0000000000000c0c00000000
def w74:=0xc0c0c0c040404040c0c0c0c04040404
def w75:=0xf000f000f000f000f000f000f000f00
def w76:=0xf0f08080f0f00000f0f08080f0f0000
def w77:=0xa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa
def w78:=0xccccc4c4ccccc4c4ccccc4c4ccccc4c4
def w79:=0xf8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0
def w80:=0xffff0a0affff0000ffff0a0affff0000
def w81:=0xfffff5f500000000fffff5f500000000
def w82:=0xfffff8f8fffff0f0fffff8f8fffff0f0
def w83:=0xfffffcfcfffff0f0fffffcfcfffff0f0
def w84:=0xa0a0a0a000000000a0a0a0a
def w85:=0x880088008800880088008800880088
def w86:=0x30303030303030303030303030303030
def w87:=0x33333333303030303333333330303030
def w88:=0x44444444444444444444444444444444
def w89:=0x55005500550055005500550055005500
def w90:=0x55555555555550505555555555555050
def w91:=0x70707070707070707070707070707070
def w92:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w93:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w94:=0xf000f000f000f000f000f000f000f000
def w95:=0xf2f2f2f2fafafafaf2f2f2f2fafafafa
def w96:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w97:=0xfffff3f300000000fffff3f300000000
def w98:=0xffffffff0a0a0a0affffffff0a0a0a0a
def w99:=0x44440000cccc000044440000cccc
def w100:=0xa000a000a000a000a000a000a000a
def w101:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w102:=0x40404040c0c0c0c040404040c0c0c0c
def w103:=0x8080808cccccccc08080808cccccccc
def w104:=0x33333333333330303333333333333030
def w105:=0x33333333fffff0f033333333fffff0f0
def w106:=0x55ff55ff55ff50f055ff55ff55ff50f0
def w107:=0x77777777f0f0f0f077777777f0f0f0f0
def w108:=0x80808080808080808080808080808080
def w109:=0x88888888808080808888888880808080
def w110:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w111:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w112:=0xaaaaaaaa22222222aaaaaaaa22222222
def w113:=0xae0cae0caa00aa00ae0cae0caa00aa00
def w114:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w115:=0xc0c0c0c0c8c8c8c8c0c0c0c0c8c8c8c8
def w116:=0xc4c4c4c400000000c4c4c4c400000000
def w117:=0xc8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0
def w118:=0xccccc0c0ccccccccccccc0c0cccccccc
def w119:=0xcccccccc00000808cccccccc00000808
def w120:=0xcccccccc08080808cccccccc08080808
def w121:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w122:=0xf0f0fffff0f0f0f0f0f0fffff0f0f0f0
def w123:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w124:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w125:=0xf500f500f500f500f500f500f500f500
def w126:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w127:=0xfffafffafffafffafffafffafffafffa
def w128:=0xffff8888ffff8080ffff8888ffff8080
def w129:=0xffffc8c8ffffc0c0ffffc8c8ffffc0c0
def w130:=0xffffffff00000a0affffffff00000a0a
def w131:=0xffffffff00000c0cffffffff00000c0c
def w132:=0xc0c0000000000000c0c
def w133:=0x888888880000000088888888
def w134:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w135:=0xc0c0c0c0c0c00000c0c0c0c0c0c0000
def w136:=0x222222222a2a2a2a222222222a2a2a2a
def w137:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w138:=0x32323232323232323232323232323232
def w139:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w140:=0x54545454545454545454545454545454
def w141:=0x55505550555055505550555055505550
def w142:=0x55ff113355ff50f055ff113355ff50f0
def w143:=0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w144:=0x72727272727272727272727272727272
def w145:=0x77227722772277227722772277227722
def w146:=0x888c888c888c888c888c888c888c888c
def w147:=0x88c888c888c888c888c888c888c888c8
def w148:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w149:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w150:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w151:=0xaa00ae0caa00ae0caa00ae0caa00ae0c
def w152:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w153:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w154:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w155:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w156:=0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8
def w157:=0xcccccccc0a0a0a0acccccccc0a0a0a0a
def w158:=0xccccccccc4c4c4c4ccccccccc4c4c4c4
def w159:=0xcececece0a0a0a0acececece0a0a0a0a
def w160:=0xcececececececececececececececece
def w161:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w162:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w163:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w164:=0xecececececececececececececececec
def w165:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w166:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w167:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w168:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w169:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w170:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w171:=0xff003300ff00f000ff003300ff00f000
def w172:=0xff00f300ff00f300ff00f300ff00f300
def w173:=0xff08ff08ff08ff08ff08ff08ff08ff08
def w174:=0xff0f0000ff0f0000ff0f0000ff0f0000
def w175:=0xff70ff70ff70ff70ff70ff70ff70ff70
def w176:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w177:=0xfff00000fff00000fff00000fff00000
def w178:=0xfffff0f0fffffafafffff0f0fffffafa
def w179:=0xfffff0f0fffffcfcfffff0f0fffffcfc
def s1_T : Nat := 0x18181818181818181818181818181818
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,9,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (4,5)) (RL (4,2))) (RL (4,0))) (RN (RL (4,6)) (RL (3,0)))) (RN (RN (RL (3,2)) (RL (3,7))) (RN (RL (3,1)) (RL (4,1))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0:=[([w0,w164,w1],[3,2,6,5,1]),([w150,w4,w1],[1,2,5,6]),([w0,w4,w124],[1,2,4,3,6]),([w0,w4,w161],[3,4,2,1,5])]
noncomputable def s1_G2x1:=[([w12,w86,w0],[1,2,9]),([w0,w114,w4],[2,1,3,4,5]),([w0,w68,w1],[1,4,3,5,6]),([w4,w121,w1],[1,2,4,6,5]),([w139,w0,w1],[1,2,4,3]),([w137,w4,w1],[1,2,4,3]),([w0,w4,w165],[1,4,3,2,6]),([w138,w0,w1],[3,4,1,2]),([w140,w4,w1],[1,2,3,4]),([w11,w61,w1],[6,5,7]),([w18,w59,w4],[3,4,8])]
noncomputable def s1_D2:=(BN (BL s1_G2x0) (BL s1_G2x1))
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x1 : K true s1_T s1_t 1 s1_D1 s1_G2x1 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LN (LL s1_B s1_W s1_I1 s1_C2x0) (LL s1_B s1_W s1_I1 s1_C2x1))
noncomputable def s1_G3x0:=[([w49,w0,w4,w1],[3,4,1,6,2,8,5,0]),([w18,w0,w4,w1],[3,4,2,6,5,1,0]),([w59,w0,w4,w1],[4,3,1,5,2,6,0]),([w0,w4,w1,w27],[4,3,1,8,6,2,5,0]),([w86,w0,w4,w1],[2,1,3,5,4,6,0]),([w0,w4,w1,w170],[1,2,9,3,6,4,5,0]),([w0,w93,w4,w1],[1,2,3,6,9,5,4,0]),([w12,w0,w4,w1],[1,2,4,6,5,3,0]),([w11,w0,w4,w1],[5,6,2,4,3,1,0]),([w0,w4,w61,w1],[6,5,2,4,1,3,0]),([w45,w0,w4,w1],[5,6,1,4,3,2,7,0]),([w88,w0,w4,w1],[5,6,2,3,1,4,7,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
noncomputable def s1_G4x0:=[([w0,w4,w1],[1,2,3,4,5,6,0])]
noncomputable def s1_D4:=(BL s1_G4x0)
theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LL s1_B s1_W s1_I3 s1_C4x0)
theorem s1_L : LowN true s1_R s1_T 5 := lowSearchT s1_B s1_I4 63 (rfl)
def s2_T : Nat := 0x82828282828282828282828282828282
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,7,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (1,5))) (RN (RL (1,3)) (RL (7,3)))) (RN (RN (RL (7,6)) (RL (1,4))) (RL (7,5)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w45,w49],[1,4]),([w18,w11],[1,3,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w49,w0,w4],[3,4,2,1,0]),([w18,w0,w4],[4,3,1,2,0]),([w11,w0,w1],[3,4,1,2,6,0]),([w45,w0,w1],[5,1,3,4,2,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w0,w4,w1],[1,2,3,5,4,7,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,4,s3_C.map (mkCut true s3_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w0,w4,w1],[1,2,4,3])]
noncomputable def s3_D2:=(BL s3_G2x0)
theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 63 (rfl)
def s4_T : Nat := 0x7820782078207820782078207820782
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[3,0,1])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s2_B s2_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,1,2),(0,3,0)]))) (RN (RL (0,[(2,0,1)])) (RL (1,[(0,0,2),(2,0,1)])))) (RN (RN (RL (0,[(2,0,1),(1,3,2)])) (RL (0,[(1,0,2)]))) (RL (0,[(1,0,2),(0,3,1)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(2,0,2)]))) (RN (RL (0,[(3,0,1)])) (RL (0,[(0,0,2)])))) (RN (RN (RL (0,[(1,0,1)])) (RL (1,[(0,0,2)]))) (RL (0,[(2,0,2),(3,0,2)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,1,2)]))) (RN (RL (0,[(1,0,2),(2,3,1)])) (RL (0,[(3,0,2)])))) (RN (RN (RL (1,[(0,0,1)])) (RL (0,[(3,0,1),(1,3,2)]))) (RL (1,[(2,0,1)])))) (RN (RN (RN (RL (1,[(0,0,1),(2,0,2)])) (RL (0,[(2,1,2)]))) (RL (0,[(1,1,2),(2,3,0)]))) (RN (RN (RL (1,[(2,0,2)])) (RL (0,[(0,0,1),(1,0,1)]))) (RL (0,[(0,0,1)]))))))
def s4_t : Tabs := (27,30,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RL (7,15)) (RL (1,4))) (RN (RL (9,11)) (RL (9,2)))) (RN (RN (RL (7,6)) (RL (9,13))) (RN (RL (8,0)) (RL (10,14))))) (RN (RN (RN (RL (1,5)) (RL (8,4))) (RN (RL (8,12)) (RL (1,11)))) (RN (RN (RL (1,0)) (RL (10,2))) (RL (1,13))))) (RN (RN (RN (RN (RL (1,3)) (RL (10,13))) (RN (RL (10,12)) (RL (8,6)))) (RN (RN (RL (10,11)) (RL (7,14))) (RN (RL (9,12)) (RL (8,5))))) (RN (RN (RN (RL (7,5)) (RL (9,15))) (RN (RL (7,3)) (RL (9,3)))) (RN (RN (RL (8,2)) (RL (9,0))) (RL (7,2)))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0:=[([w55,w31,w11],[2,5,3]),([w11,w70,w41],[7,12,2]),([w31,w11,w41],[5,2,7]),([w30,w31,w11],[8,6,4,3]),([w91,w11,w41],[7,12,5,3,34]),([w85,w31,w11],[7,12,5])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w11,w1,w41],[2,5,10,7,1,34,0]),([w11,w0,w1,w41],[10,8,1,5,2,4,14,18]),([w55,w31,w0,w4],[6,2,5,4,3,0]),([w18,w91,w11,w2],[8,7,2,3,12,5,10,1,34,0]),([w55,w11,w1,w25],[2,4,7,3,1,5,10,35,0]),([w11,w111,w1,w2],[7,2,10,8,5,9,3,15,35])]
noncomputable def s4_G3x1:=[([w30,w11,w1,w46],[7,1,2,4,3]),([w100,w11,w1,w2],[2,5,1,8,3,35]),([w31,w0,w4,w41],[5,4,6,2,32,0]),([w18,w50,w1,w2],[2,1,5,8,7,3,6]),([w18,w11,w70,w2],[7,8,12,1,2,0]),([w18,w11,w1,w125],[2,5,1,8,3,35]),([w11,w1,w2,w41],[2,10,5,6,34,8]),([w31,w11,w1,w2],[2,1,5,7,3,6,35,34,0]),([w11,w0,w1,w175],[12,10,8,1,6])]
noncomputable def s4_G3x2:=[([w11,w0,w1,w173],[3,1,8,10,5,4,20]),([w68,w1,w2,w25],[2,3,1,7,5,4,6,10,8])]
noncomputable def s4_G3x3:=[([w11,w1,w2,w127],[2,1,5,6,3,10,8,42,34]),([w85,w11,w1,w25],[3,12,7,45,32,0]),([w31,w11,w2],[7,5,6,1,10,12,34,0]),([w143,w0,w4,w2],[3,1,17,2,16,15,14,9,33]),([w50,w1,w27,w2],[5,1,8,7,6,11,31]),([w108,w0,w70,w2],[1,8,7,5,20,2,6]),([w30,w11,w1,w25],[10,6,4,3,8,45,0]),([w11,w1,w123,w2],[2,1,8,5,6,10]),([w30,w11,w1,w126],[7,1,3,12,32]),([w30,w31,w0,w4],[9,11,4,6,1,5,32,0]),([w18,w11,w27,w2],[1,8,3,5,2,14,16,33]),([w11,w69,w2,w25],[2,1,4,6,3,10,8,55,34])]
noncomputable def s4_G3x4:=[([w144,w1,w27,w2],[1,8,2,5,9,16,33]),([w0,w156,w1,w2],[5,1,8,7,4,33]),([w30,w68,w1,w2],[2,3,6,10,1,4]),([w18,w11,w1,w41],[5,2,8,1,14,7]),([w11,w92,w1,w2],[1,8,3,10,6,2,5])]
noncomputable def s4_G3x5:=[([w11,w0,w69,w2],[1,8,3,10,6,2,4]),([w31,w11,w0,w2],[3,1,10,2,4,5,9,34,0]),([w147,w0,w1,w2],[4,1,8,7,5,31]),([w101,w11,w1,w2],[5,6,3,10,1]),([w0,w50,w69,w2],[7,2,3,6,11,4,1,8]),([w11,w0,w1,w96],[1,8,3,10,6,2,4]),([w31,w0,w50,w2],[11,2,3,1,6,9,34,33]),([w31,w11,w2,w25],[3,2,10,6,4,7,5,0]),([w146,w0,w1,w2],[2,7,3,10,9,4,1,13,33])]
noncomputable def s4_D3:=(BN (BN (BL s4_G3x0) (BL s4_G3x1)) (BN (BN (BL s4_G3x2) (BL s4_G3x3)) (BN (BL s4_G3x4) (BL s4_G3x5))))
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x1 : K true s4_T s4_t 2 s4_D2 s4_G3x1 = true := rfl
theorem s4_C3x2 : K true s4_T s4_t 2 s4_D2 s4_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x3 : K true s4_T s4_t 2 s4_D2 s4_G3x3 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x4 : K true s4_T s4_t 2 s4_D2 s4_G3x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x5 : K true s4_T s4_t 2 s4_D2 s4_G3x5 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LN (LN (LL s4_B s4_W s4_I2 s4_C3x0) (LL s4_B s4_W s4_I2 s4_C3x1)) (LN (LN (LL s4_B s4_W s4_I2 s4_C3x2) (LL s4_B s4_W s4_I2 s4_C3x3)) (LN (LL s4_B s4_W s4_I2 s4_C3x4) (LL s4_B s4_W s4_I2 s4_C3x5))))
noncomputable def s4_G4x0:=[([w0,w4,w1,w41],[2,6,11,1,5,4,35,15,31,38,0]),([w11,w0,w1,w2,w46],[2,7,4,1,10,5,9,14,26,3,8,0]),([w31,w0,w4,w1,w2],[4,1,5,6,9,3,38,35,0]),([w100,w0,w4,w1,w2],[4,5,2,6,1,7,3,9,19,11,35,0]),([w153,w0,w4,w1,w2],[2,11,1,13,4,7,5,17,31,32,47]),([w18,w11,w0,w1,w2],[8,1,4,2,7,3,5,10,18,36,0]),([w111,w0,w4,w1,w2],[4,11,13,2,5,31,3,1,22,8,15,35,0]),([w18,w0,w4,w1,w125],[4,1,13,2,5,7,3,11,16,35,0])]
noncomputable def s4_G4x1:=[([w18,w4,w1,w2,w25],[4,9,1,5,11,3,6,7,30,13,32,31,0]),([w0,w4,w1,w2,w176],[7,2,11,6,9,17,4,1,31,32]),([w55,w0,w4,w1,w25],[2,6,23,4,1,11,22,14,8,32,35,0]),([w11,w0,w1,w70,w2],[1,8,7,12,5,4,2,3,37,0]),([w91,w11,w0,w1,w2],[8,1,7,12,4,3,6,2,20,37,36,0]),([w30,w0,w4,w1,w46],[9,1,6,2,11,13,14,24,4,32,31,0]),([w30,w18,w4,w1,w2],[9,4,5,6,11,38,1,3,31]),([w0,w4,w1,w2,w41],[5,2,6,11,4,9,38,1,0]),([w55,w11,w0,w1,w2],[2,7,4,8,10,3,1,5,9,14,15,0]),([w11,w49,w0,w1,w2],[1,8,2,4,6,3,17,10,7,39]),([w18,w11,w1,w2],[5,9,8,1,7,10,37,34,0])]
noncomputable def s4_G4x2:=[([w108,w11,w0,w1,w2],[8,1,3,10,4,12,6,2,39,0]),([w65,w11,w0,w1,w2],[8,1,3,10,2,12,5,4,20,46,36,0])]
noncomputable def s4_G4x3:=[([w85,w11,w0,w1,w2],[3,12,8,10,1,6,9,27,7,57,0]),([w30,w0,w4,w1,w25],[9,3,11,4,23,32,6,8,0]),([w30,w11,w0,w1,w2],[10,3,9,4,7,1,6,8,25,0]),([w18,w0,w4,w1,w41],[4,2,5,11,1,6,15,16,31,32,0]),([w0,w50,w1,w2],[7,11,12,8,1,4,6,9,33,0]),([w30,w11,w1,w2],[6,4,10,12,7,8,36,1,33,0])]
noncomputable def s4_G4x4:=[([w30,w4,w1,w27,w2],[9,4,3,14,6,7,1,11,32,0]),([w0,w4,w1,w2,w127],[2,5,6,1,4,7,9,3,15,13,40,0]),([w0,w4,w1,w2,w96],[7,2,3,6,11,9,4,31]),([w31,w0,w4,w2,w25],[2,11,6,1,4,22,5,9,32,31,40,0]),([w0,w4,w1,w123,w2],[5,2,6,1,13,4,9,11,0]),([w11,w1,w27,w2],[8,1,2,3,5,12,9,14,7,6,10,41,39,0]),([w11,w0,w1,w27,w2],[1,8,3,5,2,4,17,10,41,0]),([w0,w4,w69,w2,w25],[2,11,6,1,22,7,4,9,19,32,43,40,0])]
noncomputable def s4_G4x5:=[([w59,w11,w0,w1,w2],[8,1,3,10,6,2,4,7,18,37,36,0]),([w0,w68,w1,w27,w2],[1,8,5,3,37,17,7,10,31]),([w101,w0,w4,w1,w2],[9,3,11,5,4,6,1,0]),([w141,w0,w4,w1,w2],[2,3,1,7,5,42,16,24,9,15,31,32,0]),([w0,w68,w1,w2],[7,10,12,8,1,4,5,9,33,0])]
noncomputable def s4_G4x6:=[([w0,w50,w1,w2,w25],[3,4,11,9,6,36,8,33,0]),([w0,w4,w69,w2],[7,2,11,19,1,6,31,9,43,32,0]),([w31,w0,w4,w2],[5,11,4,1,6,9,38,40,0]),([w11,w1,w2,w25],[3,2,1,4,6,10,7,12,36,5,8,44,56,0]),([w11,w0,w1,w2,w25],[10,1,3,2,6,4,9,8,36,44,0]),([w11,w0,w1,w2,w126],[3,10,7,12,1,6,28,9,8,36,33,0]),([w0,w92,w4,w1,w2],[2,1,13,3,11,5,4,31,33,0])]
noncomputable def s4_G4x7:=[([w18,w59,w0,w4,w2],[2,1,13,3,11,4,15,5,10,18,16,31,38,0]),([w4,w1,w27,w2,w25],[2,6,3,1,5,4,9,11,14,13,31,32,0]),([w148,w0,w1,w2],[7,2,12,11,13,1,6,9,33,31]),([w49,w0,w4,w27,w2],[4,1,9,17,11,5,31,14,19,54,0]),([w18,w0,w4,w27,w2],[2,1,13,3,31,4,15,5,10,29,0]),([w0,w4,w1,w96],[7,2,3,1,6,11,9,52,31,32,0])]
noncomputable def s4_D4:=(BN (BN (BL s4_G4x0) (BL s4_G4x1)) (BN (BN (BL s4_G4x2) (BN (BL s4_G4x3) (BL s4_G4x4))) (BN (BL s4_G4x5) (BN (BL s4_G4x6) (BL s4_G4x7)))))
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x1 : K true s4_T s4_t 3 s4_D3 s4_G4x1 = true := rfl
theorem s4_C4x2 : K true s4_T s4_t 3 s4_D3 s4_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x3 : K true s4_T s4_t 3 s4_D3 s4_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x4 : K true s4_T s4_t 3 s4_D3 s4_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x5 : K true s4_T s4_t 3 s4_D3 s4_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x6 : K true s4_T s4_t 3 s4_D3 s4_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x7 : K true s4_T s4_t 3 s4_D3 s4_G4x7 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LN (LN (LL s4_B s4_W s4_I3 s4_C4x0) (LL s4_B s4_W s4_I3 s4_C4x1)) (LN (LN (LL s4_B s4_W s4_I3 s4_C4x2) (LN (LL s4_B s4_W s4_I3 s4_C4x3) (LL s4_B s4_W s4_I3 s4_C4x4))) (LN (LL s4_B s4_W s4_I3 s4_C4x5) (LN (LL s4_B s4_W s4_I3 s4_C4x6) (LL s4_B s4_W s4_I3 s4_C4x7)))))
noncomputable def s4_G5x0:=[([w11,w0,w1,w2],[3,8,1,10,2,7,4,12,36,9,33,0]),([w0,w4,w1,w2,w46],[7,2,5,1,4,11,32,48,21,6,9,31,0]),([w59,w0,w4,w1,w2],[2,13,1,31,7,3,6,41,5,11,16,9,21,32,37,0]),([w30,w0,w4,w1,w2],[9,11,3,4,6,13,49,32,1,31,0]),([w49,w0,w4,w1,w2],[4,1,13,9,7,11,6,31,46,5,3,17,53,39,0]),([w18,w0,w4,w1,w2],[4,1,13,9,5,11,39,31,38,3,16,37,32,0]),([w0,w4,w1,w2,w25],[2,11,6,1,3,51,32,4,9,13,31,0]),([w55,w0,w4,w1,w2],[5,4,6,31,13,21,50,32,1,7,11,0]),([w0,w4,w1,w27,w2],[2,13,1,5,3,37,21,31,17,4,9,11,32,39,0])]
noncomputable def s4_D5:=(BL s4_G5x0)
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
noncomputable def s4_G6x0:=[([w0,w4,w1,w2],[7,33,11,13,3,1,2,5,6,32,4,9,0])]
noncomputable def s4_D6:=(BL s4_G6x0)
theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LL s4_B s4_W s4_I5 s4_C6x0)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearchT s4_B s4_I6 5 (rfl)
def s5_T : Nat := 0x77782a2077782a2077782a2077782a2
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,5,13),(4,0,16)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0,1,2,4])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s5_t : Tabs := (1,0,s5_C.map (mkCut true s5_Z),RE,RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D6 : BTree StP := BL []
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := levelEmpty
noncomputable def s5_G7x0:=[([w0,w4,w1,w2,w5],[1])]
noncomputable def s5_D7:=(BL s5_G7x0)
theorem s5_C7x0 : K true s5_T s5_t 6 s5_D6 s5_G7x0 = true := rfl
theorem s5_I7 : LevelNT true s5_T 7 s5_D7 := (LL s5_B s5_W s5_I6 s5_C7x0)
theorem s5_L : LowN true s5_R s5_T 8 := lowSearchT s5_B s5_I7 48 (rfl)
def s6_T : Nat := 0x3fc0ae003fc0ae003fc0ae003fc0ae
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9),(4,0,16)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0x55555555555555555555555555555555,7,[1,2,3,4])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s4_B s4_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s6_t : Tabs := (1,0,s6_C.map (mkCut true s6_Z),RE,RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D6 : BTree StP := BL []
theorem s6_I6 : LevelNT true s6_T 6 s6_D6 := levelEmpty
noncomputable def s6_G7x0:=[([w0,w4,w1,w2,w5],[1])]
noncomputable def s6_D7:=(BL s6_G7x0)
theorem s6_C7x0 : K true s6_T s6_t 6 s6_D6 s6_G7x0 = true := rfl
theorem s6_I7 : LevelNT true s6_T 7 s6_D7 := (LL s6_B s6_W s6_I6 s6_C7x0)
theorem s6_L : LowN true s6_R s6_T 8 := lowSearchT s6_B s6_I7 48 (rfl)
def s7_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,5,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D0 : BTree StP := BL []
theorem s7_I0 : LevelNT true s7_T 0 s7_D0 := levelEmpty
noncomputable def s7_G1x0:=[([w0,w67],[1,2]),([w149,w4],[1,2])]
noncomputable def s7_D1:=(BL s7_G1x0)
theorem s7_C1x0 : K true s7_T s7_t 0 s7_D0 s7_G1x0 = true := rfl
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := (LL s7_B s7_W s7_I0 s7_C1x0)
noncomputable def s7_G2x0:=[([w12,w0,w4],[1,2,5,3,0]),([w0,w93,w4],[1,2,4]),([w49,w0,w4],[3,4,2]),([w18,w0,w4],[3,4,1,5,0])]
noncomputable def s7_D2:=(BL s7_G2x0)
set_option maxHeartbeats 0 in theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
noncomputable def s7_G3x0:=[([w0,w4,w1],[1,2,3,4,5,0])]
noncomputable def s7_D3:=(BL s7_G3x0)
theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_C3x0)
theorem s7_L : LowN true s7_R s7_T 4 := lowSearchT s7_B s7_I3 63 (rfl)
def s8_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,8,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D0 : BTree StP := BL []
theorem s8_I0 : LevelNT true s8_T 0 s8_D0 := levelEmpty
noncomputable def s8_G1x0:=[([w121,w1],[1,2]),([w0,w114],[1,3,2])]
noncomputable def s8_D1:=(BL s8_G1x0)
theorem s8_C1x0 : K true s8_T s8_t 0 s8_D0 s8_G1x0 = true := rfl
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := (LL s8_B s8_W s8_I0 s8_C1x0)
noncomputable def s8_G2x0:=[([w0,w93,w1],[1,2,3,4,6,0]),([w86,w0,w1],[1,5,3]),([w0,w61,w1],[3,4,1]),([w88,w0,w1],[3,4,7,2,0])]
noncomputable def s8_D2:=(BL s8_G2x0)
set_option maxHeartbeats 0 in theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := rfl
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
noncomputable def s8_G3x0:=[([w0,w4,w1],[1,2,4,6,8,5,0])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 63 (rfl)
def s9_T : Nat := 0x78a078a078a078a078a078a078a078a
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,3,1]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s7_B s7_L rfl,mkSlice (w:=2) s9_B s8_B s8_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (0,[(0,0,2)]))) (RL (0,[])))
def s9_t : Tabs := (3,18,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RL (9,11)) (RL (3,5))) (RL (3,2))) (RN (RL (1,0)) (RL (7,6)))) (RN (RN (RL (3,11)) (RL (7,11))) (RN (RL (8,0)) (RL (9,0))))) (RN (RN (RN (RN (RL (1,5)) (RL (9,13))) (RL (8,2))) (RN (RL (10,11)) (RL (7,14)))) (RN (RN (RL (7,5)) (RL (10,12))) (RN (RL (8,12)) (RL (3,4)))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D1 : BTree StP := BL []
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := levelEmpty
noncomputable def s9_G2x0:=[([w31,w11,w2],[5,1,4,3,11])]
noncomputable def s9_D2:=(BL s9_G2x0)
theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := rfl
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LL s9_B s9_W s9_I1 s9_C2x0)
noncomputable def s9_G3x0:=[([w11,w0,w70,w2],[11,10,2,16,1,19]),([w31,w0,w4,w2],[2,3,1,13,6,4,11,0]),([w0,w50,w1,w2],[1,5,2,8,3,10,17,19]),([w110,w0,w1,w2],[9,2,4,12,3,7,5,20]),([w11,w1,w2,w25],[2,1,4,9,11,3,5,10,0]),([w30,w11,w1,w2],[2,1,4,12,3])]
noncomputable def s9_D3:=(BL s9_G3x0)
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
noncomputable def s9_G4x0:=[([w11,w0,w1,w2],[2,10,3,12,1,4,5,21,9,19,0]),([w8,w0,w4,w1,w2],[4,18,1,2,5,13,6,3,14,7]),([w30,w0,w4,w1,w2],[1,2,8,4,6,5,3,7,15,0]),([w0,w4,w1,w2,w25],[1,2,8,4,6,14,3,5,7,19,20,0]),([w89,w0,w4,w1,w2],[1,8,2,4,5,6,7,9,3,15,19,0])]
noncomputable def s9_D4:=(BL s9_G4x0)
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
noncomputable def s9_G5x0:=[([w0,w4,w1,w2],[5,19,2,7,8,20,3,1,6,4,0])]
noncomputable def s9_D5:=(BL s9_G5x0)
theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 5 (rfl)
def s10_T : Nat := 0x3fc0ee003fc0ee003fc0ee003fc0ee
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,1,9),(4,0,16)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x55555555555555555555555555555555,6,[1,2,3,4])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s9_B s9_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D5 : BTree StP := BL []
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := levelEmpty
noncomputable def s10_G6x0:=[([w0,w4,w1,w2,w5],[1])]
noncomputable def s10_D6:=(BL s10_G6x0)
theorem s10_C6x0 : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := rfl
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LL s10_B s10_W s10_I5 s10_C6x0)
theorem s10_L : LowN true s10_R s10_T 7 := lowSearchT s10_B s10_I6 48 (rfl)
def s11_T : Nat := 0xacacacacacacacacacacacacacacacac
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  intro s hs; cases hs
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,6,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D1 : BTree StP := BL []
theorem s11_I1 : LevelNT true s11_T 1 s11_D1 := levelEmpty
noncomputable def s11_G2x0:=[([w0,w4,w1],[2,4,5,1,3,6])]
noncomputable def s11_D2:=(BL s11_G2x0)
theorem s11_C2x0 : K true s11_T s11_t 1 s11_D1 s11_G2x0 = true := rfl
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := (LL s11_B s11_W s11_I1 s11_C2x0)
theorem s11_L : LowN true s11_R s11_T 3 := lowSearchT s11_B s11_I2 63 (rfl)
def s12_T : Nat := 0x88f288f288f288f288f288f288f288f2
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s2_B s2_L rfl,mkSlice (w:=2) s12_B s11_B s11_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(0,0,1),(2,0,2)]))) (RN (RL (0,[(0,0,1)])) (RL (0,[(0,0,2)])))) (RN (RN (RL (0,[])) (RL (0,[(2,0,1),(0,0,2)]))) (RN (RL (0,[(2,0,1)])) (RL (0,[(2,0,2)])))))
def s12_t : Tabs := (8,19,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (11,2))) (RL (4,0))) (RN (RL (11,10)) (RL (5,8)))) (RN (RN (RN (RL (7,3)) (RL (6,2))) (RL (15,14))) (RN (RL (4,2)) (RL (11,3))))) (RN (RN (RN (RN (RL (15,13)) (RL (5,3))) (RL (6,12))) (RN (RL (1,3)) (RL (6,14)))) (RN (RN (RL (1,9)) (RL (5,9))) (RN (RL (4,12)) (RL (1,8)))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D1 : BTree StP := BL []
theorem s12_I1 : LevelNT true s12_T 1 s12_D1 := levelEmpty
noncomputable def s12_G2x0:=[([w145,w1,w2],[2,1,7,13,4])]
noncomputable def s12_D2:=(BL s12_G2x0)
theorem s12_C2x0 : K true s12_T s12_t 1 s12_D1 s12_G2x0 = true := rfl
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := (LL s12_B s12_W s12_I1 s12_C2x0)
noncomputable def s12_G3x0:=[([w152,w4,w1,w2],[1,11,2,3,4,14,7]),([w45,w8,w1,w2],[2,1,7,5,11,4,10,25]),([w0,w50,w1,w2],[5,3,1,7,10,2,4,20]),([w110,w0,w1,w2],[2,1,6,3,4,8,9,20]),([w0,w4,w169,w2],[1,5,2,6,21,20]),([w154,w4,w1,w2],[1,3,6,2,8,4,9,20]),([w45,w89,w1,w2],[7,1,2,5,11,10,12,4,0]),([w30,w11,w1,w2],[3,6,5,7,4,10,24]),([w0,w4,w168,w2],[1,11,2,6,3,21]),([w0,w4,w166,w2],[1,11,2,6,3,21])]
noncomputable def s12_G3x1:=[([w11,w1,w2,w25],[7,3,4,5,6,13,10,0]),([w11,w0,w2,w46],[6,2,1,5,13,10,3,7,4]),([w45,w0,w2,w46],[6,2,5,1,10,12,7,3,4])]
noncomputable def s12_D3:=(BN (BL []) (BN (BL s12_G3x0) (BL s12_G3x1)))
set_option maxHeartbeats 0 in theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C3x1 : K true s12_T s12_t 2 s12_D2 s12_G3x1 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LN levelEmpty (LN (LL s12_B s12_W s12_I2 s12_C3x0) (LL s12_B s12_W s12_I2 s12_C3x1)))
noncomputable def s12_G4x0:=[([w11,w0,w1,w2],[7,4,3,10,2,6,1,15,5,22,20,0]),([w11,w0,w4,w1,w2],[3,4,9,15,8,20,2,1]),([w45,w0,w1,w2],[7,10,4,2,6,5,3,11,1,20,22,23,0]),([w88,w0,w4,w1,w2],[19,4,14,3,2,1,18,20,22]),([w8,w0,w4,w1,w2],[6,3,2,1,8,5,4,9,16,26,0]),([w30,w0,w4,w1,w2],[2,3,6,9,5,8,1,4,17,27,0]),([w0,w155,w4,w1,w2],[1,3,5,9,4,2,20,8,21,0]),([w134,w0,w4,w1,w2],[1,3,9,5,4,6,20,8,0]),([w0,w4,w1,w2,w25],[2,3,9,4,5,16,1,6,12,8,20,0]),([w89,w0,w4,w1,w2],[2,3,1,4,9,5,8,17,6,12,20,21,0]),([w0,w4,w2,w46],[1,5,2,6,8,9,3,12,14,21,0])]
noncomputable def s12_D4:=(BL s12_G4x0)
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_C4x0)
noncomputable def s12_G5x0:=[([w0,w4,w1,w2],[1,2,21,8,5,3,9,6,20,4,0])]
noncomputable def s12_D5:=(BL s12_G5x0)
theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LL s12_B s12_W s12_I4 s12_C5x0)
theorem s12_L : LowN true s12_R s12_T 6 := lowSearchT s12_B s12_I5 5 (rfl)
def s13_T : Nat := 0x88f2faf288f2faf288f2faf288f2faf2
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,9,25)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s13_B s12_B s12_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s13_t : Tabs := (1,0,s13_C.map (mkCut true s13_Z),RE,RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D5 : BTree StP := BL []
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := levelEmpty
noncomputable def s13_G6x0:=[([w0,w4,w1,w2,w5],[1])]
noncomputable def s13_D6:=(BL s13_G6x0)
theorem s13_C6x0 : K true s13_T s13_t 5 s13_D5 s13_G6x0 = true := rfl
theorem s13_I6 : LevelNT true s13_T 6 s13_D6 := (LL s13_B s13_W s13_I5 s13_C6x0)
theorem s13_L : LowN true s13_R s13_T 7 := lowSearchT s13_B s13_I6 48 (rfl)
def s14_T : Nat := 0x3efe3efe3efe3efe3efe3efe3efe3efe
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s14_B s7_B s7_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D3 : BTree StP := BL []
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := levelEmpty
noncomputable def s14_G4x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s14_D4:=(BL s14_G4x0)
theorem s14_C4x0 : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_C4x0)
theorem s14_L : LowN true s14_R s14_T 5 := lowSearchT s14_B s14_I4 5 (rfl)
def s15_T : Nat := 0x2efe2efe2efe2efe2efe2efe2efe2efe
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x55555555555555555555555555555555,3,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[0,1,2])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s3_B s3_L rfl,mkSlice (w:=8) s15_B s3_B s3_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s15_t : Tabs := (2,10,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RL (2,0)) (RL (7,14))) (RL (13,15))) (RN (RL (4,0)) (RL (10,14)))) (RN (RN (RN (RL (1,0)) (RL (6,14))) (RL (13,12))) (RN (RL (4,12)) (RL (11,14))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0:=[([w4,w61,w1,w2],[3,8,4,9,1]),([w0,w4,w94,w1],[2,1,5,6,7])]
noncomputable def s15_D3:=(BL s15_G3x0)
theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
noncomputable def s15_G4x0:=[([w0,w4,w1,w2],[2,1,5,3,4,6,7,10,11,12,0])]
noncomputable def s15_D4:=(BL s15_G4x0)
theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_C4x0)
theorem s15_L : LowN true s15_R s15_T 5 := lowSearchT s15_B s15_I4 5 (rfl)
def s16_T : Nat := 0x2cfc2cfc2cfc2cfc2cfc2cfc2cfc2cfc
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s16_B s7_B s7_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s16_t : Tabs := (1,0,s16_C.map (mkCut true s16_Z),RE,RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D3 : BTree StP := BL []
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := levelEmpty
noncomputable def s16_G4x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s16_D4:=(BL s16_G4x0)
theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_C4x0)
theorem s16_L : LowN true s16_R s16_T 5 := lowSearchT s16_B s16_I4 5 (rfl)
def s17_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := []
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  intro s hs; cases hs
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s17_t : Tabs := (0,8,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D0 : BTree StP := BL []
theorem s17_I0 : LevelNT true s17_T 0 s17_D0 := levelEmpty
noncomputable def s17_G1x0:=[([w162,w1],[1,2]),([w4,w163],[1,6])]
noncomputable def s17_D1:=(BL s17_G1x0)
theorem s17_C1x0 : K true s17_T s17_t 0 s17_D0 s17_G1x0 = true := rfl
theorem s17_I1 : LevelNT true s17_T 1 s17_D1 := (LL s17_B s17_W s17_I0 s17_C1x0)
noncomputable def s17_G2x0:=[([w49,w4,w1],[1,4,3]),([w59,w4,w1],[1,4,2,7,0]),([w4,w61,w1],[3,5,1,6,2,0]),([w45,w4,w1],[7,3,1])]
noncomputable def s17_D2:=(BL s17_G2x0)
set_option maxHeartbeats 0 in theorem s17_C2x0 : K true s17_T s17_t 1 s17_D1 s17_G2x0 = true := rfl
theorem s17_I2 : LevelNT true s17_T 2 s17_D2 := (LL s17_B s17_W s17_I1 s17_C2x0)
noncomputable def s17_G3x0:=[([w0,w4,w1],[2,5,4,8,3,0])]
noncomputable def s17_D3:=(BL s17_G3x0)
theorem s17_C3x0 : K true s17_T s17_t 2 s17_D2 s17_G3x0 = true := rfl
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := (LL s17_B s17_W s17_I2 s17_C3x0)
theorem s17_L : LowN true s17_R s17_T 4 := lowSearchT s17_B s17_I3 63 (rfl)
def s18_T : Nat := 0xefa0efa0efa0efa0efa0efa0efa0efa
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s18_B s17_B s17_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s18_t : Tabs := (1,0,s18_C.map (mkCut true s18_Z),RE,RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D3 : BTree StP := BL []
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := levelEmpty
noncomputable def s18_G4x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s18_D4:=(BL s18_G4x0)
theorem s18_C4x0 : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LL s18_B s18_W s18_I3 s18_C4x0)
theorem s18_L : LowN true s18_R s18_T 5 := lowSearchT s18_B s18_I4 5 (rfl)
def s19_T : Nat := 0xefafffa0efafffa0efafffa0efafffa
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,0,4),(3,0,8),(4,8,24)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0x33333333333333333333333333333333,5,[0,2,3,4]),(0x55555555555555555555555555555555,5,[1,2,3,4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s19_B s14_B s14_L rfl,mkSlice (w:=0) s19_B s15_B s15_L rfl,mkSlice (w:=0) s19_B s16_B s16_L rfl,mkSlice (w:=16) s19_B s18_B s18_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[(0,2,3)]))) (RL (0,[(1,0,1)]))) (RN (RL (1,[])) (RL (3,[(1,0,2)])))) (RN (RN (RN (RL (3,[])) (RL (2,[(0,2,3)]))) (RL (1,[(1,0,1)]))) (RN (RL (2,[])) (RL (0,[(0,2,3)])))))
def s19_t : Tabs := (10,24,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RN (RL (26,24)) (RL (27,28))) (RL (25,28))) (RN (RN (RL (1,2)) (RL (22,30))) (RL (10,2)))) (RN (RN (RN (RL (8,0)) (RL (4,2))) (RL (15,30))) (RN (RN (RL (26,30)) (RL (21,24))) (RL (25,29))))) (RN (RN (RN (RN (RL (1,0)) (RL (12,0))) (RL (14,30))) (RN (RN (RL (4,0)) (RL (23,30))) (RL (26,18)))) (RN (RN (RN (RL (8,24)) (RL (20,24))) (RL (21,28))) (RN (RN (RL (25,24)) (RL (10,24))) (RL (20,28)))))),RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D2 : BTree StP := BL []
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := levelEmpty
noncomputable def s19_G3x0:=[([w75,w4,w27,w71],[9,1,2,3,11,4,17,5])]
noncomputable def s19_D3:=(BL s19_G3x0)
theorem s19_C3x0 : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := rfl
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_C3x0)
noncomputable def s19_G4x0:=[([w0,w4,w1,w71,w46],[2,1,7,8,4,15,10,5,3,13,6,14]),([w4,w1,w27,w71,w2],[1,9,2,8,11,3,4,17,5,13,6,12,0]),([w4,w1,w167,w2,w5],[1,6,3,11,2,9,12,17,13,24,25,26]),([w75,w4,w27,w2,w5],[1,11,2,4,12,9,17,3,5,22,18,28,0]),([w92,w4,w1,w2,w5],[2,3,1,7,10,15,4,14,12,18,25,26]),([w4,w94,w27,w2,w5],[1,11,4,3,2,14,17,9,5,7,12,23]),([w0,w4,w1,w2,w177],[2,1,6,3,7,4,5,9,12,11,13,25,26]),([w0,w4,w1,w2,w174],[2,1,6,7,8,3,4,5,9,13,25,26]),([w75,w0,w4,w1,w71],[2,1,10,4,8,6,3,13,7,5,19,0])]
noncomputable def s19_D4:=(BL s19_G4x0)
set_option maxHeartbeats 0 in theorem s19_C4x0 : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := rfl
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LL s19_B s19_W s19_I3 s19_C4x0)
noncomputable def s19_G5x0:=[([w4,w1,w27,w2,w5],[1,3,4,12,11,9,2,29,8,30,28,31,0]),([w75,w0,w4,w1,w2,w5],[8,10,1,2,4,6,16,7,3,5,19,21,18,27,25,0]),([w55,w0,w4,w1,w2,w5],[2,4,1,7,3,8,15,10,14,6,16,5,18,28,27,25,26,0]),([w0,w4,w1,w2,w46,w5],[2,1,10,8,7,16,15,4,5,21,20,6,3,27,25,26,0]),([w0,w4,w94,w1,w2,w5],[2,1,10,4,3,6,8,14,5,19,7,16,20,28,25,27,0]),([w0,w4,w1,w71,w2],[2,1,6,15,8,4,3,32,34,10,33,26,0])]
noncomputable def s19_D5:=(BL s19_G5x0)
set_option maxHeartbeats 0 in theorem s19_C5x0 : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := rfl
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LL s19_B s19_W s19_I4 s19_C5x0)
noncomputable def s19_G6x0:=[([w0,w4,w1,w2,w5],[2,25,6,3,4,26,28,7,1,8,16,9,10,27,0])]
noncomputable def s19_D6:=(BL s19_G6x0)
theorem s19_C6x0 : K true s19_T s19_t 5 s19_D5 s19_G6x0 = true := rfl
theorem s19_I6 : LevelNT true s19_T 6 s19_D6 := (LL s19_B s19_W s19_I5 s19_C6x0)
theorem s19_L : LowN true s19_R s19_T 7 := lowSearchT s19_B s19_I6 48 (rfl)
def s20_T : Nat := 0x3ca03ca03ca03ca03ca03ca03ca03ca
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1,2,3])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s20_B s1_B s1_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,0,s20_C.map (mkCut true s20_Z),RE,RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D4 : BTree StP := BL []
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := levelEmpty
noncomputable def s20_G5x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s20_D5:=(BL s20_G5x0)
theorem s20_C5x0 : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LL s20_B s20_W s20_I4 s20_C5x0)
theorem s20_L : LowN true s20_R s20_T 6 := lowSearchT s20_B s20_I5 5 (rfl)
def s21_T : Nat := 0x3fee2a003fee2a003fee2a003fee2a
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0,3,1,4])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s21_B s20_B s20_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s21_t : Tabs := (1,0,s21_C.map (mkCut true s21_Z),RE,RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D5 : BTree StP := BL []
theorem s21_I5 : LevelNT true s21_T 5 s21_D5 := levelEmpty
noncomputable def s21_G6x0:=[([w0,w4,w1,w2,w5],[1])]
noncomputable def s21_D6:=(BL s21_G6x0)
theorem s21_C6x0 : K true s21_T s21_t 5 s21_D5 s21_G6x0 = true := rfl
theorem s21_I6 : LevelNT true s21_T 6 s21_D6 := (LL s21_B s21_W s21_I5 s21_C6x0)
theorem s21_L : LowN true s21_R s21_T 7 := lowSearchT s21_B s21_I6 48 (rfl)
def s22_T : Nat := 0x3ce03ce03ce03ce03ce03ce03ce03ce
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s22_B s8_B s8_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,0,s22_C.map (mkCut true s22_Z),RE,RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D3 : BTree StP := BL []
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := levelEmpty
noncomputable def s22_G4x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s22_D4:=(BL s22_G4x0)
theorem s22_C4x0 : K true s22_T s22_t 3 s22_D3 s22_G4x0 = true := rfl
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := (LL s22_B s22_W s22_I3 s22_C4x0)
theorem s22_L : LowN true s22_R s22_T 5 := lowSearchT s22_B s22_I4 5 (rfl)
def s23_T : Nat := 0x7a007a007a007a007a007a007a007a0
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s23_B s1_B s1_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s23_t : Tabs := (1,0,s23_C.map (mkCut true s23_Z),RE,RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D4 : BTree StP := BL []
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := levelEmpty
noncomputable def s23_G5x0:=[([w0,w4,w1,w2],[1])]
noncomputable def s23_D5:=(BL s23_G5x0)
theorem s23_C5x0 : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := rfl
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LL s23_B s23_W s23_I4 s23_C5x0)
theorem s23_L : LowN true s23_R s23_T 6 := lowSearchT s23_B s23_I5 5 (rfl)
def s24_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := []
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  intro s hs; cases hs
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s24_t : Tabs := (0,7,s24_C.map (mkCut true s24_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D0 : BTree StP := BL []
theorem s24_I0 : LevelNT true s24_T 0 s24_D0 := levelEmpty
noncomputable def s24_G1x0:=[([w160,w1],[1,3]),([w4,w124],[1,3,2])]
noncomputable def s24_D1:=(BL s24_G1x0)
theorem s24_C1x0 : K true s24_T s24_t 0 s24_D0 s24_G1x0 = true := rfl
theorem s24_I1 : LevelNT true s24_T 1 s24_D1 := (LL s24_B s24_W s24_I0 s24_C1x0)
noncomputable def s24_G2x0:=[([w18,w4,w1],[2,3,1,5,0]),([w4,w1,w27],[2,3,4]),([w4,w61,w1],[4,5,2]),([w45,w4,w1],[4,5,3,1,0])]
noncomputable def s24_D2:=(BL s24_G2x0)
set_option maxHeartbeats 0 in theorem s24_C2x0 : K true s24_T s24_t 1 s24_D1 s24_G2x0 = true := rfl
theorem s24_I2 : LevelNT true s24_T 2 s24_D2 := (LL s24_B s24_W s24_I1 s24_C2x0)
noncomputable def s24_G3x0:=[([w0,w4,w1],[1,2,6,4,7,0])]
noncomputable def s24_D3:=(BL s24_G3x0)
theorem s24_C3x0 : K true s24_T s24_t 2 s24_D2 s24_G3x0 = true := rfl
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := (LL s24_B s24_W s24_I2 s24_C3x0)
theorem s24_L : LowN true s24_R s24_T 4 := lowSearchT s24_B s24_I3 63 (rfl)
def s25_T : Nat := 0x88fa88fa88fa88fa88fa88fa88fa88fa
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := []
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  intro s hs; cases hs
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s25_t : Tabs := (0,7,s25_C.map (mkCut true s25_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (4,0)) (RL (6,14)))) (RN (RN (RL (11,14)) (RL (1,9))) (RL (11,10)))),RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D2 : BTree StP := BL []
theorem s25_I2 : LevelNT true s25_T 2 s25_D2 := levelEmpty
noncomputable def s25_G3x0:=[([w0,w4,w1,w2],[1,3,4,6,7,5,2])]
noncomputable def s25_D3:=(BL s25_G3x0)
theorem s25_C3x0 : K true s25_T s25_t 2 s25_D2 s25_G3x0 = true := rfl
theorem s25_I3 : LevelNT true s25_T 3 s25_D3 := (LL s25_B s25_W s25_I2 s25_C3x0)
theorem s25_L : LowN true s25_R s25_T 4 := lowSearchT s25_B s25_I3 5 (rfl)
def s26_T : Nat := 0xacecacecacecacecacecacecacecacec
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := []
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  intro s hs; cases hs
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s26_t : Tabs := (0,9,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RN (RL (2,1)) (RL (13,9))) (RL (5,1))) (RN (RL (11,14)) (RL (2,4)))) (RN (RN (RL (2,0)) (RL (13,12))) (RN (RL (5,4)) (RL (10,8))))),RE)
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s26_D2 : BTree StP := BL []
theorem s26_I2 : LevelNT true s26_T 2 s26_D2 := levelEmpty
noncomputable def s26_G3x0:=[([w0,w4,w1,w2],[2,4,5,6,8,9,1,3,7])]
noncomputable def s26_D3:=(BL s26_G3x0)
theorem s26_C3x0 : K true s26_T s26_t 2 s26_D2 s26_G3x0 = true := rfl
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := (LL s26_B s26_W s26_I2 s26_C3x0)
theorem s26_L : LowN true s26_R s26_T 4 := lowSearchT s26_B s26_I3 5 (rfl)
def stop_T : Nat := 0x1d3f193b55ff50f01d3f193b55ff50f0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,12,13),(1,32,34),(2,0,4),(3,5,13),(4,0,16),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,8,[5,1,0,3,2]),(0xff00ff00ff00ff00ff00ff00ff00ff00,8,[4,5,1,0,2]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[4,5,1,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[5,1,4,0,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[4,0,2,5,1]),(0xcccccccccccccccccccccccccccccccc,7,[4,0,3,5,2]),(0xf0000000f0000000f0000000f00,4,[5,0,1]),(0x88888888888888888888888888888888,5,[4,5,3,2]),(0xcccc0000cccc0000cccc0000cccc,6,[0,3,5,2]),(0xaaaa0000aaaa0000aaaa0000aaaa,6,[5,1,3,2]),(0x550055005500550055005500550055,5,[4,2,5,1]),(0x55005500550055005500550055005500,5,[4,2,5,1]),(0x880088008800880088008800880088,4,[4,2,5]),(0x44004400440044004400440044004400,3,[4,2,5]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[5,1,4,3]),(0x55000000550000005500000055,3,[2,5,1]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,4,[5,4,0,3])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s5_B s5_L rfl,mkSlice (w:=8) stop_B s6_B s6_L rfl,mkSlice (w:=1) stop_B s10_B s10_L rfl,mkSlice (w:=0) stop_B s13_B s13_L rfl,mkSlice (w:=0) stop_B s19_B s19_L rfl,mkSlice (w:=2) stop_B s21_B s21_L rfl,mkSlice (w:=8) stop_B s2_B s2_L rfl,mkSlice (w:=3) stop_B s22_B s22_L rfl,mkSlice (w:=2) stop_B s23_B s23_L rfl,mkSlice (w:=1) stop_B s9_B s9_L rfl,mkSlice (w:=0) stop_B s15_B s15_L rfl,mkSlice (w:=8) stop_B s15_B s15_L rfl,mkSlice (w:=3) stop_B s24_B s24_L rfl,mkSlice (w:=10) stop_B s3_B s3_L rfl,mkSlice (w:=1) stop_B s25_B s25_L rfl,mkSlice (w:=0) stop_B s3_B s3_L rfl,mkSlice (w:=2) stop_B s26_B s26_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(2,0,1),(2,2,4)]))) (RN (RL (0,[(0,2,3),(1,0,4),(0,6,1)])) (RL (0,[(0,2,3),(0,0,2),(0,0,1)])))) (RN (RN (RL (1,[(0,1,2),(1,1,4)])) (RL (1,[(3,1,2)]))) (RN (RL (0,[(0,2,3),(3,0,1)])) (RL (0,[(2,1,4),(3,5,0),(0,0,1)]))))) (RN (RN (RN (RL (5,[])) (RL (6,[(0,0,1),(2,0,2)]))) (RN (RL (2,[(1,0,4)])) (RL (1,[(0,1,2),(1,4,5),(2,1,4)])))) (RN (RN (RL (2,[(0,1,2),(1,1,4)])) (RL (0,[(0,2,3),(2,0,1),(0,0,2)]))) (RL (1,[(2,2,4),(3,5,1),(0,1,2),(1,0,4)]))))) (RN (RN (RN (RN (RL (3,[(0,3,4),(0,0,1)])) (RL (0,[(0,2,3),(1,0,4)]))) (RN (RL (1,[(0,1,2),(2,1,2),(1,6,4)])) (RL (0,[(0,2,3),(2,2,4),(3,6,0)])))) (RN (RN (RL (4,[(0,3,4),(1,0,2)])) (RL (1,[(3,1,2),(1,5,4)]))) (RN (RL (5,[(2,3,4),(3,5,2)])) (RL (0,[(3,0,2)]))))) (RN (RN (RN (RL (6,[(2,0,2)])) (RL (1,[(1,0,4)]))) (RN (RL (3,[(0,3,4),(0,0,3)])) (RL (1,[(2,2,4),(0,1,2),(1,1,4)])))) (RN (RN (RL (2,[(1,0,1),(0,1,2)])) (RL (0,[(0,2,3),(2,0,1)]))) (RL (1,[(0,1,2),(1,3,5)])))))) (RN (RN (RN (RN (RN (RL (14,[])) (RL (0,[(0,2,3),(1,2,4),(3,6,0)]))) (RN (RL (3,[(0,0,3),(2,0,1)])) (RL (0,[(0,0,1),(2,2,4)])))) (RN (RN (RL (4,[(0,3,4),(1,0,2),(3,2,3)])) (RL (1,[(2,1,2),(1,0,4),(2,1,4)]))) (RN (RL (0,[(3,0,1),(2,0,4)])) (RL (1,[(2,2,4),(1,5,1)]))))) (RN (RN (RN (RL (5,[(2,3,4)])) (RL (1,[(2,1,4)]))) (RN (RL (4,[(3,2,3)])) (RL (1,[(2,2,4),(1,1,4)])))) (RN (RN (RL (2,[(1,1,4),(0,5,2)])) (RL (2,[(1,0,1),(1,5,4),(3,3,6)]))) (RL (0,[(2,0,1),(1,0,4)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,0,4),(2,5,1)]))) (RN (RL (3,[(3,0,3)])) (RL (0,[(0,1,2)])))) (RN (RN (RL (4,[(3,2,4),(1,0,2)])) (RL (1,[(0,1,2),(3,1,2)]))) (RL (0,[(0,0,1),(2,3,5)])))) (RN (RN (RN (RL (4,[(0,3,4)])) (RL (1,[(3,1,2),(1,1,4)]))) (RN (RL (5,[(2,2,3)])) (RL (0,[(0,0,1),(3,4,5),(1,0,4)])))) (RN (RN (RL (2,[(1,1,4)])) (RL (2,[(0,1,2),(1,0,1),(1,6,4),(3,3,7)]))) (RL (0,[(0,2,3),(0,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (4,[(2,3,4),(1,0,2)]))) (RN (RL (2,[(2,1,4)])) (RL (0,[(0,2,3),(0,0,2),(3,6,1)])))) (RN (RN (RL (1,[(0,1,2),(1,0,4)])) (RL (0,[(3,0,1)]))) (RN (RL (5,[(2,2,3),(1,0,4)])) (RL (1,[(3,1,2),(2,5,4)]))))) (RN (RN (RN (RL (5,[(1,0,4),(2,3,4)])) (RL (1,[(1,0,4),(1,1,5),(3,3,6)]))) (RN (RL (0,[(0,0,1),(2,0,1),(2,6,4)])) (RL (2,[(0,1,2),(1,0,5)])))) (RN (RN (RL (0,[(0,0,1),(2,5,4)])) (RL (0,[(0,0,2),(1,5,4)]))) (RL (1,[(2,2,4),(3,5,1),(0,1,2),(1,0,6)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (2,[(1,0,1),(1,5,4)]))) (RN (RL (12,[])) (RL (0,[(2,2,4)])))) (RN (RN (RL (0,[(0,1,2),(0,0,1)])) (RL (8,[(0,1,3)]))) (RL (0,[(3,0,1),(1,5,4)])))) (RN (RN (RN (RL (10,[(0,2,3)])) (RL (0,[(0,0,1),(1,0,4),(3,5,6)]))) (RN (RL (7,[(1,0,1)])) (RL (1,[(2,2,4),(0,1,2)])))) (RN (RN (RL (4,[(0,3,4),(1,2,3)])) (RL (1,[(2,1,2)]))) (RL (0,[(0,2,3),(0,0,1),(0,2,6)])))))) (RN (RN (RN (RN (RN (RL (3,[(0,0,1)])) (RL (4,[(1,2,3),(0,5,4)]))) (RN (RL (3,[(0,3,4),(0,0,3),(2,0,1)])) (RL (0,[(0,2,3),(2,2,4)])))) (RN (RN (RL (6,[(0,0,1)])) (RL (1,[(0,1,2),(1,1,4),(3,5,6)]))) (RN (RL (0,[(3,0,2),(3,5,1)])) (RL (0,[(2,0,1),(3,0,2)]))))) (RN (RN (RN (RL (2,[(0,1,2)])) (RL (1,[(0,1,2),(1,0,4),(1,1,6),(3,3,7)]))) (RN (RL (3,[(0,3,4),(0,0,3),(1,6,2)])) (RL (1,[(2,2,4),(1,0,4)])))) (RN (RN (RL (7,[(1,1,2)])) (RL (0,[(0,2,3),(1,2,4)]))) (RL (4,[(3,2,4)]))))) (RN (RN (RN (RN (RL (11,[(1,0,1)])) (RL (0,[(2,0,4),(1,0,4)]))) (RN (RL (1,[(1,1,4),(0,5,2)])) (RL (1,[(0,1,2),(3,4,5),(1,1,4)])))) (RN (RN (RL (2,[(0,1,2),(1,0,4)])) (RL (0,[(0,0,1),(2,0,4),(1,0,4)]))) (RL (1,[(2,2,4),(3,5,1),(0,1,2)])))) (RN (RN (RN (RL (8,[])) (RL (1,[(3,1,2),(1,0,4),(2,1,4)]))) (RN (RL (0,[(0,1,2),(0,2,3)])) (RL (0,[(2,1,4),(3,5,0)])))) (RN (RN (RL (0,[(0,0,1),(1,4,5)])) (RL (0,[(0,2,3),(2,1,4)]))) (RL (2,[(0,1,2),(1,0,1),(1,6,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (13,[])) (RL (1,[(2,1,2),(1,0,4)]))) (RN (RL (4,[(0,3,4),(3,2,3)])) (RL (0,[(0,2,3),(0,0,2),(1,6,4)])))) (RN (RN (RL (3,[(0,0,1),(3,5,4)])) (RL (0,[(2,0,1)]))) (RN (RL (3,[(0,0,3),(1,5,2)])) (RL (1,[(2,2,4),(3,5,1)]))))) (RN (RN (RN (RL (1,[(0,1,2)])) (RL (1,[(2,1,4),(3,5,2)]))) (RN (RL (0,[(1,0,4),(0,5,1)])) (RL (0,[(0,0,1),(2,2,5)])))) (RN (RN (RL (2,[(0,1,2),(2,1,4)])) (RL (0,[(0,0,1),(0,0,2)]))) (RL (3,[(0,3,4),(0,1,3)]))))) (RN (RN (RN (RN (RL (11,[(0,2,3)])) (RL (0,[(0,2,3),(2,0,4)]))) (RN (RL (10,[(1,0,1)])) (RL (0,[(2,2,4),(1,5,0)])))) (RN (RN (RL (0,[(0,1,2),(0,2,3),(0,0,1)])) (RL (0,[(0,0,1),(1,1,4)]))) (RN (RL (0,[(0,0,1),(2,3,5),(2,0,4)])) (RL (0,[(3,0,2),(1,5,4)]))))) (RN (RN (RN (RL (4,[])) (RL (1,[(0,1,2),(1,1,4),(3,5,6),(1,0,7)]))) (RN (RL (8,[(2,2,3)])) (RL (1,[(2,2,4),(0,1,2),(1,0,4)])))) (RN (RN (RL (3,[(0,3,4),(2,0,1)])) (RL (4,[(2,3,4)]))) (RL (0,[(0,2,3),(0,0,1),(1,5,6)])))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (0,[(0,0,2)]))) (RN (RL (0,[(2,0,4)])) (RL (0,[(0,2,3),(0,0,1),(2,2,4)])))) (RN (RN (RL (2,[(0,1,2),(1,0,4),(2,1,4)])) (RL (1,[(2,1,2),(1,1,4)]))) (RN (RL (0,[(0,0,1),(2,3,5),(2,2,6)])) (RL (0,[(2,1,4)]))))) (RN (RN (RN (RL (1,[(0,1,2),(1,0,4),(2,1,4)])) (RL (1,[(1,0,4),(2,1,4)]))) (RN (RL (1,[(0,1,2),(0,3,5)])) (RL (0,[(1,2,4),(3,5,1)])))) (RN (RN (RL (4,[(3,2,3),(1,0,2)])) (RL (0,[(0,2,3),(1,1,4)]))) (RL (0,[(0,2,3),(1,2,4),(3,6,1)]))))) (RN (RN (RN (RN (RL (5,[(1,3,4)])) (RL (1,[(1,1,4),(2,1,4)]))) (RN (RL (1,[(0,1,2),(2,1,4)])) (RL (1,[(2,2,4)])))) (RN (RN (RL (0,[(0,0,1),(1,0,4)])) (RL (0,[(0,0,1),(3,0,1)]))) (RL (0,[(0,0,1)])))) (RN (RN (RN (RL (3,[(2,0,1)])) (RL (1,[(3,1,2),(2,1,4)]))) (RN (RL (12,[(1,0,1)])) (RL (1,[(2,2,4),(3,5,1),(1,0,6)])))) (RN (RN (RL (3,[(3,0,3),(2,0,1)])) (RL (0,[(0,2,3),(0,0,1),(1,2,4)]))) (RL (9,[(2,0,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (16,[])) (RL (0,[(2,0,1),(2,0,4)]))) (RN (RL (0,[(1,0,4),(3,5,1)])) (RL (0,[(0,2,3)])))) (RN (RN (RL (1,[])) (RL (0,[(2,0,1),(1,2,4)]))) (RN (RL (0,[(3,0,1),(1,0,4)])) (RL (0,[(2,1,4),(1,5,0)]))))) (RN (RN (RN (RL (7,[(1,0,3)])) (RL (1,[(1,1,4),(3,2,5)]))) (RN (RL (1,[(0,1,2),(2,5,4)])) (RL (0,[(2,1,4),(1,0,4)])))) (RN (RN (RL (3,[(0,3,4)])) (RL (0,[(0,0,2),(3,5,1)]))) (RL (9,[(0,0,1),(2,0,3)]))))) (RN (RN (RN (RN (RL (6,[(0,0,2)])) (RL (0,[(1,0,4)]))) (RN (RL (1,[(0,1,2),(2,5,4),(1,0,4)])) (RL (0,[(0,2,3),(2,2,4),(3,6,1)])))) (RN (RN (RL (5,[(1,0,4)])) (RL (1,[(1,0,4),(2,1,4),(3,6,2)]))) (RL (0,[(0,0,1),(2,3,5),(1,0,4)])))) (RN (RN (RN (RL (3,[(3,0,1)])) (RL (1,[(2,1,2),(2,1,4)]))) (RN (RL (1,[(0,1,2),(1,4,5)])) (RL (0,[(0,0,1),(2,1,4)])))) (RN (RN (RL (3,[(3,0,3),(3,5,1)])) (RL (4,[(3,3,4)]))) (RL (0,[(0,2,3),(0,0,1)])))))) (RN (RN (RN (RN (RN (RL (15,[])) (RL (4,[(1,2,3)]))) (RN (RL (2,[(0,1,2),(2,3,5)])) (RL (0,[(2,2,4),(3,5,0)])))) (RN (RN (RL (0,[(0,2,3),(0,0,1),(2,0,4)])) (RL (1,[(3,1,2),(1,5,4),(1,0,4)]))) (RN (RL (0,[(0,0,1),(2,0,1),(1,6,4)])) (RL (0,[(0,0,1),(3,0,2)]))))) (RN (RN (RN (RL (9,[])) (RL (1,[(1,1,4)]))) (RN (RL (3,[(0,0,3)])) (RL (0,[(2,1,4),(0,0,1),(1,0,4)])))) (RN (RN (RL (0,[])) (RL (0,[(0,2,3),(2,0,1),(1,2,4)]))) (RL (2,[(0,1,2),(1,3,5)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(0,0,1),(1,2,4)]))) (RN (RL (2,[(1,0,4),(2,1,4)])) (RL (0,[(0,0,1),(2,0,4),(1,4,5)])))) (RN (RN (RL (0,[(0,2,3),(0,0,1),(1,0,4)])) (RL (1,[(0,1,2),(1,1,4),(2,1,4)]))) (RL (0,[(0,0,1),(0,2,5)])))) (RN (RN (RN (RL (0,[(0,0,1),(2,0,4)])) (RL (1,[(3,1,2),(1,0,4)]))) (RN (RL (0,[(0,2,3),(2,0,1),(2,2,4)])) (RL (1,[(2,2,4),(3,5,1),(1,0,4)])))) (RN (RN (RL (4,[(1,0,2)])) (RL (0,[(2,0,1),(0,0,2)]))) (RL (3,[(0,1,3)])))))))))
def stop_t : Tabs := (234,105,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (12,13)) (RL (26,27))) (RN (RL (37,38)) (RL (35,2)))) (RN (RN (RL (50,46)) (RL (50,2))) (RL (32,8)))) (RN (RN (RN (RL (50,34)) (RL (33,0))) (RN (RL (36,38)) (RL (48,38)))) (RN (RN (RL (23,39)) (RL (37,3))) (RL (14,39))))) (RN (RN (RN (RN (RL (37,39)) (RL (40,8))) (RN (RL (17,3)) (RL (20,38)))) (RN (RN (RL (32,10)) (RL (17,1))) (RL (12,8)))) (RN (RN (RN (RL (24,25)) (RL (35,1))) (RL (51,46))) (RN (RN (RL (19,3)) (RL (36,39))) (RL (14,34)))))) (RN (RN (RN (RN (RN (RL (35,34)) (RL (43,42))) (RN (RL (12,10)) (RL (35,11)))) (RN (RN (RL (35,3)) (RL (16,1))) (RL (59,57)))) (RN (RN (RN (RL (16,0)) (RL (32,1))) (RL (32,0))) (RN (RN (RL (14,38)) (RL (59,41))) (RL (44,38))))) (RN (RN (RN (RN (RL (33,41)) (RL (36,34))) (RN (RL (43,41)) (RL (4,1)))) (RN (RN (RL (14,15)) (RL (37,45))) (RL (24,10)))) (RN (RN (RN (RL (7,3)) (RL (18,34))) (RL (16,3))) (RN (RN (RL (7,39)) (RL (7,38))) (RL (44,45))))))) (RN (RN (RN (RN (RN (RN (RL (4,0)) (RL (56,41))) (RN (RL (52,54)) (RL (51,55)))) (RN (RN (RL (32,2)) (RL (6,39))) (RL (18,3)))) (RN (RN (RN (RL (50,54)) (RL (40,34))) (RL (32,9))) (RN (RN (RL (7,15)) (RL (48,34))) (RL (6,34))))) (RN (RN (RN (RN (RL (32,34)) (RL (5,1))) (RN (RL (6,38)) (RL (4,38)))) (RN (RN (RL (40,41)) (RL (51,54))) (RL (43,47)))) (RN (RN (RN (RL (50,42)) (RL (32,38))) (RL (19,27))) (RN (RN (RL (33,3)) (RL (22,39))) (RL (53,54)))))) (RN (RN (RN (RN (RN (RL (5,13)) (RL (59,47))) (RN (RL (50,57)) (RL (26,34)))) (RN (RN (RL (17,25)) (RL (22,54))) (RL (36,0)))) (RN (RN (RN (RL (16,8)) (RL (43,15))) (RL (51,39))) (RN (RN (RL (30,38)) (RL (58,42))) (RL (30,39))))) (RN (RN (RN (RN (RL (35,39)) (RL (26,54))) (RN (RL (22,38)) (RL (50,39)))) (RN (RN (RL (33,1)) (RL (17,2))) (RL (19,55)))) (RN (RN (RN (RL (35,41)) (RL (6,2))) (RL (7,13))) (RN (RN (RL (59,27)) (RL (23,38))) (RL (36,8)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0:=[([w43,w8,w6,w10],[1,3,13,6,2,36,32,110,106]),([w142,w0,w6,w1],[16,34,4,12,3,8,10]),([w76,w8,w6,w10],[1,3,13,6,2,36,32,110,106]),([w9,w8,w6,w28],[1,21,6,5,3,42,36,22,106]),([w9,w8,w6,w82],[1,5,22,6,2,3,36])]
noncomputable def stop_D3:=(BL stop_G3x0)
set_option maxHeartbeats 0 in theorem stop_C3x0 : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LL stop_B stop_W stop_I2 stop_C3x0)
noncomputable def stop_G4x0:=[([w8,w6,w1,w28,w3],[1,6,21,5,13,3,36,22,42,28,2,8,106,0]),([w43,w8,w4,w3,w10],[1,6,3,12,13,7,23,28,2,15,64,0]),([w106,w0,w6,w1,w7],[4,6,21,5,3,16,45,17,14,8,294])]
noncomputable def stop_G4x1:=[([w17,w0,w6,w23,w7],[3,17,1,2,4,5,32,21,35,22,6,14,8]),([w9,w8,w4,w7,w81],[7,5,39,14,2,1,19,22,113,108]),([w43,w16,w8,w1,w3],[13,39,5,28,32,1,8,21]),([w12,w8,w78,w7,w3],[1,5,2,28,17,19,22,16,23,107,110]),([w76,w8,w6,w1,w3],[13,3,2,12,22,6,1,8,36,5,28,21,0]),([w8,w6,w1,w44,w10],[1,12,13,6,62,3,36,32,8,2,0]),([w107,w8,w6,w1,w5],[1,3,14,6,13,8,12,36,33,17,106]),([w33,w32,w8,w1,w5],[1,8,13,32,6,62,3,10,110]),([w9,w0,w6,w20,w7],[21,3,17,15,14,45,16,36,1,6,127]),([w9,w8,w6,w36,w5],[1,5,3,12,14,6,13,42,16,107,106,0]),([w4,w20,w1,w22,w3],[1,2,8,12,3,36,107,21])]
noncomputable def stop_G4x2:=[([w9,w8,w4,w28,w3],[1,5,3,7,6,28,110,32,23,22,0]),([w9,w66,w0,w6,w7],[30,6,5,2,21,15,8,3]),([w0,w6,w52,w23,w7],[1,5,10,3,2,4,22,32,6,14,21,35,8]),([w9,w0,w6,w2,w82],[1,5,4,6,22,8,2,21,18,28,35,0]),([w6,w20,w1,w22,w3],[2,8,12,3,1,107,42]),([w9,w32,w8,w6,w7],[21,1,2,3,6,33,22,45,8,36,127,110,0]),([w9,w0,w4,w20,w7],[17,3,16,4,2,14,45,21,19,36,15,6,108]),([w0,w35,w23,w2,w7],[1,5,2,4,10,3,32,22,19,28,8,61]),([w8,w19,w1,w22,w3],[23,2,21,13,8,5,3,12,42,107]),([w8,w19,w1,w63,w3],[4,2,12,21,5,8,3,36,13,1,42,107]),([w76,w0,w6,w2,w10],[1,8,4,13,6,2,12,5,28,32,35,110,106,0])]
noncomputable def stop_G4x3:=[([w9,w11,w8,w6,w7],[21,3,1,6,2,33,22,45,8,48,5,15,36]),([w9,w38,w6,w2,w7],[1,3,5,4,6,10,2,42,18,16,35]),([w56,w38,w6,w2,w7],[1,3,5,4,6,10,2,42,16,35,107]),([w8,w0,w6,w23,w7],[5,21,15,32,3,4,7,14,1,33,45,17]),([w13,w0,w20,w7,w3],[3,2,14,21,5,36,16,6,32,33,15,30,4]),([w56,w0,w6,w72,w7],[1,3,5,4,2,6,17,8,12,35,108,109]),([w9,w0,w119,w2,w7],[1,3,6,4,10,2,5,21,19,35,108]),([w9,w8,w6,w1,w80],[1,5,12,6,3,13,42,10,36,2,107,0]),([w13,w0,w6,w2,w53],[1,3,4,9,35,54,8,72,34,109]),([w9,w8,w6,w1,w22],[1,5,6,12,13,3,42,8,36,2,107,0]),([w12,w0,w20,w7,w3],[16,3,5,2,32,49,36,6,50,108,107])]
noncomputable def stop_G4x4:=[([w12,w0,w20,w5,w10],[16,3,5,14,12,2,36,6,50,24,19,107,108]),([w8,w0,w6,w1,w54],[5,2,14,51,3,4,20,1,33,15,17,106,108]),([w13,w0,w20,w5,w10],[3,14,12,2,5,36,16,6,33,47,15,20,107]),([w9,w0,w20,w26,w5],[21,3,14,8,12,2,5,33,15,47,121]),([w8,w0,w6,w1,w53],[51,8,34,10,4,19,3,1,20,107,106,0]),([w6,w20,w1,w44,w3],[2,8,12,3,1,107,42]),([w8,w4,w1,w129,w3],[1,2,62,28,8,23,22,6,21,3,106]),([w43,w8,w6,w1,w3],[13,3,2,12,1,21,6,8,36,42,5,28,0]),([w37,w9,w8,w6,w7],[21,7,6,1,39,5,30,15,14,2]),([w48,w9,w8,w6,w7],[1,6,7,2,5,3,14,45,16,110,0]),([w8,w19,w1,w128,w3],[1,2,33,8,12,22,3,36,13,107])]
noncomputable def stop_G4x5:=[([w9,w0,w6,w2,w28],[1,8,5,4,6,2,18,21,15,16,35,0]),([w17,w0,w6,w1,w54],[3,14,1,2,17,4,28,12,13,5,6,109]),([w8,w14,w4,w23,w7],[1,3,5,7,17,2,23,33,32,15,8,110]),([w43,w0,w6,w2,w10],[1,8,4,13,6,2,12,5,16,32,35,110,106,0]),([w8,w6,w1,w82,w3],[1,22,6,5,21,36,28,2,8,3,106,0]),([w0,w6,w1,w52,w54],[1,5,2,14,3,4,10,13,28,6,12,109]),([w0,w6,w1,w171,w53],[1,3,19,8,51,34,4,17,2,109,107]),([w17,w0,w6,w1,w53],[3,1,55,8,4,19,34,51,12,17,109]),([w13,w105,w0,w2,w7],[1,3,4,10,5,19,18,7,17,28,108])]
noncomputable def stop_G4x6:=[([w12,w8,w4,w28,w3],[1,2,28,46,32,49,106,6,22]),([w8,w6,w1,w22,w10],[1,12,13,6,5,3,36,32,8,2,0]),([w8,w6,w1,w63,w10],[4,12,6,13,5,3,36,1,32,8,2,0]),([w9,w0,w6,w2,w53],[1,3,4,2,10,51,34,9,7,35]),([w16,w8,w1,w28,w3],[1,7,3,8,6,5,32,21,22,2,28,106]),([w9,w8,w6,w1,w44],[1,33,12,6,3,13,42,8,36,2,107,0]),([w9,w8,w14,w6,w7],[1,21,3,5,2,7,6,45,8,16,0]),([w9,w8,w6,w79,w5],[1,5,3,12,6,14,13,42,36,107,106,0]),([w4,w20,w1,w44,w3],[1,2,8,12,3,36,107,21])]
noncomputable def stop_D4:=(BN (BN (BN (BL stop_G4x0) (BL stop_G4x1)) (BN (BL stop_G4x2) (BL stop_G4x3))) (BN (BL stop_G4x4) (BN (BL stop_G4x5) (BL stop_G4x6))))
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x1 : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x2 : K true stop_T stop_t 3 stop_D3 stop_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x3 : K true stop_T stop_t 3 stop_D3 stop_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x4 : K true stop_T stop_t 3 stop_D3 stop_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x5 : K true stop_T stop_t 3 stop_D3 stop_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x6 : K true stop_T stop_t 3 stop_D3 stop_G4x6 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LN (LN (LL stop_B stop_W stop_I3 stop_C4x0) (LL stop_B stop_W stop_I3 stop_C4x1)) (LN (LL stop_B stop_W stop_I3 stop_C4x2) (LL stop_B stop_W stop_I3 stop_C4x3))) (LN (LL stop_B stop_W stop_I3 stop_C4x4) (LN (LL stop_B stop_W stop_I3 stop_C4x5) (LL stop_B stop_W stop_I3 stop_C4x6))))
noncomputable def stop_G5x0:=[([w0,w19,w1,w2,w22,w3],[23,2,4,25,18,13,5,8,11,35,12,21,111,113,0]),([w105,w0,w6,w1,w2,w7],[3,1,4,10,9,69,19,7,21,99,81,8,209,108,0]),([w0,w19,w1,w2,w63,w3],[5,2,4,8,13,25,18,55,1,35,12,21,111,113,0]),([w8,w60,w6,w1,w5,w10],[13,12,4,6,3,8,14,10,5,16,2,106,176,0]),([w11,w8,w6,w1,w5,w10],[1,3,12,6,13,8,14,10,48,5,47,21,36,33,19,2,106]),([w48,w9,w8,w6,w1,w5],[1,6,12,7,5,14,3,10,16,13,2,106,110,0])]
noncomputable def stop_G5x1:=[([w8,w0,w6,w1,w7,w21],[6,4,3,5,7,21,1,16,17,14,45,30,19,8,145,232,0]),([w9,w32,w0,w6,w2,w7],[10,4,2,44,41,1,6,21,18,3,33,15,28,35,117,110,142,0]),([w9,w57,w0,w6,w2,w7],[30,4,10,2,15,6,3,21,1,94,67,28,41,35,110,142,127]),([w9,w17,w0,w6,w7],[17,1,3,2,69,7,5,6,4,14,30,15,142,127,0]),([w12,w8,w4,w1,w22,w3],[46,3,60,1,12,32,2,49,6,107,0]),([w15,w8,w4,w1,w22,w3],[23,2,12,13,8,3,15,49,107,42,106,115]),([w9,w0,w4,w2,w28,w3],[5,4,1,2,8,25,6,108,17,32,40,16,28,113,0]),([w9,w17,w0,w6,w5,w10],[1,14,7,11,3,8,13,4,5,6,18,12,35,56,109,108])]
noncomputable def stop_G5x2:=[([w8,w6,w1,w22,w3],[1,2,3,8,7,39,21,5,162,115,107,113,0]),([w0,w115,w4,w2,w7,w3],[1,4,2,25,3,10,6,9,108,5,16,18,28,107]),([w9,w8,w14,w4,w7,w3],[7,23,5,2,6,14,110,28,108,113,0]),([w37,w8,w6,w1,w7,w3],[1,7,39,5,21,30,19,2,17,14,12,295,0]),([w74,w0,w35,w2,w7,w3],[3,1,4,2,30,9,10,5,17,59,25,28,121,107,0]),([w12,w0,w35,w2,w7,w3],[3,1,5,4,2,10,40,9,17,28,108,109,107,0]),([w12,w0,w78,w2,w7,w3],[44,5,4,19,1,2,25,22,108,16,28,113,107,0])]
noncomputable def stop_G5x3:=[([w74,w0,w4,w2,w7,w3],[2,1,3,4,25,9,5,6,48,30,28,113,109,108,107,110]),([w13,w0,w4,w52,w7,w3],[3,1,2,14,4,5,25,6,19,18,53,28,108,109]),([w135,w0,w40,w2,w7,w3],[1,3,4,2,9,18,32,17,10,48,5,35,121]),([w18,w4,w20,w1,w5,w3],[16,24,1,12,3,2,10,14,107,36,15,50,110]),([w8,w14,w4,w1,w5,w64],[1,6,2,12,7,8,14,5,23,13,32,3,57,17,110,106]),([w14,w4,w20,w1,w5,w3],[16,8,1,12,2,14,3,107,36,22,24,21,17,0]),([w8,w14,w19,w1,w5,w3],[1,2,12,8,7,14,3,23,13,110,57,106,17,0]),([w9,w8,w0,w6,w4,w7],[17,2,24,4,3,28,15,7,26,1,6,143,108,0]),([w0,w6,w23,w2,w5,w10],[1,4,11,5,10,13,9,3,8,61,7,18,12,2,35,109]),([w12,w0,w40,w2,w7,w3],[1,3,5,4,10,2,9,32,25,17,53,108,109]),([w29,w0,w6,w122,w2,w7],[1,5,4,3,7,6,10,51,8,13,17,11,2,109])]
noncomputable def stop_G5x4:=[([w0,w20,w1,w26,w5,w3],[3,12,21,20,5,8,16,10,14,33,36,47,30,2,107,0]),([w12,w17,w0,w6,w7,w3],[1,3,17,2,14,4,7,5,6,18,19,109,108,0]),([w66,w0,w6,w1,w5,w10],[37,14,8,6,5,30,4,13,1,3,19,17,2,109,107]),([w17,w33,w0,w6,w1,w5],[3,14,1,8,4,18,19,32,12,6,13,56,11,17,109,178,0]),([w65,w12,w8,w4,w7,w3],[1,28,2,46,19,106,22,24,110]),([w32,w8,w6,w1,w5,w10],[1,12,8,13,14,3,10,6,36,33,2,138,110,0]),([w0,w4,w20,w1,w5,w10],[3,16,12,4,8,24,14,10,36,50,6,19,2,108,107,0]),([w12,w38,w4,w2,w7,w3],[1,3,4,2,25,10,5,32,43,6,17,107,48]),([w13,w17,w0,w6,w7,w3],[1,3,2,14,4,117,35,18,25,0])]
noncomputable def stop_G5x5:=[([w8,w6,w4,w1,w22,w3],[1,2,8,3,12,23,13,49,107,42,6,0]),([w0,w6,w23,w2,w7],[1,41,30,4,2,3,10,19,7,218,22,15,9,109,0]),([w16,w38,w1,w2,w7,w3],[7,1,4,3,5,6,32,25,18,2,47,9]),([w73,w9,w0,w6,w2,w7],[1,3,4,10,18,5,2,9,21,28,91,35,188,108,127,142]),([w15,w9,w0,w6,w2,w7],[1,4,2,3,5,6,23,26,15,10,17,9,16,53,109]),([w99,w8,w4,w1,w22,w3],[23,2,60,13,49,15,27,8,113,42,107]),([w13,w8,w0,w4,w7,w3],[2,5,4,3,14,7,68,28,6,19,1,48,33,15,60,21,113]),([w16,w0,w51,w2,w7,w3],[7,22,4,1,15,10,9,5,6,18,3,109]),([w29,w0,w6,w1,w2,w21],[1,4,3,5,7,6,37,55,8,81,2,108,109]),([w9,w11,w0,w6,w2,w7],[10,41,4,2,44,25,15,6,26,21,18,23,1,28,35,0]),([w8,w0,w34,w4,w7,w3],[2,28,24,26,7,15,3,1,6,39,5,17,110]),([w47,w9,w0,w6,w2,w7],[10,1,3,5,4,2,24,108,18,17,53,188,127,142,109])]
noncomputable def stop_G5x6:=[([w13,w0,w34,w2,w7,w3],[1,4,9,15,3,5,25,6,16,109,23,48,53,28]),([w12,w0,w118,w2,w7,w3],[1,6,5,3,4,2,25,32,108,16,15,23,53,52]),([w13,w0,w6,w52,w7,w3],[1,3,2,14,4,6,17,59,5,25,35,21,18,0]),([w8,w4,w1,w28,w3],[1,6,49,28,8,12,39,7,5,120,23,22,192,2,144,106,113,108,0]),([w9,w8,w0,w6,w5,w10],[12,4,3,14,10,5,20,6,7,8,1,16,47,2,15,72,106]),([w9,w0,w6,w2,w7,w21],[1,4,3,5,6,7,10,8,9,18,2,130,143,142,127,0]),([w56,w0,w6,w2,w7,w21],[1,4,3,5,6,7,117,10,221,130,0])]
noncomputable def stop_G5x7:=[([w15,w9,w8,w0,w4,w7],[2,4,3,17,15,26,7,5,6,19,28,45,14,1,110,114]),([w37,w9,w8,w4,w7,w3],[6,7,1,3,14,2,39,28,5,110,113,238,0]),([w48,w9,w8,w4,w7,w3],[1,6,2,7,14,39,5,110,3,28,0]),([w0,w6,w1,w2,w28,w3],[13,4,5,18,6,63,9,8,16,25,17,2,21,106,107,0]),([w29,w12,w0,w6,w2,w7],[10,1,3,7,5,4,24,2,108,9,17,29,109]),([w16,w8,w1,w62,w5,w3],[7,2,12,1,3,10,5,14,62,30,22,13,110,107]),([w16,w8,w1,w36,w5,w3],[7,12,13,8,3,5,27,6,1,62,21,45,76,14,106,107,0]),([w8,w14,w4,w1,w23,w5],[1,3,5,2,12,7,23,13,33,76,32,15,110,47,28,106,113,0]),([w57,w33,w0,w1,w2,w5],[8,4,6,37,19,3,20,32,34,10,1,56,67,11,106]),([w29,w13,w0,w6,w2,w7],[1,3,4,10,5,117,18,9,2,35]),([w17,w33,w0,w1,w5,w10],[4,3,14,1,6,34,13,8,19,109,12,18,17,56,11]),([w9,w0,w4,w2,w7,w81],[19,5,4,1,2,39,10,25,6,17,15,108,53,0])]
noncomputable def stop_G5x8:=[([w12,w8,w4,w36,w5,w3],[46,12,27,1,2,14,49,8,106,76,42,110,0]),([w0,w6,w1,w2,w44,w10],[1,4,11,6,13,20,34,9,33,8,27,32,2,0]),([w8,w4,w1,w36,w28,w3],[1,28,6,49,5,13,23,42,113,111,144]),([w8,w4,w1,w22,w28,w3],[23,6,60,49,5,13,113,42,8,144]),([w9,w33,w0,w6,w2,w5],[1,4,8,11,3,2,56,9,7,13,72,12,114,109,0]),([w9,w0,w34,w6,w2,w7],[1,25,4,6,2,3,7,9,23,26,15,16,109]),([w9,w8,w14,w6,w1,w5],[1,5,12,3,7,6,14,2,8,16,13,107,106,0]),([w9,w17,w0,w6,w4,w7],[1,3,17,2,24,7,14,4,6,109,108])]
noncomputable def stop_G5x9:=[([w9,w16,w8,w0,w7,w3],[2,5,4,7,3,14,6,17,45,19,1,15,28,60,114]),([w43,w0,w4,w2,w3,w10],[1,6,8,4,11,25,2,15,20,23,40,16,28,52,0]),([w38,w6,w1,w2,w7,w21],[4,1,3,5,6,7,30,16,8,42,69,47,250,0]),([w9,w0,w6,w1,w2,w80],[66,5,4,9,1,6,18,2,10,16,35,12,107,106,110,0]),([w8,w0,w4,w1,w54,w3],[5,2,28,4,3,7,19,17,1,48,33,15,106,111,108,0]),([w9,w8,w0,w6,w7],[21,68,5,2,39,3,4,7,14,143,142,1,6,0])]
noncomputable def stop_G5x10:=[([w9,w0,w6,w1,w2,w22],[66,5,4,6,1,9,18,2,8,16,35,12,107,106,0]),([w0,w6,w1,w2,w53,w3],[1,3,8,9,4,11,7,34,51,10,109,107,0]),([w18,w6,w20,w1,w5,w3],[12,3,10,2,14,1,7,36,16,15,47,21,30,107]),([w8,w4,w1,w22,w3,w10],[1,6,13,60,5,8,110,23,7,61,2,108,32,107,0]),([w14,w6,w20,w1,w5,w3],[8,12,2,14,3,42,107,36,16,22,30,17,106,0]),([w8,w4,w1,w63,w3,w10],[6,4,12,13,60,5,8,108,36,7,61,2,32,107,0]),([w0,w6,w1,w2,w54,w3],[1,9,3,4,10,2,7,11,5,51,106,109]),([w0,w6,w95,w2,w7,w3],[3,1,4,10,15,9,5,30,6,74,25,17,21,107,109]),([w13,w33,w0,w2,w5,w3],[1,4,11,3,34,9,2,7,54,8,13,12,109,121]),([w0,w6,w1,w72,w7,w21],[1,3,5,4,6,7,42,30,19,8,69,12,108,0]),([w13,w17,w0,w4,w7,w3],[3,1,2,14,4,5,25,6,19,53,28,18,108,109])]
noncomputable def stop_G5x11:=[([w12,w8,w0,w6,w7,w3],[17,2,4,3,14,5,7,49,46,45,1,33,24,19,110,106,0]),([w17,w0,w6,w1,w7,w21],[3,1,4,7,6,5,69,30,19,8,211,108]),([w8,w6,w1,w79,w5,w3],[1,12,22,6,62,21,8,3,36,13,45,14,107,106,0]),([w13,w8,w0,w6,w7,w3],[2,4,3,14,7,68,17,5,1,33,15,21,30,28,110,0]),([w0,w6,w51,w2,w5,w10],[1,37,4,8,9,3,15,6,107,5,16,56,7,12]),([w13,w0,w6,w23,w2,w7],[1,4,2,3,9,18,5,10,22,59,21,35,109,218,124,0]),([w0,w157,w1,w2,w5,w10],[22,37,5,4,20,19,8,3,11,10,2,9,109,107])]
noncomputable def stop_G5x12:=[([w33,w8,w0,w6,w1,w5],[12,8,4,3,20,32,21,19,10,1,47,72,106,110,0]),([w76,w0,w6,w1,w2,w3],[1,4,9,2,11,5,22,6,18,8,74,25,35,21,107,106,0]),([w107,w0,w6,w1,w2,w5],[4,11,1,6,8,13,20,9,10,33,41,27,109,106,0]),([w8,w14,w6,w1,w7,w3],[1,7,5,6,3,21,17,14,16,45,30,28,2,12,0]),([w0,w6,w20,w1,w5,w10],[3,12,8,14,20,4,16,10,36,47,21,30,6,32,2,138,0]),([w9,w0,w6,w36,w2,w5],[8,5,9,1,2,4,6,11,13,107,16,35,12,0]),([w43,w16,w0,w1,w2,w3],[4,1,39,25,5,32,11,2,8,18,15,40,35,113,107,106,0]),([w33,w32,w0,w1,w2,w5],[8,4,6,10,1,20,34,32,19,13,3,110,0]),([w90,w6,w1,w2,w7,w21],[4,1,3,6,5,7,18,16,19,8,30,221,256]),([w0,w6,w39,w2,w5,w10],[1,4,8,9,5,13,20,11,6,3,16,10,2,109]),([w0,w34,w6,w2,w7,w3],[1,4,2,10,3,9,7,6,23,5,48,15,16,109,114])]
noncomputable def stop_G5x13:=[([w8,w14,w6,w1,w5,w10],[1,12,6,13,3,8,14,10,5,7,16,30,2,176,0]),([w38,w6,w1,w2,w7,w3],[1,3,4,5,18,6,10,9,16,25,17,2,42,47,107,0]),([w0,w34,w6,w2,w5,w10],[1,4,8,9,6,15,3,13,10,11,20,5,48,16,109]),([w9,w0,w4,w2,w7,w97],[1,5,10,4,2,25,3,51,19,22,17,15,108,53]),([w8,w0,w4,w39,w7,w3],[6,15,28,24,4,5,7,12,3,1,16,113,110]),([w8,w0,w40,w1,w7,w3],[21,5,4,3,7,28,17,12,1,16,45,47,60,2,113,110,106]),([w43,w0,w6,w1,w2,w3],[1,4,9,2,11,5,18,6,8,15,63,16,25,35,21,107,106,0]),([w0,w6,w51,w2,w7,w3],[22,4,10,15,9,1,3,5,18,16,6,25,17,21,107,114]),([w24,w9,w0,w6,w2,w7],[7,2,10,22,4,5,15,6,30,1,25,44,18,3,16]),([w13,w0,w6,w1,w2,w54],[1,4,11,3,9,2,5,109,10,13,28,12,220,124,0])]
noncomputable def stop_G5x14:=[([w9,w8,w4,w36,w5,w3],[7,5,3,12,13,14,2,6,23,27,110,0]),([w0,w6,w20,w1,w7,w3],[3,17,12,14,21,20,16,36,45,47,30,32,4,7,2,140,113,0]),([w13,w8,w0,w6,w5,w10],[12,4,3,14,20,54,10,5,1,33,47,2,15,72,110,106,0]),([w37,w9,w0,w6,w2,w7],[10,6,4,30,39,7,1,2,22,15,88,5,0]),([w48,w9,w0,w6,w2,w7],[6,4,2,7,5,1,10,30,22,75,18,15,16,110,145,0]),([w0,w6,w1,w2,w53,w10],[1,9,4,3,55,8,20,13,34,51,10,109,0]),([w0,w6,w39,w2,w7,w3],[1,3,4,10,11,7,9,5,6,16,2,109,114]),([w12,w8,w0,w6,w5,w10],[10,12,4,3,14,46,5,2,8,1,33,50,19,106,110,0]),([w14,w0,w4,w23,w2,w7],[41,4,2,10,5,7,1,32,15,22,110,19,48,8,0]),([w24,w0,w4,w23,w2,w7],[5,4,15,7,2,22,3,10,1,25,19,48,8,110,0]),([w13,w33,w0,w2,w5,w10],[1,4,11,3,20,9,13,54,8,34,5,2,121,109]),([w0,w119,w1,w2,w7,w3],[13,5,4,19,3,10,9,11,1,17,2,21,108,109,107,0])]
noncomputable def stop_G5x15:=[([w11,w8,w19,w1,w5,w3],[1,2,12,3,21,62,8,26,13,14,47,57,42,17,106]),([w8,w116,w6,w1,w5,w3],[1,14,10,2,12,13,115,67,16,42,107]),([w9,w32,w8,w6,w1,w5],[1,12,33,3,6,14,2,13,42,8,36,107,106,127,110,0]),([w9,w0,w4,w20,w1,w5],[3,14,16,4,24,15,12,2,107,8,36,50,6,108,0]),([w106,w0,w4,w1,w7,w3],[4,6,3,28,5,32,14,17,108,16,45,8,100,286,0]),([w109,w8,w19,w1,w5,w3],[1,2,12,21,8,26,14,3,13,57,42,62,17,118,107,0]),([w0,w6,w95,w2,w5,w10],[1,37,4,8,9,3,15,5,6,107,27,56,54,12]),([w9,w77,w0,w6,w2,w7],[5,4,2,6,7,15,10,22,30,86,18,1,3,16]),([w9,w14,w0,w6,w2,w7],[10,5,4,2,6,44,7,1,18,22,89,15,16,0]),([w9,w66,w0,w6,w1,w5],[14,6,5,37,15,30,2,107,8,3,0]),([w11,w6,w20,w1,w5,w3],[3,15,12,8,14,1,21,160,36,2,17,111]),([w8,w60,w19,w1,w5,w3],[13,21,2,12,3,8,4,14,16,42,57,107,17,110,0])]
noncomputable def stop_G5x16:=[([w9,w11,w8,w6,w1,w5],[1,14,6,3,21,15,12,13,33,42,8,48,5,2,47,36,106,0]),([w12,w0,w6,w2,w7,w21],[1,4,10,3,5,9,43,108,17,8,24,19,7,69,2,109]),([w58,w8,w4,w1,w7,w3],[1,24,28,17,12,23,22,3,39,5,6,45,2,107]),([w16,w8,w14,w1,w7,w3],[7,1,5,6,3,28,17,12,21,45,19,2,14,176,0]),([w0,w6,w1,w2,w82,w3],[13,4,5,18,6,22,8,9,1,74,25,17,2,21,107,106,0]),([w13,w0,w6,w2,w7,w21],[1,4,3,9,10,18,5,117,30,7,2,209,0]),([w8,w0,w6,w1,w23,w5],[5,2,12,21,32,3,4,20,1,7,33,15,47,106,0]),([w32,w6,w20,w1,w5,w3],[2,12,8,14,42,160,3,17,177,107,0]),([w29,w8,w0,w6,w1,w7],[5,6,4,7,3,21,30,1,16,45,17,47,12,2,153]),([w17,w33,w0,w1,w5,w3],[4,3,14,1,6,8,19,7,34,12,18,13,17,56,11,141]),([w29,w0,w6,w1,w2,w83],[1,4,3,5,9,18,51,22,8,21,10,17,2,12,55,108])]
noncomputable def stop_G5x17:=[([w13,w0,w20,w1,w5,w3],[3,14,12,15,21,5,20,36,16,6,8,32,33,2,47,30,0]),([w9,w8,w0,w6,w7,w3],[2,4,3,14,7,5,6,17,45,21,1,16,15,28,143,0]),([w0,w6,w1,w2,w22,w10],[1,4,11,5,13,20,6,9,16,32,8,2,0]),([w13,w33,w0,w6,w2,w5],[1,4,11,3,9,2,54,8,13,72,56,12,114,109,0]),([w0,w6,w1,w2,w63,w10],[13,4,55,6,5,20,9,8,66,10,1,16,32,2,0]),([w9,w17,w0,w6,w26,w5],[8,1,14,4,18,11,3,13,21,27,35,12,6,109]),([w12,w0,w20,w1,w5,w3],[3,5,14,32,49,2,16,12,36,6,103,50,108,107,0]),([w0,w113,w6,w1,w5,w3],[3,15,12,4,14,54,5,21,33,2,47,30,16,7,27,68,123]),([w8,w78,w4,w1,w7,w3],[23,22,19,28,39,3,17,12,30,113,107,223,0]),([w13,w0,w6,w52,w5,w10],[1,14,3,11,4,13,6,54,27,5,56,12,35,210,109])]
noncomputable def stop_G5x18:=[([w0,w113,w4,w1,w5,w3],[3,5,15,12,27,4,14,2,33,50,57,131,21,68,64,141]),([w9,w0,w6,w20,w1,w5],[3,14,21,15,12,16,7,4,30,8,36,2,47,6,107,127,0]),([w0,w4,w1,w2,w129,w3],[1,2,4,8,6,25,23,26,22,5,18,17,28,106,108,0]),([w0,w6,w1,w2,w54],[1,41,15,4,11,3,10,19,20,220,13,9,109,106,0]),([w0,w19,w1,w2,w128,w3],[1,2,4,8,34,18,9,26,11,33,13,22,35,21,107,0]),([w103,w8,w4,w1,w5,w3],[23,12,24,13,2,50,10,107,42,14,110,106]),([w102,w8,w4,w1,w5,w3],[46,12,24,1,14,2,8,6,107,3,42,45,118]),([w8,w4,w1,w7,w81,w3],[1,6,7,19,5,39,17,14,12,22,30,108,113,238,0]),([w16,w0,w1,w2,w28,w3],[7,13,5,25,6,4,1,32,18,40,2,12,19,107,106,0]),([w0,w6,w1,w2,w53],[1,3,34,8,4,11,19,10,259,9,109,106,0])]
noncomputable def stop_G5x19:=[([w58,w8,w6,w1,w5,w3],[1,2,12,14,5,8,107,23,13,16,42,17,106]),([w37,w12,w8,w4,w7,w3],[28,46,7,19,5,3,2,108,24,113,223,106,107,0]),([w0,w6,w1,w52,w23,w5],[1,5,2,14,4,18,3,19,22,13,32,11,21,12,109,210,0])]
noncomputable def stop_G5x20:=[([w32,w8,w6,w1,w7,w3],[1,17,14,22,12,3,6,45,125,36,33,2,21,140,0]),([w0,w4,w20,w1,w7,w3],[3,16,49,4,32,17,12,36,108,45,50,2,107,113,0]),([w12,w0,w4,w2,w28,w3],[4,25,1,2,8,5,43,32,6,17,23,107,48,113,106,0]),([w8,w0,w4,w23,w7,w3],[5,15,4,3,7,19,17,2,1,48,33,28,14,110,108,0]),([w37,w16,w8,w1,w7,w3],[1,7,39,28,19,5,21,2,289]),([w9,w8,w4,w1,w80,w3],[7,23,5,6,27,2,62,110,10,108,32,64,0]),([w9,w0,w35,w2,w7,w3],[22,5,4,2,1,9,6,40,17,30,3,53,28,113,108,114]),([w66,w0,w6,w1,w7,w3],[5,30,6,4,13,37,17,14,21,3,1,19,2,109,0])]
noncomputable def stop_G5x21:=[([w8,w67,w6,w1,w5,w3],[1,12,3,10,2,14,13,107,23,16,42,21,110]),([w9,w8,w4,w1,w22,w3],[7,23,5,6,60,2,110,8,108,32,64,0]),([w12,w8,w14,w4,w7,w3],[46,7,2,3,28,17,5,49,45,33,110,106,0]),([w8,w4,w1,w7,w28,w3],[1,6,28,49,5,7,23,3,113,108]),([w8,w6,w1,w44,w3],[1,2,3,8,51,33,21,13,22,115,196,228,0]),([w0,w6,w23,w2,w7,w3],[1,4,2,3,7,9,10,5,22,59,8,18,109]),([w13,w17,w0,w6,w5,w10],[1,14,3,11,4,13,117,12,35,56,178,109]),([w17,w0,w6,w1,w23,w5],[3,18,14,2,1,4,5,19,32,21,12,22,13,11,109,178,0]),([w12,w17,w0,w6,w5,w10],[1,8,14,4,11,3,2,13,5,6,12,19,109,178,108]),([w9,w0,w6,w2,w7,w83],[1,10,4,18,3,7,22,5,28,90,9,2,108])]
noncomputable def stop_G5x22:=[([w8,w117,w4,w1,w5,w3],[23,12,2,13,8,14,3,6,42,5,21,45,107,106,0]),([w9,w0,w6,w79,w2,w5],[22,5,8,9,4,2,6,1,11,13,27,35,12,107,0]),([w47,w0,w6,w1,w2,w21],[1,4,3,5,92,11,10,108,8,14,24,19,17,2,69,109]),([w9,w0,w4,w2,w7,w131],[1,3,5,4,2,6,25,10,17,19,24,16,108,53]),([w9,w0,w40,w2,w7,w3],[1,3,5,4,2,9,10,25,17,18,6,35,28,108,114]),([w56,w0,w40,w2,w7,w3],[1,3,5,4,10,2,25,9,17,18,6,35,28,108,145]),([w0,w40,w1,w72,w7,w3],[23,5,3,21,4,25,10,12,1,108,17,2,55,28]),([w32,w4,w20,w1,w5,w3],[8,12,2,14,1,36,107,16,3,32,21,17,177,0]),([w9,w17,w0,w6,w7,w3],[1,3,2,14,7,4,5,6,18,25,108]),([w73,w0,w6,w1,w2,w21],[1,4,3,51,5,30,55,8,92,14,81,10,17,2,108,109]),([w56,w0,w4,w72,w7,w3],[13,5,2,4,25,6,108,1,3,8,16,0])]
noncomputable def stop_G5x23:=[([w9,w0,w6,w1,w2,w44],[22,41,4,9,1,6,18,2,8,33,13,27,35,12,107,106,110,0]),([w0,w6,w1,w2,w7,w97],[1,5,4,18,3,19,10,55,22,51,17,2,12,21,109,188]),([w9,w38,w4,w2,w7,w3],[5,4,2,3,1,9,6,25,17,32,16,53,28,113,0]),([w38,w40,w1,w2,w7,w3],[23,6,3,4,18,5,25,16,10,17,2,12,55,42]),([w56,w38,w4,w2,w7,w3],[5,4,2,25,3,1,9,32,6,17,16,53,113,0]),([w8,w6,w1,w62,w5,w3],[1,2,12,10,14,3,7,5,16,13,22,107,110]),([w8,w6,w1,w36,w5,w3],[1,12,21,5,13,6,8,3,14,16,42,45,107,106,0]),([w9,w8,w0,w6,w26,w5],[21,14,4,3,8,12,7,5,1,20,33,2,15,47,110,0]),([w0,w35,w1,w23,w2,w5],[1,5,32,2,4,11,3,13,8,61,40,113,12,106,111,0]),([w9,w0,w4,w2,w7,w130],[22,5,4,2,1,6,25,17,8,32,3,16,53,113,108,0])]
noncomputable def stop_G5x24:=[([w8,w6,w4,w1,w44,w3],[1,2,8,3,12,23,13,24,107,42,6,0]),([w104,w38,w1,w2,w7,w3],[1,3,6,4,25,5,32,50,16,18,10,17,8,9,107]),([w90,w40,w1,w2,w7,w3],[6,13,4,30,3,25,7,5,1,16,8]),([w9,w11,w8,w4,w7,w3],[22,26,2,14,3,33,17,28,45,6,19,5,15,60,0]),([w11,w8,w6,w1,w7,w3],[1,3,6,21,22,33,17,12,125,36,2,14,0]),([w16,w8,w1,w22,w3],[107,32,27,7,1,2,8,5,6,12,3,21,115,0]),([w43,w8,w4,w1,w3],[113,23,7,6,2,49,28,12,5,15,8,108,106,192,0]),([w0,w6,w23,w26,w2,w5],[1,4,8,9,18,11,3,13,5,61,21,10,2,35,12,109]),([w151,w0,w4,w1,w7,w3],[16,4,19,28,3,5,17,12,108,33,45,83,24,2]),([w29,w17,w0,w6,w1,w7],[22,4,6,5,1,20,21,18,3,12,55,2,213,108])]
noncomputable def stop_D5:=(BN (BN (BN (BN (BL stop_G5x0) (BN (BL stop_G5x1) (BL stop_G5x2))) (BN (BN (BL stop_G5x3) (BL stop_G5x4)) (BL stop_G5x5))) (BN (BN (BN (BL stop_G5x6) (BL stop_G5x7)) (BL stop_G5x8)) (BN (BN (BL stop_G5x9) (BL stop_G5x10)) (BN (BL stop_G5x11) (BL stop_G5x12))))) (BN (BN (BN (BN (BL stop_G5x13) (BL stop_G5x14)) (BL stop_G5x15)) (BN (BL stop_G5x16) (BL stop_G5x17))) (BN (BN (BN (BL stop_G5x18) (BL stop_G5x19)) (BN (BL stop_G5x20) (BL stop_G5x21))) (BN (BN (BL stop_G5x22) (BL stop_G5x23)) (BL stop_G5x24)))))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x6 : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x7 : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x8 : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x9 : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x10 : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x11 : K true stop_T stop_t 4 stop_D4 stop_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x12 : K true stop_T stop_t 4 stop_D4 stop_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x13 : K true stop_T stop_t 4 stop_D4 stop_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x14 : K true stop_T stop_t 4 stop_D4 stop_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x15 : K true stop_T stop_t 4 stop_D4 stop_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x16 : K true stop_T stop_t 4 stop_D4 stop_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x17 : K true stop_T stop_t 4 stop_D4 stop_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x18 : K true stop_T stop_t 4 stop_D4 stop_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x19 : K true stop_T stop_t 4 stop_D4 stop_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x20 : K true stop_T stop_t 4 stop_D4 stop_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x21 : K true stop_T stop_t 4 stop_D4 stop_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x22 : K true stop_T stop_t 4 stop_D4 stop_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x23 : K true stop_T stop_t 4 stop_D4 stop_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x24 : K true stop_T stop_t 4 stop_D4 stop_G5x24 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LN (LL stop_B stop_W stop_I4 stop_C5x1) (LL stop_B stop_W stop_I4 stop_C5x2))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x3) (LL stop_B stop_W stop_I4 stop_C5x4)) (LL stop_B stop_W stop_I4 stop_C5x5))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x6) (LL stop_B stop_W stop_I4 stop_C5x7)) (LL stop_B stop_W stop_I4 stop_C5x8)) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x9) (LL stop_B stop_W stop_I4 stop_C5x10)) (LN (LL stop_B stop_W stop_I4 stop_C5x11) (LL stop_B stop_W stop_I4 stop_C5x12))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x13) (LL stop_B stop_W stop_I4 stop_C5x14)) (LL stop_B stop_W stop_I4 stop_C5x15)) (LN (LL stop_B stop_W stop_I4 stop_C5x16) (LL stop_B stop_W stop_I4 stop_C5x17))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x18) (LL stop_B stop_W stop_I4 stop_C5x19)) (LN (LL stop_B stop_W stop_I4 stop_C5x20) (LL stop_B stop_W stop_I4 stop_C5x21))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x22) (LL stop_B stop_W stop_I4 stop_C5x23)) (LL stop_B stop_W stop_I4 stop_C5x24)))))
noncomputable def stop_G6x0:=[([w8,w0,w6,w1,w5,w10],[12,6,4,3,10,20,21,39,14,154,153,5,164,114,1,19,2,163,0]),([w0,w4,w1,w36,w2,w28,w3],[1,4,25,6,43,5,13,20,16,113,28,111,110,116,0]),([w9,w8,w0,w6,w1,w5,w3],[12,4,3,5,7,14,6,2,155,8,21,1,16,20,27,64,115,0]),([w33,w0,w6,w1,w2,w5,w10],[1,4,9,8,3,20,11,13,10,130,119,114,153,0]),([w8,w14,w6,w4,w1,w5,w3],[1,8,14,2,3,12,7,106,13,6,49,17,111,191,0]),([w8,w0,w6,w1,w26,w5,w3],[12,4,3,21,8,14,20,5,10,1,7,33,47,30,71,27,2,106,114,115,0]),([w9,w0,w6,w26,w2,w5,w3],[1,7,9,11,3,2,4,5,112,13,59,31,12]),([w18,w8,w6,w1,w5,w3],[115,2,10,1,14,12,3,20,30,5,114,7,62,106,47,303,16,110,0]),([w65,w12,w0,w4,w2,w7,w3],[4,25,2,46,1,19,109,22,24,110,28,106,107,0])]
noncomputable def stop_G6x1:=[([w0,w4,w1,w2,w22,w28,w3],[23,4,25,6,43,5,13,20,113,16,8,32,144,111,0]),([w0,w4,w1,w2,w22,w3,w10],[1,4,6,13,25,20,5,38,8,16,58,2,27,110,32,108,107,0]),([w15,w0,w6,w1,w2,w5,w10],[1,4,11,8,24,5,29,3,20,23,26,9,114,6,13,16,10,2,109,0]),([w0,w4,w1,w2,w63,w3,w10],[6,13,4,8,25,5,38,20,66,108,10,50,16,58,2,12,27,32,110,107,0]),([w0,w4,w1,w2,w28,w3],[120,5,25,43,8,1,6,4,11,203,23,144,63,26,113,122,179,108,0]),([w33,w0,w6,w1,w2,w5],[109,1,4,19,37,8,3,9,18,272,10,260,56,106,0]),([w17,w0,w4,w1,w26,w5,w3],[3,5,4,14,31,13,8,11,24,109,1,12,27,71,6,2,17,240]),([w0,w34,w4,w2,w7,w3],[1,4,2,40,24,3,10,6,15,51,7,26,23,277,9,112,129,136,124,0]),([w0,w34,w4,w2,w5,w3,w10],[1,4,9,8,6,11,3,2,31,15,10,20,13,5,16,27,108,109,0])]
noncomputable def stop_G6x2:=[([w15,w18,w8,w4,w1,w5,w3],[23,12,7,80,3,29,10,6,24,107,2,20,39,14,110,115,106]),([w8,w0,w4,w1,w5,w3,w64],[6,2,12,4,8,3,7,14,19,1,16,20,5,50,21,17,27,110,111,106,0]),([w8,w0,w4,w1,w39,w5,w3],[6,12,27,4,3,24,20,5,29,15,1,16,7,80,14,2,118,111,0]),([w0,w6,w1,w2,w5,w3,w98],[2,1,37,3,4,10,7,9,11,5,107,12,111]),([w8,w0,w6,w4,w1,w5,w10],[12,4,3,8,14,20,27,24,26,10,1,154,107,6,19,2,114,0]),([w9,w0,w35,w1,w2,w5,w3],[5,9,1,3,4,11,6,2,38,20,8,30,13,52,27,111,116,108,114,0]),([w13,w0,w4,w2,w7,w3],[1,3,4,2,9,41,40,181,10,124,15,25,7,117,6,109,5,110,0]),([w42,w12,w0,w4,w2,w7,w3],[1,4,29,3,53,46,25,24,65,109,6,28,112]),([w9,w0,w6,w4,w2,w5,w10],[1,7,9,11,3,8,15,26,2,31,20,112,13,6,108,109,0])]
noncomputable def stop_G6x3:=[([w0,w6,w1,w2,w5,w3,w64],[1,4,10,11,3,2,9,109,5,13,16,12,21,18,119]),([w0,w4,w1,w2,w7,w83,w3],[1,51,25,4,3,7,117,5,22,8,156]),([w8,w14,w4,w1,w5,w3,w10],[1,6,12,7,8,14,13,5,10,27,23,110,61,2,108,106,0]),([w12,w8,w0,w4,w5,w3,w10],[12,4,3,14,46,27,2,10,5,8,61,106,108,7,33,50,57,0]),([w15,w8,w0,w4,w1,w5,w10],[29,4,3,27,6,8,24,12,20,26,5,10,110,1,2,14,107,114]),([w0,w6,w1,w23,w2,w5,w3],[1,4,2,11,3,7,5,9,22,109,13,59,8,18,12,106,147,0]),([w12,w0,w4,w2,w7,w3,w21],[1,4,3,10,5,108,25,7,32,125,2,156,150,0])]
noncomputable def stop_G6x4:=[([w8,w14,w4,w1,w7,w3],[120,39,68,49,28,1,7,5,3,12,14,194,23,113,110,0]),([w12,w8,w0,w4,w7,w3],[125,4,2,28,17,19,5,7,3,46,150,14,108,33,24,0]),([w14,w0,w6,w1,w2,w7,w3],[4,10,9,5,7,6,44,1,18,22,30,75,16,40,2,11,117,106,0]),([w24,w0,w6,w1,w2,w7,w3],[7,10,37,9,4,3,22,18,5,1,125,44,73,16,6,2,114,0]),([w0,w4,w1,w2,w54,w3],[109,1,4,40,11,41,15,3,7,19,10,13,327,5,2,118,108,130,0]),([w9,w0,w6,w4,w2,w7],[1,3,10,4,2,24,25,9,127,124,7,40,117,143,6,112,0]),([w37,w0,w6,w1,w2,w7,w3],[4,39,18,7,5,13,30,1,9,22,88,19,2,10,11,249,113,0]),([w13,w0,w19,w2,w5,w3,w10],[1,4,11,9,3,13,5,31,54,8,58,48,112,15,12,27,2,35,119]),([w16,w0,w1,w2,w7,w3,w21],[1,4,7,3,5,6,32,25,8,79,9,19,117,237,125,236,235,0]),([w13,w0,w4,w2,w5,w3,w10],[1,4,11,9,3,5,13,20,31,6,8,109,48,15,27,112,108]),([w12,w0,w19,w2,w5,w3,w10],[1,4,8,9,11,3,5,46,31,13,119,58,2,27,108,109]),([w0,w4,w1,w2,w7,w97,w3],[1,51,4,3,7,11,10,19,22,5,29,108,136,2,79,25,0])]
noncomputable def stop_G6x5:=[([w37,w8,w4,w1,w7,w3],[108,5,28,23,39,24,7,120,3,17,12,14,288,113,0]),([w14,w0,w4,w1,w2,w5,w64],[6,8,4,11,2,7,1,5,9,22,19,32,31,13,16,10,12,110,111,106,0]),([w14,w0,w19,w1,w2,w5,w3],[2,4,11,34,8,7,1,18,9,22,110,30,13,75,10,12,111,170,106,0]),([w24,w0,w4,w1,w2,w5,w64],[6,70,4,29,10,11,7,3,19,22,1,30,16,110,12,111,106]),([w24,w0,w19,w1,w2,w5,w3],[2,7,11,5,4,3,18,70,37,10,22,9,1,106,30,73,12,111]),([w12,w0,w6,w2,w7,w3],[1,3,10,4,2,5,24,9,7,68,323,109,41,43,112,148,106,108,0]),([w13,w0,w6,w4,w2,w7,w3],[1,3,4,2,9,26,24,181,10,109,5,18,124,0]),([w0,w4,w1,w2,w7,w179,w3],[1,3,6,4,24,25,7,5,16,15,173]),([w9,w14,w0,w6,w1,w2,w5],[5,4,9,6,18,2,7,1,11,13,106,8,22,89,16,12,145,0]),([w0,w6,w1,w51,w2,w5,w3],[22,37,4,5,18,1,7,9,15,3,110,20,107,111,106,114,0]),([w13,w0,w6,w2,w7,w3],[1,3,4,2,9,181,10,41,18,117,44,5,15,30,7,25,124,0]),([w9,w77,w0,w4,w2,w7,w3],[5,4,15,9,6,7,40,25,22,86,10,1,3,16,110,0])]
noncomputable def stop_G6x6:=[([w12,w0,w4,w36,w2,w5,w3],[9,31,1,4,2,8,5,11,43,107,13,76,23,48,110,0]),([w0,w4,w1,w2,w7,w178,w3],[1,3,6,4,25,7,43,5,16,113]),([w0,w6,w1,w39,w2,w5,w3],[1,4,11,3,5,24,20,6,29,15,9,16,2,7,109,114,0]),([w0,w6,w4,w1,w2,w7,w21],[1,4,3,10,9,43,25,117,7,24,6,19,26,8,109,137,0]),([w16,w8,w0,w1,w5,w3,w10],[12,7,3,20,8,14,6,5,10,27,4,34,1,47,57,61,2,19,114,107,106]),([w9,w14,w0,w4,w2,w7,w3],[5,4,2,44,6,7,1,40,9,113,22,15,96,16,110,108,0]),([w9,w17,w0,w6,w1,w5,w3],[1,11,3,7,4,14,5,6,2,8,18,12,13,31,52,108,0]),([w0,w6,w1,w2,w7,w83,w3],[1,4,3,7,18,5,51,22,9,90,25,10,8,156,117,109,0]),([w9,w77,w0,w6,w1,w2,w5],[5,4,9,6,37,2,7,15,22,73,10,18,1,3,16,12,106,0])]
noncomputable def stop_G6x7:=[([w0,w6,w1,w2,w22,w3],[115,8,9,2,162,4,6,18,5,132,1,107,0]),([w9,w0,w6,w2,w5,w10],[1,4,11,10,5,9,3,2,54,13,20,6,281,37,15,34,7,56,112,280,135,0]),([w48,w9,w0,w6,w1,w2,w5],[6,4,11,7,1,5,9,13,22,75,10,2,16,12,110,106,145,107,0]),([w15,w9,w0,w4,w2,w7],[1,4,2,3,10,5,40,15,24,26,6,7,23,264,9,109,110,112,108,0]),([w37,w9,w0,w4,w2,w7,w3],[6,4,7,25,10,39,1,5,108,129,40,110,0]),([w48,w9,w0,w4,w2,w7,w3],[6,4,2,7,1,9,39,5,25,22,110,104,10,15,40,108,0]),([w0,w6,w159,w1,w2,w5,w3],[1,37,3,8,4,2,9,20,11,132,16,10,21,107]),([w29,w8,w0,w4,w1,w7,w3],[5,4,3,7,6,28,108,16,45,17,50,12,60,2,242,120,110,0]),([w32,w0,w6,w1,w2,w5,w10],[4,11,10,1,8,6,20,13,9,3,33,41,27,2,110,138,164,153,0]),([w57,w0,w6,w1,w2,w5,w10],[4,11,8,3,6,20,37,9,10,1,106,107,82,67,41,27,2,110,114,164,138,0]),([w0,w4,w1,w2,w7,w3,w131],[1,3,6,4,7,19,5,10,9,11,16,18,2,25,108,136,0])]
noncomputable def stop_G6x8:=[([w9,w11,w8,w4,w1,w5,w3],[22,12,26,33,3,14,6,2,27,8,19,5,15,50,57,13,64,111,106,0]),([w16,w0,w1,w62,w2,w5,w3],[1,15,4,11,5,10,87,9,34,107,30,13,19,110,106,0]),([w8,w4,w1,w22,w3],[111,6,2,8,12,23,7,49,60,5,3,192,107,113,230,162,0]),([w16,w0,w1,w36,w2,w5,w3],[1,4,11,5,31,6,13,20,8,34,18,107,44,76,19,9,111,201,106,0]),([w24,w9,w0,w4,w2,w7,w3],[6,7,15,9,4,22,5,40,110,1,44,3,94,16,124,113,0]),([w9,w16,w0,w2,w5,w3,w10],[1,4,11,22,7,9,5,13,112,109,34,3,12,2,35]),([w0,w4,w1,w2,w7,w3,w130],[1,3,6,4,7,19,5,10,9,11,16,30,109,113,129,0]),([w12,w0,w4,w1,w2,w22,w3],[65,9,25,4,1,43,11,32,2,107,6,48,5,116,0]),([w15,w0,w4,w1,w2,w22,w3],[23,2,11,4,66,8,9,107,15,43,16,6,106,115,116,0]),([w24,w9,w0,w6,w1,w2,w5],[7,11,2,5,3,4,6,15,37,9,30,1,31,8,22,16,12,107,106,0])]
noncomputable def stop_G6x9:=[([w8,w14,w6,w1,w5,w3],[115,8,39,14,1,2,12,7,298,3,106,5,21,13,17,0]),([w12,w0,w6,w2,w5,w3,w10],[1,4,8,11,9,3,46,13,5,7,112,109,122,108,0]),([w17,w0,w6,w1,w5,w10],[3,14,13,10,4,20,37,6,8,18,5,164,1,30,34,139,19,2,138,213,0]),([w29,w0,w6,w1,w2,w7,w3],[1,3,4,7,5,6,117,25,2,10,151,137,0]),([w15,w0,w4,w1,w2,w7,w21],[1,4,25,6,3,43,5,7,117,23,24,16,8,69,206,109]),([w99,w0,w4,w1,w2,w22,w3],[23,2,25,4,13,43,15,11,107,38,113,16,8,0]),([w0,w6,w4,w1,w2,w22,w3],[1,2,4,8,11,43,107,162,26,23,6,113,0]),([w13,w0,w6,w2,w5,w3,w10],[1,4,11,9,3,13,7,54,8,59,5,31,12,2,35,18,121,122,0])]
noncomputable def stop_G6x10:=[([w12,w8,w14,w4,w1,w5,w3],[46,14,3,27,1,12,2,5,49,106,42,33,111,110,108,0]),([w15,w8,w14,w4,w1,w5,w3],[23,2,50,7,8,12,6,15,5,49,106,13,3,17,14,115,0]),([w16,w8,w0,w1,w7,w3],[125,7,28,4,19,6,3,5,17,12,236,14,21,1,163,2,114,201,0]),([w9,w0,w4,w26,w2,w5,w3],[1,5,2,7,9,3,11,4,112,13,8,71,48,31,12]),([w17,w0,w6,w4,w1,w5,w10],[3,14,13,8,4,11,24,109,1,12,6,58,31,19,17,2,180,108,139,0]),([w8,w0,w4,w1,w23,w5,w3],[5,2,12,4,3,7,19,15,14,1,48,20,33,50,110,61,27,106,111,108,0]),([w8,w0,w4,w1,w26,w5,w3],[5,12,27,4,3,8,20,14,114,10,1,48,7,33,50,57,2,111,118]),([w0,w6,w1,w2,w7,w21],[117,1,4,5,3,18,7,30,6,10,9,44,19,8,137,232,130,0])]
noncomputable def stop_G6x11:=[([w0,w6,w1,w79,w2,w5,w3],[13,4,11,5,18,1,6,20,8,9,22,44,21,107,111,147,114,106,0]),([w17,w0,w6,w1,w26,w5,w3],[3,14,13,8,4,11,20,18,1,59,21,71,5,6,31,2,17,138,198,0]),([w9,w16,w0,w2,w7,w3],[1,4,2,22,7,5,10,6,9,40,130,3,44,15,25,124,270,112,0]),([w14,w0,w4,w1,w23,w2,w5],[41,2,4,11,19,1,7,5,15,110,22,76,32,13,48,34,40,113,12,106,0]),([w24,w0,w4,w1,w23,w2,w5],[5,15,4,29,22,7,2,11,3,1,31,19,48,40,12,110,106,113,0]),([w60,w0,w6,w1,w2,w5,w10],[20,11,6,10,4,8,5,13,9,1,37,75,16,2,153,106,107,174,0]),([w84,w0,w6,w1,w2,w5,w10],[4,11,20,1,6,3,37,34,9,13,73,16,10,8,2,106,107,167,0]),([w15,w0,w4,w39,w2,w5,w10],[1,4,11,15,29,24,3,26,20,23,6,5,13,9,121,0]),([w15,w0,w19,w1,w2,w5,w10],[1,31,26,11,20,6,13,5,9,8,114,23,55,3,10,2,122]),([w15,w9,w0,w4,w2,w5,w10],[1,4,29,2,5,9,3,15,26,23,6,7,20,11,109,112]),([w47,w0,w4,w1,w2,w3,w21],[1,4,3,25,11,5,108,9,8,79,85,10,17,2,136,0])]
noncomputable def stop_G6x12:=[([w11,w0,w6,w1,w2,w5,w10],[4,11,6,10,18,31,8,29,20,26,1,9,23,106,27,19,2,0]),([w18,w8,w6,w4,w1,w5,w3],[1,12,3,10,2,14,7,106,24,115,20,50,6,110,0]),([w13,w12,w0,w4,w2,w7,w3],[1,3,4,9,53,25,109,24,10,28,133,108,150,114]),([w9,w0,w6,w2,w7],[1,3,10,127,5,2,30,6,4,9,143,7,117,112,124,137,0]),([w42,w0,w6,w1,w2,w5,w10],[1,4,11,65,46,5,6,9,29,3,16,109,10,8,2,0])]
noncomputable def stop_G6x13:=[([w9,w11,w0,w4,w2,w7,w3],[4,2,10,40,15,44,41,25,26,9,1,6,17,19,23,5,33,53,28,0]),([w15,w9,w8,w0,w4,w1,w5],[29,4,3,5,15,14,6,26,7,2,19,27,12,8,1,20,110,114,107,106,0]),([w73,w0,w4,w1,w2,w7,w3],[1,3,4,51,25,24,7,5,6,19,11,29,2,168,108,150]),([w47,w9,w0,w4,w2,w7,w3],[1,3,4,10,25,108,5,51,2,53,136,159,109,0]),([w13,w9,w0,w4,w2,w7,w3],[1,3,4,9,2,7,5,6,109,105,48,25,108,159,112,0]),([w11,w8,w4,w1,w7,w3],[125,1,28,22,12,17,33,19,120,6,14,5,21,2,219,147,0]),([w0,w4,w1,w2,w7,w28,w3],[1,4,25,5,6,144,7,40,18,113,150,0]),([w16,w0,w1,w51,w2,w5,w3],[1,37,7,4,3,5,31,9,15,34,110,18,56,107,106,109,0]),([w15,w0,w4,w39,w2,w7,w3],[1,4,11,3,15,24,26,10,7,23,6,5,77,9,109,124,0]),([w15,w9,w0,w4,w2,w7,w3],[1,4,15,3,9,5,7,26,6,23,109,101,112,0]),([w47,w0,w4,w1,w172,w7,w3],[1,3,25,4,19,5,108,276,24,28])]
noncomputable def stop_G6x14:=[([w11,w0,w6,w1,w2,w7,w3],[4,6,18,10,11,125,41,23,1,74,17,2,55,21,9,0]),([w8,w4,w1,w62,w5,w3],[110,5,23,14,24,2,10,13,12,111,19,7,62,3,22,306,0]),([w8,w4,w1,w36,w5,w3],[23,6,12,49,13,62,27,86,3,14,111,8,7,299,194,118,0]),([w48,w9,w8,w4,w1,w5,w3],[1,6,12,7,14,5,39,27,2,3,110,10,13,64,0])]
noncomputable def stop_G6x15:=[([w8,w0,w19,w4,w1,w5,w3],[2,12,27,26,3,20,8,14,24,1,7,158,6,17,111,0]),([w74,w0,w4,w1,w2,w5,w3],[9,1,3,4,31,11,15,5,107,6,13,2,48,30,52,118,131,109,0]),([w13,w0,w4,w1,w52,w5,w3],[3,14,1,2,11,4,5,31,6,8,19,13,15,18,52,12,27,109,141,0]),([w17,w0,w6,w1,w7,w3],[3,1,4,55,17,18,14,7,5,6,139,37,30,146,44,19,2,140,204,207,0]),([w15,w9,w0,w6,w1,w2,w5],[1,4,11,2,5,3,29,7,9,6,23,15,26,8,16,12,109,0]),([w9,w17,w0,w6,w4,w1,w5],[1,14,3,7,24,2,11,31,4,15,180,8,12,13,6,56,109,108,0])]
noncomputable def stop_G6x16:=[([w9,w11,w0,w6,w1,w2,w5],[4,9,6,31,29,2,18,15,26,1,106,8,21,23,27,35,12,0]),([w0,w6,w1,w62,w2,w5,w3],[2,1,4,11,10,9,63,5,87,13,34,107,35,12,111,110,0]),([w42,w8,w0,w4,w1,w5,w3],[29,46,3,4,27,12,2,8,24,15,19,1,7,6,5,17,14,111,118,114]),([w8,w0,w19,w1,w5,w3],[39,2,12,21,54,4,3,14,20,27,158,240,170,7,114,1,26,17,111,106,0]),([w0,w6,w1,w36,w2,w5,w3],[13,4,11,63,5,18,6,20,8,9,44,21,107,111,106,147,114,0]),([w0,w6,w4,w1,w2,w44,w3],[1,2,4,8,11,196,24,23,107,6,116,161,0]),([w15,w0,w19,w1,w2,w5,w3],[1,6,2,4,11,3,10,26,29,7,9,23,122,35,20,114,109]),([w0,w4,w1,w2,w7,w81,w3],[1,4,6,29,10,19,39,9,63,87,5,13,30,17,113,111,129,108,0])]
noncomputable def stop_G6x17:=[([w0,w120,w1,w2,w5,w3],[110,34,4,11,18,32,8,1,46,3,9,2,107,10,7,13,161,106]),([w0,w117,w4,w1,w2,w5,w3],[1,4,11,2,31,8,23,26,9,107,13,5,6,18,44,161,106,121,0]),([w0,w6,w1,w23,w2,w5],[109,41,1,4,11,18,3,15,216,13,34,5,37,9,2,106,330,0]),([w29,w0,w6,w4,w1,w2,w7],[1,3,7,26,25,117,18,24,6,10,55,11,2,151,109,0]),([w0,w6,w20,w1,w5,w3],[3,2,12,8,21,14,20,16,225,7,227,4,160,134,36,17,226,0]),([w0,w35,w1,w2,w5,w3,w10],[1,6,4,9,3,20,11,13,8,38,5,10,58,2,27,30,114,109,108]),([w42,w0,w6,w1,w2,w5,w3],[1,4,11,3,10,2,46,9,65,29,7,15,109,5,16]),([w17,w0,w6,w4,w1,w7,w3],[3,1,4,17,11,14,7,24,204,6,2,139,108,0]),([w29,w0,w4,w122,w2,w7,w3],[1,5,4,3,7,10,6,108,25,8,13,51,0])]
noncomputable def stop_G6x18:=[([w8,w67,w4,w1,w5,w3],[107,12,2,23,13,19,10,110,14,39,22,309,30,111,0]),([w9,w16,w8,w0,w1,w5,w3],[12,5,7,3,4,6,14,2,27,8,19,34,1,20,15,47,57,72,106,107,114,0]),([w0,w4,w23,w2,w7,w3],[109,22,7,2,19,41,1,4,10,32,3,15,9,329,5,130,25,110,108,112,0]),([w32,w0,w6,w1,w2,w7,w3],[4,10,9,1,22,6,18,44,41,3,125,33,74,17,2,21,11,117,146,107,0]),([w9,w32,w0,w6,w1,w2,w5],[4,9,18,2,41,1,6,11,13,106,8,3,33,27,35,12,107,110,114,127,171,145,0]),([w57,w0,w6,w1,w2,w7,w3],[4,10,37,9,30,18,3,6,1,93,44,67,41,74,40,17,2,21,110,114,146,140,107,0]),([w9,w57,w0,w6,w1,w2,w5],[9,4,30,2,37,15,6,3,41,107,8,1,82,67,27,35,12,110,171,127,0]),([w37,w16,w0,w1,w2,w7,w3],[4,7,39,25,19,5,13,1,22,18,88,40,2,269,113,107,0]),([w9,w8,w0,w6,w1,w5],[5,12,4,3,21,2,6,7,14,155,171,145,114,8,1,16,20,107,0]),([w0,w4,w51,w2,w5,w3,w10],[1,29,6,4,8,9,3,15,31,11,111,5,16,70,12,27,108,110,0]),([w9,w0,w6,w2,w7,w3],[1,3,4,2,10,5,7,9,6,117,127,44,15,25,143,124,112,137,0]),([w104,w0,w1,w2,w7,w3,w21],[1,4,3,6,7,5,25,130,8,117,195,199,0])]
noncomputable def stop_G6x19:=[([w0,w67,w6,w1,w2,w5,w3],[1,4,11,10,2,9,30,107,23,26,106,110,116,0]),([w24,w16,w0,w1,w2,w7,w3],[7,4,10,37,3,9,5,6,40,1,19,44,22,97,2,152,167,0]),([w13,w17,w0,w4,w1,w5,w3],[3,14,1,5,4,11,2,31,6,8,19,12,27,13,15,18,52,109,108,0]),([w0,w4,w39,w2,w5,w3,w10],[1,6,4,8,11,3,15,31,20,9,13,5,16,35,10,27,109,0]),([w0,w118,w4,w1,w2,w7,w3],[1,4,24,3,25,10,29,26,11,7,23,5,6,2,121,173,0]),([w9,w0,w19,w2,w5,w3,w10],[1,4,11,9,3,5,7,13,6,112,31,15,12,2,35,108]),([w9,w0,w6,w26,w2,w5],[1,10,4,11,5,2,18,3,9,7,13,314,34,8,112,15,37,313,0]),([w90,w4,w1,w2,w7,w3,w21],[6,4,1,3,7,5,25,32,16,8,79,9,19,231,199,120,252,0]),([w0,w158,w1,w2,w5,w3,w10],[1,6,4,9,3,20,11,13,8,31,5,10,58,2,27,30,114,109,108])]
noncomputable def stop_G6x20:=[([w16,w8,w14,w1,w5,w3],[107,7,8,1,12,5,27,6,282,2,14,34,21,13,3,17,106,176,115,0]),([w0,w6,w1,w2,w44,w3],[115,8,9,2,1,6,18,4,316,41,196,132,217,0]),([w13,w0,w6,w2,w5,w10],[1,4,11,9,3,2,10,54,41,13,20,312,5,37,15,34,114,56,119,326,126,0]),([w9,w0,w4,w2,w7,w3,w21],[1,5,4,3,7,6,108,25,10,2,185,124,159,0]),([w56,w0,w4,w2,w7,w3,w21],[1,5,4,3,7,108,6,25,10,231,195,0]),([w0,w4,w1,w72,w7,w3,w21],[1,5,3,4,108,25,16,8,12,199,179,0])]
noncomputable def stop_G6x21:=[([w8,w0,w6,w1,w5,w3,w10],[12,4,3,8,14,20,6,7,10,5,1,16,47,27,2,154,114,115,163,0]),([w0,w6,w4,w20,w1,w5,w3],[3,2,12,8,14,4,160,49,16,17,225,123,131,0]),([w58,w0,w6,w1,w2,w5,w3],[1,2,4,11,10,9,106,7,26,107,23,5,0]),([w16,w14,w0,w1,w2,w7,w3],[7,4,5,6,44,11,10,1,40,18,22,19,96,2,9,106,130,174,0]),([w12,w0,w6,w2,w5,w10],[1,10,4,11,5,2,3,46,9,54,13,34,322,109,29,112,106,321,119,0]),([w37,w12,w0,w4,w2,w7,w3],[4,25,5,44,108,1,7,19,23,40,24,109,113,319,106,0]),([w13,w0,w6,w4,w2,w5,w10],[1,4,9,11,3,2,15,26,20,54,8,13,5,27,31,109,0]),([w0,w40,w1,w2,w7,w3,w21],[1,4,3,5,7,117,25,8,11,136,0])]
noncomputable def stop_G6x22:=[([w0,w120,w4,w1,w2,w5,w3],[1,9,3,2,4,24,10,11,107,26,13,110,116]),([w103,w0,w4,w1,w2,w5,w3],[29,1,15,26,24,11,10,6,107,5,4,9,110,0]),([w58,w8,w4,w1,w5,w3],[107,2,12,23,24,13,300,8,3,22,39,27,14,5,17,111,110,0]),([w12,w8,w0,w6,w1,w5,w3],[12,4,3,5,24,46,14,2,106,110,21,1,7,33,49,115,0]),([w15,w8,w0,w6,w1,w5,w3],[2,12,4,3,8,14,29,7,26,106,15,6,1,16,20,49,17,115]),([w102,w0,w4,w1,w2,w5,w3],[9,31,1,4,2,11,5,107,13,24,6,19,23,16,44,118,131,0]),([w0,w115,w4,w1,w2,w5,w3],[1,15,29,4,31,3,11,2,23,6,107,5,16,18,52,9,131,121,106,0]),([w12,w0,w6,w26,w2,w5,w3],[1,8,46,9,11,3,2,7,112,13,5,4,59,109,0]),([w38,w4,w1,w2,w7,w3,w21],[6,4,1,3,7,5,25,32,16,8,79,9,50,43,129,179,120,0]),([w9,w87,w0,w2,w5,w3,w10],[1,4,11,5,3,9,7,20,13,6,109,34,31,112])]
noncomputable def stop_G6x23:=[([w13,w8,w0,w6,w1,w5,w3],[12,4,3,14,2,5,7,21,8,1,20,33,15,47,30,78,27,115,106,110,0]),([w9,w8,w0,w4,w5,w3,w10],[5,12,4,3,14,7,6,20,27,2,15,108,10,8,16,50,57,0]),([w74,w0,w35,w1,w2,w5,w3],[9,30,1,3,4,11,2,107,13,5,59,38,106,121,116,0]),([w12,w0,w35,w1,w2,w5,w3],[5,9,38,1,3,2,11,107,30,108,52,106,116,0]),([w15,w0,w35,w1,w2,w5,w3],[2,11,1,6,4,3,10,107,15,9,106,37,16,7,113]),([w24,w12,w0,w4,w2,w7,w3],[7,29,5,10,2,4,3,40,22,43,1,17,73,48,109,110,0]),([w0,w6,w1,w95,w2,w5,w3],[3,37,1,4,9,15,5,18,6,20,30,21,107,111,132,123,0]),([w13,w0,w6,w26,w2,w5,w3],[1,4,9,11,3,2,13,18,112,54,8,59,5,31,35,12,21,0])]
noncomputable def stop_G6x24:=[([w11,w8,w4,w1,w5,w3,w10],[1,12,3,6,8,27,13,14,26,10,5,50,57,22,33,61,2,19,106,111,0]),([w8,w0,w19,w1,w5,w3,w10],[12,6,4,3,8,27,20,14,10,5,1,16,7,47,57,114,2,158,106,0]),([w8,w0,w34,w4,w1,w5,w3],[2,12,27,26,3,20,24,15,29,1,7,6,39,5,14,111,118,0]),([w14,w0,w6,w1,w2,w5,w10],[4,11,6,10,1,8,5,7,13,9,22,30,16,2,12,21,153,174,107,0]),([w24,w0,w6,w1,w2,w5,w10],[7,11,8,22,6,4,37,9,10,3,107,1,31,106,5,16,2,12,21,114,167,0]),([w18,w16,w8,w1,w5,w3],[107,1,19,7,10,2,5,14,3,12,163,20,62,47,201,21,106,110,115,0])]
noncomputable def stop_G6x25:=[([w13,w8,w0,w4,w1,w5,w3],[14,4,3,5,2,12,27,20,15,6,8,19,1,48,7,33,50,57,21,64,111,118,0]),([w0,w35,w1,w2,w7,w3],[120,5,30,40,44,1,3,11,9,4,165,179,113,108,109,148,0]),([w29,w12,w0,w4,w2,w7,w3],[1,3,4,10,5,7,108,25,9,32,109,173,0]),([w66,w0,w6,w1,w5,w3],[115,15,37,10,5,14,4,21,177,20,6,34,3,107,207,123,0]),([w29,w0,w6,w1,w2,w7],[117,1,5,4,3,7,18,30,6,44,37,10,11,2,151,109,0]),([w16,w0,w1,w2,w5,w3,w98],[1,37,2,4,22,10,20,5,9,11,34,30,3,19,115,107,110]),([w32,w8,w6,w1,w5,w3],[1,8,14,115,2,12,228,22,106,3,6,33,21,36,13,17,123,0]),([w0,w4,w20,w1,w5,w3],[160,2,12,49,4,3,8,14,16,227,36,17,226,134,121,0]),([w8,w60,w4,w1,w5,w3,w10],[13,6,12,4,27,8,14,5,10,16,7,110,61,2,108,107,0]),([w58,w0,w4,w1,w2,w7,w3],[1,4,24,40,10,11,23,26,44,39,5,107,22,17,28,113,0]),([w13,w0,w4,w26,w2,w5,w3],[1,4,9,11,3,2,5,31,15,20,71,54,8,109,13,48,18,27]),([w13,w0,w6,w1,w23,w2,w5],[1,4,11,3,18,9,2,5,109,22,13,59,21,12,216,126,0])]
noncomputable def stop_G6x26:=[([w15,w8,w0,w4,w1,w7,w3],[4,3,17,29,12,49,26,7,6,5,19,1,45,24,77,2,14,110,120,114,0]),([w0,w35,w4,w1,w2,w7,w3],[1,3,4,24,40,10,11,26,107,165,28,113,108,150,0]),([w12,w17,w0,w6,w1,w5,w3],[1,11,3,4,14,2,24,5,7,139,15,18,12,13,19,109,108,0]),([w15,w17,w0,w6,w1,w5,w3],[1,2,14,4,29,3,8,7,23,15,18,16,20,77,17,122,131]),([w0,w78,w4,w1,w2,w7,w3],[1,4,19,39,25,22,10,11,23,26,107,30,17,28,113,108,129,0]),([w65,w12,w8,w4,w1,w5,w3],[1,19,46,14,27,12,2,24,106,3,50,42,110,0]),([w9,w8,w0,w6,w4,w1,w5],[14,7,3,27,24,2,12,26,15,107,8,1,20,155,6,110,0]),([w47,w8,w0,w4,w1,w7,w3],[28,4,3,19,5,7,108,48,33,45,17,83,12,24,2,120,287,110,0]),([w16,w0,w1,w2,w22,w3],[107,15,25,5,11,1,8,6,4,66,7,38,32,9,18,115,0]),([w13,w17,w0,w6,w1,w5,w3],[1,11,3,14,2,4,18,117,8,35,12,13,5,78,31,0]),([w0,w6,w1,w2,w7,w3,w21],[1,4,3,7,5,6,117,25,10,8,137,152,130,146,0]),([w29,w16,w0,w1,w2,w7,w3],[1,4,22,7,5,32,117,25,19,3,2,11,81,222])]
noncomputable def stop_G6x27:=[([w8,w0,w6,w4,w1,w7,w3],[4,3,17,14,12,7,49,125,1,6,2,120,114,152,0]),([w87,w8,w0,w1,w5,w3,w10],[12,6,4,3,20,27,8,14,5,10,34,1,7,47,57,61,15,19,114,107,106]),([w0,w34,w6,w1,w2,w5,w3],[1,15,4,11,3,6,29,9,7,23,2,26,109,5,71,16,20,52,106,114,0]),([w9,w0,w6,w4,w2,w7,w3],[1,3,4,2,9,10,7,26,112,6,124,108,159,0]),([w8,w0,w4,w1,w7,w3,w21],[6,4,3,7,5,28,108,16,45,17,14,60,8,120,125,243,244,0]),([w17,w0,w6,w1,w5,w3,w10],[3,14,13,8,4,11,20,7,1,6,5,31,17,2,139,108,0]),([w9,w0,w34,w4,w2,w7,w3],[1,4,2,3,9,7,6,26,23,15,124,5,109,0])]
noncomputable def stop_G6x28:=[([w12,w14,w0,w4,w2,w7,w3],[4,2,44,41,40,1,7,5,43,113,17,22,75,48,110,106,108,0]),([w0,w4,w39,w2,w7,w3],[1,3,6,4,11,40,10,24,7,5,15,273,9,124,129,121,0]),([w132,w0,w4,w1,w2,w7,w3],[1,4,3,6,24,25,7,5,19,16,2,120,212,129,117,150]),([w0,w40,w1,w2,w7,w3],[117,1,25,3,4,5,7,10,37,9,18,44,26,2,113,136,0]),([w0,w40,w4,w1,w2,w7,w3],[1,3,4,24,25,10,9,26,11,7,6,2,117,156,0]),([w11,w8,w6,w1,w5,w3],[115,8,12,1,3,2,14,147,22,106,6,33,21,36,13,17,0]),([w32,w8,w6,w4,w1,w5,w3],[1,8,14,2,12,106,3,13,24,42,6,17,123,107,0])]
noncomputable def stop_G6x29:=[([w9,w0,w4,w36,w2,w5,w3],[5,9,2,1,4,8,31,6,11,13,111,38,16,12,27,110,108,0]),([w43,w0,w4,w1,w2,w3],[113,23,15,4,25,5,11,43,7,13,6,2,26,8,63,161,122,203,0]),([w33,w0,w6,w1,w2,w5,w3],[1,8,4,9,3,11,7,109,2,13,10,12,114,106,147,130,0]),([w47,w0,w6,w1,w2,w7,w3],[1,3,4,5,24,7,108,18,10,2,11,275,140,146,109,0]),([w15,w8,w112,w4,w1,w5,w3],[23,2,50,7,8,3,12,24,15,6,106,20,5,83,17,14,115]),([w0,w4,w51,w2,w7,w3],[120,5,25,43,1,3,6,4,11,10,9,7,113,26,121,0]),([w73,w0,w6,w1,w2,w7,w3],[1,3,4,10,11,51,18,5,91,25,17,2,55,21,168,108,140,146,0]),([w15,w0,w6,w1,w2,w7,w3],[1,4,3,10,11,7,9,23,26,29,5,109,6,16,2,24,114,0]),([w38,w4,w1,w2,w7,w3],[144,5,25,1,4,7,3,44,11,43,6,9,120,26,113,0])]
noncomputable def stop_G6x30:=[([w11,w0,w19,w1,w2,w5,w3],[2,4,11,18,34,8,31,29,26,1,9,23,118,35,10,12,21,0]),([w8,w0,w6,w1,w7,w3],[6,21,4,3,17,12,7,5,14,152,146,114,1,16,19,2,125,147,0]),([w15,w29,w0,w4,w1,w2,w7],[1,4,3,5,25,6,7,117,19,23,16,2,205]),([w109,w0,w19,w1,w2,w5,w3],[2,4,11,18,8,31,26,1,9,23,33,13,34,35,10,12,21,118,170,0]),([w136,w0,w19,w1,w2,w5,w3],[2,26,11,30,23,34,70,4,37,18,10,9,1,93,3,35,12,21,118,107]),([w9,w0,w4,w1,w2,w80,w3],[66,5,4,11,1,6,31,2,20,10,108,32,16,52,27,111,116,109,0])]
noncomputable def stop_G6x31:=[([w0,w116,w6,w1,w2,w5,w3],[1,15,4,11,10,9,115,13,22,132,107,106,110,0]),([w42,w0,w19,w1,w2,w5,w3],[1,4,11,3,6,46,24,65,34,29,10,2,35,109,16,27,9]),([w42,w0,w4,w39,w2,w5,w3],[1,46,29,11,3,24,20,31,2,15,80,35,4,5,6,27,9,109]),([w9,w17,w0,w6,w1,w5],[1,11,3,18,15,7,5,6,4,14,211,171,30,2,37,139,8,12,127,198,0]),([w9,w0,w6,w4,w26,w2,w5],[1,8,7,9,11,24,3,26,13,2,15,31,5,27,12,109]),([w9,w0,w34,w6,w1,w2,w5],[1,31,4,11,6,3,7,9,2,29,23,15,26,16,12,122,0]),([w29,w0,w4,w1,w2,w3,w21],[1,5,4,3,6,25,108,29,11,8,14,10,17,2,0])]
noncomputable def stop_G6x32:=[([w13,w0,w34,w1,w2,w5,w3],[1,4,9,3,5,2,11,31,34,20,71,6,16,109,13,15,48,52,27,0]),([w13,w0,w6,w1,w52,w5,w3],[1,11,3,4,14,2,5,18,6,8,13,78,59,31,35,12,21,123,0]),([w9,w0,w6,w2,w5,w3,w10],[1,4,11,9,3,7,5,13,6,114,31,12,2,35,108,135]),([w60,w0,w19,w1,w2,w5,w3],[2,20,11,18,34,8,31,4,13,9,1,110,37,10,21,111,170,0]),([w84,w0,w19,w1,w2,w5,w3],[4,11,2,1,3,5,20,10,37,18,9,13,70,30,21,107,106]),([w9,w8,w14,w4,w1,w5,w3],[7,5,14,23,6,12,2,27,110,8,13,108,64,111,0]),([w9,w8,w0,w4,w7,w3],[5,2,4,3,68,28,7,6,14,17,185,108,26,39,159,0]),([w9,w0,w4,w1,w2,w22,w3],[66,5,4,1,6,25,2,20,110,8,108,32,16,52,27,111,116,0]),([w0,w4,w23,w2,w5,w3,w10],[1,5,4,11,9,22,7,13,20,3,8,109,6,2,10,31,112,0])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BN (BL stop_G6x2) (BL stop_G6x3)) (BL stop_G6x4))) (BN (BN (BN (BL stop_G6x5) (BL stop_G6x6)) (BN (BL stop_G6x7) (BL stop_G6x8))) (BN (BN (BL stop_G6x9) (BL stop_G6x10)) (BN (BL stop_G6x11) (BL stop_G6x12))))) (BN (BN (BN (BN (BL stop_G6x13) (BL stop_G6x14)) (BN (BN (BL stop_G6x15) (BL stop_G6x16)) (BL stop_G6x17))) (BN (BN (BL stop_G6x18) (BL stop_G6x19)) (BN (BN (BL stop_G6x20) (BL stop_G6x21)) (BN (BL stop_G6x22) (BL stop_G6x23))))) (BN (BN (BN (BL stop_G6x24) (BL stop_G6x25)) (BN (BL stop_G6x26) (BL stop_G6x27))) (BN (BN (BL stop_G6x28) (BL stop_G6x29)) (BN (BN (BL stop_G6x30) (BL stop_G6x31)) (BL stop_G6x32))))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x11 : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x12 : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x13 : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x14 : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x15 : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x16 : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x17 : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x18 : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x19 : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x20 : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x21 : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x22 : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x23 : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x24 : K true stop_T stop_t 5 stop_D5 stop_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x25 : K true stop_T stop_t 5 stop_D5 stop_G6x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x26 : K true stop_T stop_t 5 stop_D5 stop_G6x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x27 : K true stop_T stop_t 5 stop_D5 stop_G6x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x28 : K true stop_T stop_t 5 stop_D5 stop_G6x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x29 : K true stop_T stop_t 5 stop_D5 stop_G6x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x30 : K true stop_T stop_t 5 stop_D5 stop_G6x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x31 : K true stop_T stop_t 5 stop_D5 stop_G6x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x32 : K true stop_T stop_t 5 stop_D5 stop_G6x32 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3)) (LL stop_B stop_W stop_I5 stop_C6x4))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x5) (LL stop_B stop_W stop_I5 stop_C6x6)) (LN (LL stop_B stop_W stop_I5 stop_C6x7) (LL stop_B stop_W stop_I5 stop_C6x8))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x9) (LL stop_B stop_W stop_I5 stop_C6x10)) (LN (LL stop_B stop_W stop_I5 stop_C6x11) (LL stop_B stop_W stop_I5 stop_C6x12))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x13) (LL stop_B stop_W stop_I5 stop_C6x14)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x15) (LL stop_B stop_W stop_I5 stop_C6x16)) (LL stop_B stop_W stop_I5 stop_C6x17))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x18) (LL stop_B stop_W stop_I5 stop_C6x19)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x20) (LL stop_B stop_W stop_I5 stop_C6x21)) (LN (LL stop_B stop_W stop_I5 stop_C6x22) (LL stop_B stop_W stop_I5 stop_C6x23))))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x24) (LL stop_B stop_W stop_I5 stop_C6x25)) (LN (LL stop_B stop_W stop_I5 stop_C6x26) (LL stop_B stop_W stop_I5 stop_C6x27))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x28) (LL stop_B stop_W stop_I5 stop_C6x29)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x30) (LL stop_B stop_W stop_I5 stop_C6x31)) (LL stop_B stop_W stop_I5 stop_C6x32))))))
noncomputable def stop_G7x0:=[([w0,w4,w1,w51,w2,w5,w3],[111,29,5,31,15,43,23,6,11,3,339,116,70,9,182,1,122,118,0]),([w15,w18,w0,w4,w1,w2,w5,w3],[11,4,80,1,29,24,6,39,20,10,107,110,2,13,9,106,115,116,0]),([w12,w14,w0,w4,w1,w2,w5,w3],[9,4,38,1,41,2,11,7,106,5,43,107,22,109,110,116,108,0]),([w15,w14,w0,w4,w1,w2,w5,w3],[2,29,4,6,8,1,7,9,5,106,15,43,115,11,22,10,116,202,107,0]),([w0,w4,w1,w39,w2,w5,w3],[1,6,4,11,38,3,80,24,29,20,5,274,212,126,15,9,133,2,7,111,118,0]),([w29,w0,w4,w1,w2,w7,w3],[108,5,1,3,4,40,7,6,44,29,11,25,10,26,2,120,129,136,245,175,0]),([w0,w4,w1,w2,w22,w3],[111,15,25,5,11,43,23,6,4,66,8,107,2,203,239,116,113,162,0]),([w0,w6,w4,w1,w26,w2,w5,w3],[1,4,11,3,9,8,24,20,13,119,112,5,2,10,197,0])]
noncomputable def stop_G7x1:=[([w18,w0,w6,w1,w2,w5,w3],[115,37,30,2,5,10,4,1,9,20,112,302,106,110,128,132,0]),([w8,w14,w4,w1,w5,w3],[111,5,8,230,13,2,12,49,27,23,7,14,106,6,194,17,0]),([w14,w0,w6,w1,w2,w5,w3],[115,8,5,9,4,1,2,11,7,283,128,6,18,22,106,10,114,132,0]),([w24,w0,w6,w1,w2,w5,w3],[115,15,37,10,7,5,9,3,4,18,337,63,106,1,73,110,114,128,132,0]),([w12,w0,w4,w2,w7,w3],[149,1,4,24,3,2,320,10,40,125,19,41,108,7,9,109,5,0]),([w9,w0,w34,w4,w1,w2,w5,w3],[1,4,11,3,6,7,9,2,31,26,29,126,23,5,52,12,109,0]),([w12,w0,w4,w2,w5,w3,w10],[1,4,11,10,41,31,2,3,46,9,13,108,119,84,7,8,29,317,58,5,109,318,106,0]),([w16,w0,w1,w2,w7,w3],[1,7,22,4,235,149,40,19,135,5,11,6,125,10,9,18,3,130,2,112,234,0]),([w16,w0,w1,w2,w5,w3,w10],[1,4,11,8,6,38,13,20,9,271,5,22,10,135,222,31,7,119,112,34,3,37,2,107,106,0]),([w0,w6,w1,w26,w2,w5,w3],[1,4,11,18,3,10,9,20,41,13,112,197,168,5,30,119,8,37,2,7,115,106,0]),([w9,w0,w6,w4,w1,w2,w5,w3],[1,7,11,3,9,26,2,126,112,8,13,6,12,108,190,0])]
noncomputable def stop_G7x2:=[([w15,w0,w4,w1,w39,w2,w5,w3],[1,4,11,3,29,24,5,15,20,26,23,133,77,2,7,9,109,0]),([w15,w9,w0,w4,w1,w2,w5,w3],[1,4,29,3,15,9,5,7,2,26,23,6,109,11,8,102,52,12,112,0]),([w14,w0,w4,w1,w2,w7,w3],[120,5,44,43,40,4,23,6,7,11,9,186,193,22,26,108,113,109,0]),([w24,w0,w4,w1,w2,w7,w3],[120,5,29,43,44,40,7,3,26,6,63,182,11,9,186,1,149,113,108,0]),([w0,w4,w1,w2,w5,w3,w64],[109,1,4,11,8,19,6,2,3,32,333,334,29,5,18,10,7,9,31,119,111,118,121,0]),([w18,w8,w4,w1,w5,w3],[111,39,19,157,304,1,10,2,12,14,24,3,7,106,50,20,0]),([w0,w6,w4,w1,w2,w5,w10],[1,11,4,10,3,24,38,9,20,119,13,112,138,151,154,6,109,2,107,0]),([w37,w0,w4,w1,w2,w7,w3],[108,5,25,120,4,24,7,129,39,10,11,9,26,109,0]),([w9,w11,w0,w4,w1,w2,w5,w3],[11,4,41,1,15,38,9,2,26,29,31,6,20,111,106,8,19,23,5,33,52,27,116,0]),([w0,w4,w1,w2,w5,w3,w98],[110,111,5,11,2,24,10,9,32,1,3,116,34,122,307,0]),([w13,w9,w0,w4,w1,w2,w5,w3],[1,4,9,3,11,7,5,2,31,126,6,13,112,12,108,190,109,0]),([w9,w8,w0,w4,w1,w5,w3],[5,12,4,3,2,27,7,6,14,172,190,157,243,26,8,20,15,106,111,108,0])]
noncomputable def stop_G7x3:=[([w9,w0,w6,w1,w2,w5,w3],[1,4,11,3,5,15,7,9,6,137,183,112,37,155,126,8,2,115,0]),([w0,w4,w1,w23,w2,w5,w3],[109,1,4,11,15,19,41,3,7,328,331,2,29,9,112,5,58,118,111,122,0]),([w0,w4,w1,w26,w2,w5,w3],[1,41,4,11,38,112,9,3,13,197,10,168,7,119,31,5,8,29,2,111,118,0])]
noncomputable def stop_G7x4:=[([w24,w12,w0,w4,w1,w2,w5,w3],[7,29,5,70,11,38,22,107,3,4,43,106,1,9,109,110,116,0]),([w24,w15,w0,w4,w1,w2,w5,w3],[15,7,29,10,6,9,4,3,106,5,43,1,107,11,22,115,116,0]),([w15,w0,w4,w1,w2,w5,w10],[1,4,11,38,6,8,24,29,3,20,26,133,13,262,23,5,10,9,119,84,34,2,110,107,205,112,0]),([w14,w0,w4,w1,w2,w5,w3,w10],[6,4,11,8,1,7,9,5,10,13,38,22,110,95,16,58,2,12,108,106,116,111,0]),([w24,w0,w4,w1,w2,w5,w3,w10],[6,7,29,8,9,22,4,38,5,10,110,1,11,111,3,82,16,106,58,2,12,119,121,116,0]),([w0,w6,w1,w2,w5,w10],[1,11,138,151,3,10,34,112,13,18,154,9,4,19,2,20,135,0]),([w16,w8,w0,w1,w5,w3],[106,7,2,12,27,290,34,4,39,54,291,3,19,14,21,1,20,17,163,123,0]),([w18,w0,w6,w4,w1,w2,w5,w3],[4,29,24,23,10,2,9,115,106,20,11,13,1,6,110,116,0]),([w14,w0,w6,w4,w1,w2,w5,w3],[8,4,9,2,1,11,7,106,23,43,22,107,6,10,191,148,116,0]),([w24,w0,w6,w4,w1,w2,w5,w3],[15,7,29,10,9,3,4,22,106,2,11,43,1,115,6,128,116])]
noncomputable def stop_G7x5:=[([w8,w0,w4,w1,w7,w3],[6,28,186,4,169,24,5,157,12,7,14,3,17,26,108,125,2,200,0]),([w17,w0,w6,w1,w5,w3],[3,35,11,1,214,8,134,20,34,177,139,14,132,123,198,4,13,17,0]),([w15,w0,w4,w1,w2,w7,w3],[1,4,3,10,11,6,43,29,7,26,5,133,23,265,149,9,24,44,2,120,129,108,112,202,0]),([w17,w0,w6,w4,w1,w5,w3],[180,2,11,3,1,4,8,14,214,20,24,123,6,139,17,0]),([w47,w0,w4,w1,w2,w7,w3],[108,25,1,3,4,41,7,136,19,44,85,40,5,10,11,24,120,129,169,0]),([w0,w6,w1,w2,w7,w3],[1,3,140,6,18,5,10,11,112,9,152,4,7,117,149,2,148,0])]
noncomputable def stop_G7x6:=[([w11,w0,w6,w1,w2,w5,w3],[115,8,11,106,4,2,9,6,18,34,10,132,1,148,122,0]),([w9,w0,w6,w4,w1,w2,w5],[1,4,11,3,31,24,2,126,183,9,112,137,38,8,7,155,13,6,107,0]),([w15,w112,w0,w4,w1,w2,w5,w3],[2,29,4,6,24,8,11,26,5,107,15,85,23,1,10,9,106,115,0]),([w11,w8,w4,w1,w5,w3],[106,111,2,1,12,10,200,22,6,19,27,14,13,33,21,219,118,0]),([w13,w0,w4,w1,w2,w5,w3],[1,4,11,3,41,15,38,9,189,156,2,112,5,29,31,126,6,8,109,7,111,118,131,0]),([w42,w12,w0,w4,w1,w2,w5,w3],[1,4,29,65,46,31,11,24,3,2,109,6,8,5,78,27,9,112,126,0]),([w42,w15,w0,w4,w1,w2,w5,w3],[1,46,11,65,4,29,2,24,10,3,15,109,5,77,7,9,133,0]),([w32,w0,w6,w4,w1,w2,w5,w3],[8,4,9,2,1,11,106,107,23,24,3,6,10,123,134,148,116,0]),([w57,w0,w6,w4,w1,w2,w5,w3],[15,4,29,10,9,3,24,115,106,2,11,1,67,6,128,134,123,116])]
noncomputable def stop_G7x7:=[([w16,w14,w0,w1,w2,w5,w3],[107,8,4,5,11,1,38,6,7,297,2,106,9,34,18,22,10,174,115,0]),([w60,w0,w4,w1,w2,w5,w3,w10],[6,20,11,8,38,4,13,5,10,9,31,1,29,16,58,2,27,110,107,108,166,0]),([w84,w0,w4,w1,w2,w5,w3,w10],[6,4,29,23,20,9,22,31,10,13,11,110,3,5,16,8,58,2,27,107,119,166,0]),([w0,w6,w4,w1,w2,w7,w3],[1,3,4,10,11,43,9,7,149,140,112,152,6,117,2,120,169,148,0]),([w0,w19,w1,w2,w5,w3,w10],[1,4,11,6,10,38,3,9,20,13,112,184,187,5,31,158,119,26,2,7,0]),([w0,w19,w4,w1,w2,w5,w3,w10],[1,4,9,3,11,8,31,26,20,13,112,6,119,10,2,27,0]),([w42,w0,w4,w1,w2,w5,w3,w10],[1,4,29,65,46,6,9,31,10,3,11,109,5,8,58,2,27,112,119,0]),([w65,w12,w0,w4,w1,w2,w5,w3],[4,29,19,46,11,1,31,2,106,24,109,9,110,107,0]),([w133,w15,w0,w4,w1,w2,w5,w3],[15,26,29,10,11,4,1,3,24,107,2,23,180,9,115,0]),([w11,w0,w4,w1,w2,w5,w3,w10],[4,11,8,38,6,1,10,29,20,26,31,9,106,23,5,111,33,41,58,2,27,19,0]),([w9,w0,w4,w2,w5,w3,w10],[1,5,4,11,9,3,2,10,38,247,13,6,15,8,248,7,108,31,29,26,20,0])]
noncomputable def stop_G7x8:=[([w0,w4,w1,w2,w7,w3,w21],[108,5,1,4,40,3,7,44,6,9,25,10,129,26,136,8,120,175,244,169,0]),([w18,w16,w0,w1,w2,w5,w3],[107,37,19,4,5,10,1,2,7,135,34,9,234,106,18,110,115,0]),([w24,w16,w0,w1,w2,w5,w3],[107,15,37,7,4,3,10,5,38,336,6,9,106,128,1,34,22,167,0]),([w87,w0,w1,w2,w5,w3,w10],[1,4,11,6,8,38,13,20,9,34,3,135,253,10,246,5,31,119,112,37,15,7,107,106,0]),([w32,w0,w6,w1,w2,w5,w3],[115,8,9,4,1,2,11,217,6,18,128,41,106,3,132,10,114,123,134,0]),([w57,w0,w6,w1,w2,w5,w3],[115,15,37,10,4,9,3,6,18,128,34,315,1,106,67,132,191,114,134,0]),([w0,w34,w4,w1,w2,w5,w3],[195,13,4,24,2,11,23,251,29,38,6,3,133,26,9,39,15,5,7,111,118,0])]
noncomputable def stop_G7x9:=[([w9,w0,w6,w1,w2,w5],[112,1,4,137,3,183,5,11,9,18,155,6,2,8,7,13,126,0]),([w8,w0,w6,w4,w1,w5,w3],[106,2,12,4,49,3,8,14,134,229,7,1,20,6,114,17,111,128,0]),([w8,w0,w4,w1,w5,w3,w10],[6,12,4,3,8,27,20,14,166,157,241,242,26,7,10,5,106,2,108,111,0]),([w15,w0,w4,w1,w2,w5,w3,w10],[1,4,29,8,6,9,3,20,26,23,119,13,7,133,11,5,10,2,112,0]),([w0,w67,w4,w1,w2,w5,w3],[107,110,2,11,84,23,39,116,10,19,9,1,51,30,111,106,0]),([w12,w8,w0,w4,w1,w5,w3],[106,12,4,27,2,46,3,14,19,5,224,296,7,157,33,24,111,108,0]),([w15,w8,w0,w4,w1,w5,w3],[106,2,12,4,49,3,293,202,15,7,8,26,29,6,5,14,1,20,17,110,111,123,0]),([w0,w35,w4,w1,w2,w5,w3],[107,24,2,11,3,1,10,208,116,38,9,111,128,165,0]),([w0,w6,w1,w2,w5,w3,w10],[1,4,11,3,10,9,6,20,13,138,112,151,5,154,7,135,2,115,119,0])]
noncomputable def stop_G7x10:=[([w58,w0,w4,w1,w2,w5,w3],[107,24,2,11,23,39,10,116,106,9,285,38,5,111,121,0]),([w9,w16,w0,w1,w2,w5,w3],[1,4,11,5,22,7,15,6,38,9,237,135,261,37,31,126,8,34,2,3,107,106,112,0]),([w0,w35,w1,w2,w5,w3],[111,5,30,2,11,10,3,208,1,38,9,165,116,128,107,122,0]),([w13,w12,w0,w4,w1,w2,w5,w3],[1,4,9,3,11,31,2,109,5,15,13,78,24,12,27,119,133,108,224,114,0])]
noncomputable def stop_G7x11:=[([w8,w0,w6,w1,w5,w3],[2,12,229,128,20,134,8,3,14,39,21,4,7,5,106,114,1,17,111,0]),([w0,w4,w1,w62,w2,w5,w3],[110,34,111,9,15,24,11,10,19,305,1,116,2,118,122,0]),([w0,w4,w1,w36,w2,w5,w3],[111,31,5,11,98,43,23,4,6,13,9,284,193,116,63,107,118,0]),([w11,w0,w4,w1,w2,w7,w3],[125,120,25,4,19,41,7,6,10,1,11,9,23,5,33,18,2,233,200,0]),([w24,w9,w0,w4,w1,w2,w5,w3],[6,7,29,15,9,4,3,2,5,38,110,1,11,8,22,82,16,52,12,126,111,118,0]),([w9,w0,w4,w2,w7,w3],[1,3,5,255,2,9,10,40,6,108,4,185,7,124,175,0]),([w48,w9,w0,w4,w1,w2,w5,w3],[6,4,11,7,1,5,9,39,2,38,172,22,10,52,12,110,108,111,0])]
noncomputable def stop_G7x12:=[([w42,w0,w4,w1,w2,w5,w3],[1,4,11,6,2,38,65,46,29,24,10,332,5,173,3,8,9,15,109,7,111,118,112,133,119,0]),([w0,w19,w1,w2,w5,w3],[112,1,4,187,3,184,11,34,31,2,9,158,18,10,13,26,7,119,0]),([w0,w19,w4,w1,w2,w5,w3],[1,2,11,38,4,3,10,24,9,184,119,187,112,26,158,13,6,7,111,0]),([w12,w0,w6,w1,w2,w5,w3],[1,4,11,3,5,24,2,46,9,112,324,325,106,41,43,18,13,7,115,109,0]),([w15,w0,w6,w1,w2,w5,w3],[1,2,4,11,3,6,43,10,278,29,15,9,23,106,279,26,5,7,115,114,0]),([w13,w0,w6,w4,w1,w2,w5,w3],[1,4,11,3,9,2,24,126,189,8,13,5,109,134,112,0]),([w9,w14,w0,w4,w1,w2,w5,w3],[5,9,4,6,7,1,11,2,38,13,110,8,22,108,95,16,52,12,111,118,0]),([w0,w6,w4,w1,w2,w5,w3,w10],[1,4,9,3,11,8,20,13,119,7,112,6,10,2,108,241,109,0]),([w13,w0,w6,w1,w2,w5,w3],[1,4,11,3,15,9,18,41,189,112,156,5,37,30,8,2,31,7,115,106,126,134,0]),([w15,w9,w0,w4,w1,w2,w5],[1,4,11,2,5,3,38,24,29,15,6,263,206,109,23,9,26,8,7,110,112,107,133,0]),([w9,w77,w0,w4,w1,w2,w5,w3],[5,9,7,22,4,6,29,2,38,172,10,11,1,3,16,52,12,111,110,0])]
noncomputable def stop_D7:=(BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BN (BL stop_G7x3) (BL stop_G7x4)))) (BN (BN (BN (BL stop_G7x5) (BL stop_G7x6)) (BN (BL stop_G7x7) (BL stop_G7x8))) (BN (BN (BL stop_G7x9) (BL stop_G7x10)) (BN (BL stop_G7x11) (BL stop_G7x12)))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LN (LL stop_B stop_W stop_I6 stop_C7x3) (LL stop_B stop_W stop_I6 stop_C7x4)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LL stop_B stop_W stop_I6 stop_C7x6)) (LN (LL stop_B stop_W stop_I6 stop_C7x7) (LL stop_B stop_W stop_I6 stop_C7x8))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LL stop_B stop_W stop_I6 stop_C7x10)) (LN (LL stop_B stop_W stop_I6 stop_C7x11) (LL stop_B stop_W stop_I6 stop_C7x12)))))
noncomputable def stop_G8x0:=[([w18,w0,w4,w1,w2,w5,w3],[111,29,19,39,2,121,4,308,10,1,24,20,11,9,106,5,118,116,0]),([w14,w0,w4,w1,w2,w5,w3],[111,5,8,239,43,11,1,2,38,9,193,118,106,116,22,10,131,141,0]),([w24,w0,w4,w1,w2,w5,w3],[111,15,29,5,43,338,3,38,22,6,10,106,2,11,9,182,116,1,118,131,141,122,0]),([w9,w0,w4,w1,w2,w5,w3],[1,5,4,11,121,254,175,3,38,6,9,172,126,7,2,8,13,111,0]),([w16,w0,w1,w2,w5,w3],[2,292,3,11,267,34,38,122,1,10,106,135,5,4,9,6,18,13,7,123,0])]
noncomputable def stop_G8x1:=[([w8,w0,w4,w1,w5,w3],[6,2,12,27,118,4,301,131,24,8,7,14,3,5,106,39,20,157,17,141,0]),([w12,w0,w4,w1,w2,w5,w3],[1,4,11,31,3,108,122,2,335,311,19,9,106,41,121,38,109,5,13,24,7,111,131,0]),([w15,w0,w4,w1,w2,w5,w3],[1,2,4,11,122,266,268,3,43,15,23,29,10,106,133,26,5,9,6,7,111,123,0]),([w0,w6,w1,w2,w5,w3],[1,2,123,11,3,215,8,34,18,128,4,9,112,122,13,10,7,0]),([w0,w6,w4,w1,w2,w5,w3],[1,2,123,11,3,215,8,122,43,4,128,9,112,13,6,10,7,111,131,0]),([w0,w4,w1,w2,w7,w3],[1,3,6,258,40,24,5,10,11,121,129,9,4,149,7,108,0]),([w11,w0,w4,w1,w2,w5,w3],[106,111,2,11,31,4,10,310,41,233,1,9,23,5,18,122,116,0]),([w0,w4,w1,w2,w5,w3,w10],[1,6,257,11,245,3,121,38,4,9,13,166,10,119,20,5,2,7,111,122,0])]
noncomputable def stop_D8:=(BN (BL stop_G8x0) (BL stop_G8x1))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1))
noncomputable def stop_G9x0:=[([w0,w4,w1,w2,w5,w3],[1,6,2,141,11,38,3,161,24,10,118,9,4,122,5,7,121,13,0])]
noncomputable def stop_D9:=(BL stop_G9x0)
theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (16339313180440309519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 301407128579771645237749565278186942223
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨32, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨32, by omega⟩ ⟨34, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨34, by omega⟩ ⟨35, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨32, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨34, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨35, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 10) :
    ∀ k, k < 10 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [13]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127590__k12

theorem PEqualNP.Outside.V_meta_127590__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16339313180440309519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16339313180440309519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127590__k12.Main.upper, PEqualNP.Outside.V_meta_127590__k12.LB.lower⟩
