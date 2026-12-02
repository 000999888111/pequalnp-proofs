import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128793__k12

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
def w0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w1:=0xcccccccccccccccccccccccccccccccc
def w2:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w3:=0xffffffff00000000ffffffff00000000
def w4:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w5:=0xffff0000ffff0000ffff0000ffff0000
def w6:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w7:=0xf0f0f0f000000000f0f0f0f00000000
def w8:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w9:=0xaaaaaaaa00000000aaaaaaaa
def w10:=0x5555ffff000000005555ffff00000000
def w11:=0x55555555000000005555555500000000
def w12:=0xffff000000000000ffff000000000000
def w13:=0xf0f00000f0f00000f0f00000f0f0000
def w14:=0xaaaaaaaa00000000aaaaaaaa00000000
def w15:=0x5050f0f0000000005050f0f00000000
def w16:=0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a
def w17:=0x88888888888888888888888888888888
def w18:=0xff55ffffff00ff00ff55ffffff00ff00
def w19:=0xfafaf0f000000000fafaf0f000000000
def w20:=0xaaaa000000000000aaaa000000000000
def w21:=0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w22:=0xaaaaaaaaaaaa0000aaaaaaaaaaaa
def w23:=0xff55ff55ff00ff00ff55ff55ff00ff00
def w24:=0xaaaa0000ffff0000aaaa0000ffff0000
def w25:=0x55555555aaaaaaaa55555555aaaaaaaa
def w26:=0xddddffffccccccccddddffffcccccccc
def w27:=0x5555ffffaaaaaaaa5555ffffaaaaaaaa
def w28:=0xddddddddccccccccddddddddcccccccc
def w29:=0xcccccccceeeeeeeecccccccceeeeeeee
def w30:=0xf0f0f0f0fafafafaf0f0f0f0fafafafa
def w31:=0xff00ff00ffaaffaaff00ff00ffaaffaa
def w32:=0x88888888cccccccc88888888cccccccc
def w33:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w34:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w35:=0xafafafafaaaaaaaaafafafafaaaaaaaa
def w36:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w37:=0x88880000cccccccc88880000cccccccc
def w38:=0xffff000055550000ffff000055550000
def w39:=0xee00ee00ee00ee00ee00ee00ee00ee
def w40:=0xff00ff00cc00cc00ff00ff00cc00cc
def w41:=0x33333333000000003333333300000000
def w42:=0xffffffffccccccccffffffffcccccccc
def w43:=0xeeeeeeee00000000eeeeeeee
def w44:=0x77770000777700007777000077770000
def w45:=0x55550000555500005555000055550000
def w46:=0x5555ffff0000aaaa5555ffff0000aaaa
def w47:=0xcccccccc44444444cccccccc44444444
def w48:=0xeeeeeeee00000000eeeeeeee00000000
def w49:=0x22222222222222222222222222222222
def w50:=0xa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa
def w51:=0xcccc0000cccc0000cccc0000cccc0000
def w52:=0xffff0000aaaa0000ffff0000aaaa0000
def w53:=0xffffffffaaaa0000ffffffffaaaa0000
def w54:=0xee00cc00ee00cc00ee00cc00ee00cc
def w55:=0x5050f0faaaaaaaa05050f0faaaaaaaa
def w56:=0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c
def w57:=0xeeeecccceeeecccceeeecccceeeecccc
def w58:=0xffffff00ffffff00ffffff00ffffff00
def w59:=0xaaaa0000aaaa0000aaaa0000aaaa
def w60:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w61:=0xff000000ff000000ff000000ff0000
def w62:=0xbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa
def w63:=0xf0f0f0faaaaaaaa0f0f0f0faaaaaaaa
def w64:=0x22220000222200002222000022220000
def w65:=0xf000f000f000f000f000f000f000f0
def w66:=0xf000f000f000f000f000f000f000f00
def w67:=0x55005500550055005500550055005500
def w68:=0x55555555444444445555555544444444
def w69:=0xff00ffaaff00ffaaff00ffaaff00ffaa
def w70:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w71:=0xafaf0f0faaaa0000afaf0f0faaaa0000
def w72:=0xcccceeeeeeeeeeeecccceeeeeeeeeeee
def w73:=0xf000f000f000f000f000f000f000f000
def w74:=0xfafaf0f0f0f0f0f0fafaf0f0f0f0f0f0
def w75:=0xff55ff00ff55ff00ff55ff00ff55ff00
def w76:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w77:=0xf0f0f0f0a0a00000f0f0f0f0a0a0000
def w78:=0x32323232323232323232323232323232
def w79:=0x33223322332233223322332233223322
def w80:=0x50505050505050505050505050505050
def w81:=0x88888888aaaaaaaa88888888aaaaaaaa
def w82:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w83:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w84:=0xfafafafafafafafafafafafafafafafa
def w85:=0xff000000ff000000ff000000ff000000
def w86:=0xff00ffaaffaaffaaff00ffaaffaaffaa
def w87:=0xffffffff22222222ffffffff22222222
def w88:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w89:=0x8888cccc8888cccc8888cccc8888cccc
def w90:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w91:=0xaaaaffaaaaaaffaaaaaaffaaaaaaffaa
def w92:=0xddddffffcccceeeeddddffffcccceeee
def w93:=0xeeee0000eeee0000eeee0000eeee0000
def w94:=0xff55ffffff00ffaaff55ffffff00ffaa
def w95:=0xff77ff00ff77ff00ff77ff00ff77ff00
def w96:=0xffff000011110000ffff000011110000
def w97:=0xffff0000cccc0000ffff0000cccc0000
def w98:=0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w99:=0xaaaa000000000000aaaa0000
def w100:=0xff000000ff000000ff000000ff00
def w101:=0xffaa0000ffaa0000ffaa0000ffaa
def w102:=0x5050f0f00000a0a05050f0f00000a0a
def w103:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w104:=0x2222aaaa2222aaaa2222aaaa2222aaaa
def w105:=0x55550000000000005555000000000000
def w106:=0x5555ffff4444cccc5555ffff4444cccc
def w107:=0xaaaa0000bbbb0000aaaa0000bbbb0000
def w108:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w109:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w110:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w111:=0xcccc444444444444cccc444444444444
def w112:=0xcccc8888cccc8888cccc8888cccc8888
def w113:=0xcccccc00cccccc00cccccc00cccccc00
def w114:=0xcccccccceeeecccccccccccceeeecccc
def w115:=0xdddddddd00000000dddddddd00000000
def w116:=0xeeee000000000000eeee000000000000
def w117:=0xf8f80000f8f80000f8f80000f8f80000
def w118:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w119:=0xff00ff00ffaaff00ff00ff00ffaaff00
def w120:=0xffff000022220000ffff000022220000
def w121:=0xffff5555aaaa0000ffff5555aaaa0000
def w122:=0xfafaf0f000000000fafaf0f0
def w123:=0xff00cc00cc00cc00ff00cc00cc00cc
def w124:=0xff00ff00ee00ee00ff00ff00ee00ee
def w125:=0x7070000070700000707000007070000
def w126:=0x33333333222222223333333322222222
def w127:=0x88880000888800008888000088880000
def w128:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w129:=0xaa00ff00aa00ff00aa00ff00aa00ff00
def w130:=0xaaaa000088880000aaaa000088880000
def w131:=0xaaaaaaaa88888888aaaaaaaa88888888
def w132:=0xbbbb0000aaaa0000bbbb0000aaaa0000
def w133:=0xc8c8c0c0ccccccccc8c8c0c0cccccccc
def w134:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w135:=0xcdcdcfcfcccccccccdcdcfcfcccccccc
def w136:=0xcfcfcfcfcccccccccfcfcfcfcccccccc
def w137:=0xddddffff00000000ddddffff00000000
def w138:=0xf0f0f0f0aaaaaaaaf0f0f0f0aaaaaaaa
def w139:=0xf0f0f0f0fafaf0f0f0f0f0f0fafaf0f0
def w140:=0xf2f2f0f0f2f2f0f0f2f2f0f0f2f2f0f0
def w141:=0xfafaf0f0fffff0f0fafaf0f0fffff0f0
def w142:=0xff05ff0fff00ff00ff05ff0fff00ff00
def w143:=0xffff00aaffff00aaffff00aaffff00aa
def w144:=0xffffccccccccccccffffcccccccccccc
def w145:=0xffffffffeeeeeeeeffffffffeeeeeeee
def w146:=0xa0aaaaaaaaa00000a0aaaaaaaaa
def w147:=0xeeeeeeeeeeee0000eeeeeeeeeeee
def w148:=0xffffaaaaaaaa0000ffffaaaaaaaa
def w149:=0x88000000cc00cc0088000000cc00cc
def w150:=0xff00aa00ff00aa00ff00aa00ff00aa
def w151:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w152:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w153:=0xd0d0f0f0c0c0c0c0d0d0f0f0c0c0c0c
def w154:=0xf0f0f0f020202020f0f0f0f02020202
def w155:=0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e
def w156:=0x11113333000000001111333300000000
def w157:=0x30303030303030303030303030303030
def w158:=0x33330000000000003333000000000000
def w159:=0x44444444444444444444444444444444
def w160:=0x55ff000055ff000055ff000055ff0000
def w161:=0x88888888444444448888888844444444
def w162:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w163:=0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w164:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w165:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w166:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w167:=0xaaaa000055550000aaaa000055550000
def w168:=0xaaaa00aaaaaa00aaaaaa00aaaaaa00aa
def w169:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w170:=0xafaf0000aaaa0000afaf0000aaaa0000
def w171:=0xafafaaaaafafaaaaafafaaaaafafaaaa
def w172:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w173:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w174:=0xcccc00cccccc00cccccc00cccccc00cc
def w175:=0xcccc4444cccc4444cccc4444cccc4444
def w176:=0xddddccccccccccccddddcccccccccccc
def w177:=0xddddddddeeeeeeeeddddddddeeeeeeee
def w178:=0xf0f0f0f0fefefefef0f0f0f0fefefefe
def w179:=0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa
def w180:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w181:=0xff005500ff005500ff005500ff005500
def w182:=0xff11ff33ff00ff00ff11ff33ff00ff00
def w183:=0xff55ff00ff00ff00ff55ff00ff00ff00
def w184:=0xff55ff55ffaaffaaff55ff55ffaaffaa
def w185:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w186:=0xffddffffffccffccffddffffffccffcc
def w187:=0xffff0000eeee0000ffff0000eeee0000
def w188:=0xffffffaaffffffaaffffffaaffffffaa
def w189:=0x500050005000500050005000500050
def w190:=0x550000005500000055000000550000
def w191:=0x88008800cc00cc0088008800cc00cc
def w192:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w193:=0xaaffaa00aaffaa00aaffaa00aaffaa
def w194:=0xee00ee00cc00cc00ee00ee00cc00cc
def w195:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w196:=0xffff0000ffff0000ffff0000ffff00
def w197:=0x5000500050005000500050005000500
def w198:=0x5050f0f0a0a0a0a05050f0f0a0a0a0a
def w199:=0x58d0f0f00cc00cc058d0f0f00cc00cc
def w200:=0xaaa00aa0aaa00aa0aaa00aa0aaa00aa
def w201:=0xccc00cc0ccc00cc0ccc00cc0ccc00cc
def w202:=0xf050f0f0f000f000f050f0f0f000f00
def w203:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w204:=0xf0f08080f0f08080f0f08080f0f0808
def w205:=0x10101010101010101010101010101010
def w206:=0x11001100110011001100110011001100
def w207:=0x11111111000000001111111100000000
def w208:=0x20222022202220222022202220222022
def w209:=0x22022202220222022202220222022202
def w210:=0x2f2f0000222200002f2f000022220000
def w211:=0x2f2f0f0f222200002f2f0f0f22220000
def w212:=0x2f2f2f2f222222222f2f2f2f22222222
def w213:=0x32223222322232223222322232223222
def w214:=0x3322ffaa3322ffaa3322ffaa3322ffaa
def w215:=0x33323332333233323332333233323332
def w216:=0x33770000337700003377000033770000
def w217:=0x45454545444444444545454544444444
def w218:=0x50005000500050005000500050005000
def w219:=0x55505550555055505550555055505550
def w220:=0x55555500555555005555550055555500
def w221:=0x5555aaaa5555aaaa5555aaaa5555aaaa
def w222:=0x5555ffff4444eeee5555ffff4444eeee
def w223:=0x5555ffffaaaa00005555ffffaaaa0000
def w224:=0x55ff550055ff550055ff550055ff5500
def w225:=0x77227722772277227722772277227722
def w226:=0x77330000773300007733000077330000
def w227:=0x77772222777722227777222277772222
def w228:=0x77777700777777007777770077777700
def w229:=0x7777aaaa7777aaaa7777aaaa7777aaaa
def w230:=0x8800ff008800ff008800ff008800ff00
def w231:=0x88880000444444448888000044444444
def w232:=0x88880000cccc444488880000cccc4444
def w233:=0x8a8a8a8a888888888a8a8a8a88888888
def w234:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w235:=0x8c8c88888c8c88888c8c88888c8c8888
def w236:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w237:=0x8f8f88888f8f88888f8f88888f8f8888
def w238:=0xa0a00000aaaa0000a0a00000aaaa0000
def w239:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w240:=0xaaff0000aaff0000aaff0000aaff0000
def w241:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w242:=0xaf00af00af00af00af00af00af00af00
def w243:=0xbaba0000bbbb0000baba0000bbbb0000
def w244:=0xbabababababababababababababababa
def w245:=0xccdcccdcccdcccdcccdcccdcccdcccdc
def w246:=0xcdcccdcccdcccdcccdcccdcccdcccdcc
def w247:=0xcececececececececececececececece
def w248:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w249:=0xd8d8f0f0ccccccccd8d8f0f0cccccccc
def w250:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w251:=0xddddffff8888aaaaddddffff8888aaaa
def w252:=0xddddffffeeeeeeeeddddffffeeeeeeee
def w253:=0xe0e0e0e0eeeeeeeee0e0e0e0eeeeeeee
def w254:=0xe0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0
def w255:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w256:=0xecfcecfcecfcecfcecfcecfcecfcecfc
def w257:=0xeeee0000ffff0000eeee0000ffff0000
def w258:=0xeeeeeeeecccccccceeeeeeeecccccccc
def w259:=0xeefeeefeeefeeefeeefeeefeeefeeefe
def w260:=0xef00ef00ef00ef00ef00ef00ef00ef00
def w261:=0xefccefccefccefccefccefccefccefcc
def w262:=0xefeeefeeefeeefeeefeeefeeefeeefee
def w263:=0xf000ff00f000ff00f000ff00f000ff00
def w264:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w265:=0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0
def w266:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w267:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w268:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w269:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w270:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w271:=0xfaaaffaafaaaffaafaaaffaafaaaffaa
def w272:=0xfad8f0f0ffccffccfad8f0f0ffccffcc
def w273:=0xff0fff00ff0fff00ff0fff00ff0fff00
def w274:=0xff11ff11ff00ff00ff11ff11ff00ff00
def w275:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w276:=0xff550000ff550000ff550000ff550000
def w277:=0xff55ffffffaaffaaff55ffffffaaffaa
def w278:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w279:=0xffaaff00ffaaff00ffaaff00ffaaff00
def w280:=0xffddffddffccffccffddffddffccffcc
def w281:=0xfffafffafffafffafffafffafffafffa
def w282:=0xffff5500ffff5500ffff5500ffff5500
def w283:=0xffff8888ffff8888ffff8888ffff8888
def w284:=0xffffaa00ffffaa00ffffaa00ffffaa00
def w285:=0xffffffff22220000ffffffff22220000
def s1_T : Nat := 0x7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,9,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (1,0)) (RL (6,0))) (RL (4,0))) (RN (RL (6,7)) (RL (3,0)))) (RN (RN (RL (2,0)) (RL (3,7))) (RN (RL (5,7)) (RL (5,0))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0:=[([w2,w247,w4],[2,3,5,6,1]),([w234,w1,w4],[1,3,2,6,5]),([w2,w1,w266],[2,4,3,5,1]),([w2,w1,w248],[1,3,2,6,4])]
noncomputable def s1_G2x1:=[([w236,w2,w4],[1,4,2,6,5]),([w241,w1,w4],[1,3,5,6]),([w2,w172,w1],[1,6,4,2,3]),([w128,w1,w84],[2,4,8]),([w165,w1,w4],[1,3,2,4]),([w2,w1,w267],[1,3,5,4,2]),([w2,w250,w4],[1,3,2,4]),([w2,w110,w180],[1,3,9]),([w2,w173,w4],[1,3,2,4]),([w244,w1,w4],[1,3,2,4]),([w17,w33,w4],[5,6,7])]
noncomputable def s1_D2:=(BN (BL s1_G2x0) (BL s1_G2x1))
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x1 : K true s1_T s1_t 1 s1_D1 s1_G2x1 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LN (LL s1_B s1_W s1_I1 s1_C2x0) (LL s1_B s1_W s1_I1 s1_C2x1))
noncomputable def s1_G3x0:=[([w128,w2,w1,w4],[2,4,3,6,5,1,0]),([w151,w2,w1,w4],[2,4,1,6,3,5,8,0]),([w80,w2,w1,w4],[2,4,3,5,1,6,8,0]),([w2,w1,w4,w84],[2,4,3,6,1,5,0]),([w157,w2,w1,w4],[1,3,4,5,2,6,9,0]),([w2,w1,w4,w180],[1,3,4,6,2,5,0]),([w2,w110,w1,w4],[1,3,4,6,5,2,0]),([w152,w2,w1,w4],[1,3,2,6,5,4,9,0]),([w17,w2,w1,w4],[5,6,3,4,2,1,0]),([w2,w1,w33,w4],[5,6,3,4,1,2,0]),([w49,w2,w1,w4],[5,6,1,4,2,3,7,0]),([w159,w2,w1,w4],[5,6,3,2,1,4,7,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
noncomputable def s1_G4x0:=[([w2,w1,w4],[1,3,2,4,5,6,0])]
noncomputable def s1_D4:=(BL s1_G4x0)
theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LL s1_B s1_W s1_I3 s1_C4x0)
theorem s1_L : LowN true s1_R s1_T 5 := lowSearchT s1_B s1_I4 63 (rfl)
def s2_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,5,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w2,w173],[1,2]),([w165,w1],[1,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w152,w2,w1],[1,2,5,3,0]),([w2,w110,w1],[1,2,4]),([w128,w2,w1],[3,4,2]),([w151,w2,w1],[3,4,1,5,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w2,w1,w4],[1,2,3,4,5,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x1ff21ff21ff21ff21ff21ff21ff21ff2
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3]),(0x55555555555555555555555555555555,4,[2,3,1])]
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s3_B s1_B s1_L rfl,mkSlice (w:=0) s3_B s2_B s2_L rfl,by simp⟩
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (1,[])) (RL (1,[(2,0,2)]))) (RL (0,[(0,1,2)]))) (RN (RL (0,[(0,1,2),(1,1,2)])) (RL (1,[(2,1,2)])))) (RN (RN (RN (RL (0,[(2,1,2),(1,3,0)])) (RL (0,[(1,0,1)]))) (RL (0,[(2,1,2),(3,3,0)]))) (RN (RL (0,[(3,1,2)])) (RL (0,[(1,0,2)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (0,[(1,0,1),(0,0,1)]))) (RL (0,[(3,1,2),(3,3,0)]))) (RN (RL (0,[(1,1,2)])) (RL (0,[(1,0,2),(0,0,2)])))) (RN (RN (RL (0,[(3,1,2),(1,3,0)])) (RL (0,[(3,0,2)]))) (RN (RL (0,[(2,1,2)])) (RL (0,[(3,0,1)]))))))
def s3_t : Tabs := (19,21,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RN (RN (RL (12,14)) (RL (11,14))) (RL (5,13))) (RN (RN (RL (9,13)) (RL (5,0))) (RL (6,14)))) (RN (RN (RN (RL (12,13)) (RL (1,2))) (RL (6,3))) (RN (RL (8,0)) (RL (12,0))))) (RN (RN (RN (RN (RL (1,0)) (RL (6,2))) (RL (11,3))) (RN (RL (4,0)) (RL (10,14)))) (RN (RN (RN (RL (1,3)) (RL (9,0))) (RL (7,14))) (RN (RL (7,3)) (RL (10,3)))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w79,w254,w0],[6,3,2,9,7]),([w78,w260,w4],[7,2,5,11,1])]
noncomputable def s3_D2:=(BL s3_G2x0)
theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0:=[([w103,w2,w1,w4],[2,10,1,4,3,5,6,22,23]),([w82,w259,w4,w0],[11,12,7,5,2,3,22]),([w2,w256,w4,w0],[2,18,7,9,4,1,11]),([w108,w82,w4,w0],[2,11,4,1,3,5]),([w103,w2,w1,w76],[2,1,4,5,14,3,6])]
noncomputable def s3_G3x1:=[([w215,w2,w4,w0],[4,1,3,8,10,11,12,5]),([w213,w2,w4,w0],[4,6,5,7,3,10,22]),([w103,w2,w1,w0],[2,8,5,1,4,3,22]),([w83,w262,w4,w0],[11,12,6,9,2,3,16,22]),([w205,w78,w4,w0],[7,9,2,3,5,11,39,0]),([w206,w79,w4,w0],[6,5,2,3,9,12,35,0]),([w109,w83,w4,w0],[2,6,1,4,3,9,16]),([w78,w67,w4,w0],[2,1,11,5,3,17,7]),([w79,w67,w4,w0],[2,1,6,5,3,17,12])]
noncomputable def s3_G3x2:=[([w2,w246,w4,w0],[2,6,1,4,3,5]),([w2,w245,w4,w0],[2,4,1,3,8,5]),([w2,w261,w4,w0],[2,6,5,13,1,4,12]),([w164,w83,w4,w0],[2,6,1,4,3,17]),([w208,w83,w4,w0],[6,9,16,11,19,2,3]),([w103,w2,w1,w73],[2,1,4,6,8,3,5])]
noncomputable def s3_G3x3:=[([w78,w80,w4,w0],[2,1,7,11,3,12,5,8]),([w79,w80,w4,w0],[2,1,16,6,3,12,5,8]),([w166,w82,w4,w0],[2,4,1,3,7,12]),([w209,w82,w4,w0],[5,7,12,2,3,19,1,6])]
noncomputable def s3_D3:=(BN (BL s3_G3x0) (BN (BN (BL []) (BN (BL s3_G3x1) (BL s3_G3x2))) (BL s3_G3x3)))
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C3x1 : K true s3_T s3_t 2 s3_D2 s3_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C3x2 : K true s3_T s3_t 2 s3_D2 s3_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C3x3 : K true s3_T s3_t 2 s3_D2 s3_G3x3 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LN (LL s3_B s3_W s3_I2 s3_C3x0) (LN (LN levelEmpty (LN (LL s3_B s3_W s3_I2 s3_C3x1) (LL s3_B s3_W s3_I2 s3_C3x2))) (LL s3_B s3_W s3_I2 s3_C3x3)))
noncomputable def s3_G4x0:=[([w2,w1,w4,w268,w0],[2,1,4,3,10,9,6]),([w203,w2,w1,w4,w0],[4,1,3,10,9,2,8,6,21,12,25]),([w2,w82,w4,w0],[2,4,1,18,5,7,3,10,13,0]),([w65,w108,w1,w4,w0],[1,4,2,3,11,9,7,5,15,22,24,0]),([w239,w2,w1,w4,w0],[2,1,9,7,4,6,17,14,24,22,0]),([w2,w1,w264,w4,w0],[2,1,4,3,7,9,8]),([w65,w66,w2,w1,w4],[2,1,4,9,13,7,10,3,6,5,0]),([w2,w1,w73,w4,w76],[2,1,4,3,5,6,0])]
noncomputable def s3_G4x1:=[([w65,w2,w1,w4,w76],[2,1,4,3,9,13,15,26])]
noncomputable def s3_G4x2:=[([w218,w2,w1,w4,w0],[1,4,2,6,5,3,14,13,16,7]),([w66,w109,w1,w4,w0],[1,4,2,3,5,16,6,9,15,22,25,0]),([w78,w2,w4,w84,w0],[7,4,1,10,8,11,3,18,5,23,0]),([w66,w2,w83,w4,w0],[2,1,4,3,14,10,6,9,15,23,0]),([w67,w1,w4,w84,w0],[4,1,2,11,3,5,17,10,20,22,24,0])]
noncomputable def s3_G4x3:=[([w2,w1,w4,w0,w281],[1,4,3,8,10,11,12,2,5,6,7,23,0]),([w80,w1,w4,w0,w36],[4,1,2,16,3,5,12,8,21,22,25,0]),([w78,w2,w4,w0],[4,1,8,7,9,3,5,38,0]),([w2,w1,w4,w0,w275],[2,1,4,3,8,5,7]),([w79,w2,w4,w0],[4,1,6,5,10,3,9,34,0]),([w2,w83,w4,w0],[2,4,1,6,13,3,10,8,9,14,0]),([w197,w2,w1,w4,w0],[1,4,2,3,6,5,14,7,25,0]),([w2,w242,w1,w4,w0],[2,1,6,5,4,12,13,7,25,22,0]),([w66,w164,w1,w4,w0],[1,4,2,3,17,7,6,9,15,25,31,0]),([w65,w166,w1,w4,w0],[1,4,2,3,6,12,7,5,15,24,32,0]),([w109,w1,w4,w0],[1,4,6,3,13,2,16,8,5,25]),([w2,w109,w1,w4,w0],[1,4,6,13,10,8,2])]
noncomputable def s3_G4x4:=[([w189,w2,w1,w4,w0],[1,4,2,3,8,5,6,13,24,0]),([w195,w2,w1,w4,w0],[4,1,3,8,5,2,10,11,7,20,24]),([w219,w2,w1,w4,w0],[1,4,14,8,13,10,3])]
noncomputable def s3_G4x5:=[([w66,w2,w1,w73,w4],[2,1,4,3,7,10,15,26]),([w2,w1,w73,w76],[2,1,4,3,14,5,6,8,15,26,0]),([w80,w1,w4,w84,w0],[4,7,1,2,22,3,12,5,8,16,0]),([w65,w2,w1,w73,w0],[2,1,4,3,6,8,15,26]),([w65,w2,w82,w4,w0],[2,1,4,3,8,13,7,5,15,23,0]),([w66,w2,w1,w0,w76],[2,1,4,3,5,14,15,26]),([w108,w1,w4,w0],[1,4,2,14,7,11,3,10,9,24]),([w2,w108,w1,w4,w0],[1,4,14,8,7,10,2])]
noncomputable def s3_G4x6:=[([w2,w1,w4,w270,w0],[1,6,7,8,10,4,2,5,23,0]),([w67,w1,w4,w0,w36],[4,6,1,5,3,17,22,2,0]),([w2,w1,w73,w0,w76],[2,1,4,3,9,7,0]),([w2,w1,w4,w269,w0],[2,1,4,3,6,5,10]),([w79,w2,w4,w0,w36],[6,5,4,1,3,12,10,13,23,0]),([w65,w66,w2,w1,w0],[2,1,4,6,8,5,14,3,9,7,0])]
noncomputable def s3_D4:=(BN (BL s3_G4x0) (BN (BN (BL s3_G4x1) (BN (BL s3_G4x2) (BL s3_G4x3))) (BN (BL s3_G4x4) (BN (BL s3_G4x5) (BL s3_G4x6)))))
set_option maxHeartbeats 0 in theorem s3_C4x0 : K true s3_T s3_t 3 s3_D3 s3_G4x0 = true := rfl
theorem s3_C4x1 : K true s3_T s3_t 3 s3_D3 s3_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x2 : K true s3_T s3_t 3 s3_D3 s3_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x3 : K true s3_T s3_t 3 s3_D3 s3_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x4 : K true s3_T s3_t 3 s3_D3 s3_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x5 : K true s3_T s3_t 3 s3_D3 s3_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s3_C4x6 : K true s3_T s3_t 3 s3_D3 s3_G4x6 = true := rfl
theorem s3_I4 : LevelNT true s3_T 4 s3_D4 := (LN (LL s3_B s3_W s3_I3 s3_C4x0) (LN (LN (LL s3_B s3_W s3_I3 s3_C4x1) (LN (LL s3_B s3_W s3_I3 s3_C4x2) (LL s3_B s3_W s3_I3 s3_C4x3))) (LN (LL s3_B s3_W s3_I3 s3_C4x4) (LN (LL s3_B s3_W s3_I3 s3_C4x5) (LL s3_B s3_W s3_I3 s3_C4x6)))))
noncomputable def s3_G5x0:=[([w2,w1,w73,w4,w0],[2,1,4,3,6,7,8,10,30,5,9,22,29,28,0]),([w2,w1,w4,w0,w76],[2,1,4,3,14,13,5,9,27,6,7,22,28,29,0]),([w80,w2,w1,w4,w0],[4,1,7,13,2,8,22,5,37,3,16,0]),([w2,w1,w4,w0,w36],[4,8,1,6,10,3,9,22,36,5,2,0]),([w67,w2,w1,w4,w0],[4,1,6,14,2,10,22,9,33,3,11,0]),([w65,w2,w1,w4,w0],[2,1,4,3,14,7,29,5,10,22,6,9,15,30,27,0]),([w2,w1,w4,w84,w0],[4,10,1,7,8,3,5,22,40,9,2,0]),([w66,w2,w1,w4,w0],[2,1,4,3,6,13,28,8,9,22,5,7,15,27,30,0])]
noncomputable def s3_D5:=(BL s3_G5x0)
set_option maxHeartbeats 0 in theorem s3_C5x0 : K true s3_T s3_t 4 s3_D4 s3_G5x0 = true := rfl
theorem s3_I5 : LevelNT true s3_T 5 s3_D5 := (LL s3_B s3_W s3_I4 s3_C5x0)
noncomputable def s3_G6x0:=[([w2,w1,w4,w0],[2,1,4,6,10,23,3,5,22,9,0])]
noncomputable def s3_D6:=(BL s3_G6x0)
theorem s3_C6x0 : K true s3_T s3_t 5 s3_D5 s3_G6x0 = true := rfl
theorem s3_I6 : LevelNT true s3_T 6 s3_D6 := (LL s3_B s3_W s3_I5 s3_C6x0)
theorem s3_L : LowN true s3_R s3_T 7 := lowSearchT s3_B s3_I6 5 (rfl)
def s4_T : Nat := 0x1ff2fff21ff2fff21ff2fff21ff2fff2
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,13,29)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s4_t : Tabs := (1,0,s4_C.map (mkCut true s4_Z),RE,RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D6 : BTree StP := BL []
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := levelEmpty
noncomputable def s4_G7x0:=[([w2,w1,w4,w0,w5],[1])]
noncomputable def s4_D7:=(BL s4_G7x0)
theorem s4_C7x0 : K true s4_T s4_t 6 s4_D6 s4_G7x0 = true := rfl
theorem s4_I7 : LevelNT true s4_T 7 s4_D7 := (LL s4_B s4_W s4_I6 s4_C7x0)
theorem s4_L : LowN true s4_R s4_T 8 := lowSearchT s4_B s4_I7 48 (rfl)
def s5_T : Nat := 0x7efe7efe7efe7efe7efe7efe7efe7efe
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0,1,2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s5_B s1_B s1_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s5_t : Tabs := (1,0,s5_C.map (mkCut true s5_Z),RE,RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D4 : BTree StP := BL []
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := levelEmpty
noncomputable def s5_G5x0:=[([w2,w1,w4,w0],[1])]
noncomputable def s5_D5:=(BL s5_G5x0)
theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
theorem s5_L : LowN true s5_R s5_T 6 := lowSearchT s5_B s5_I5 5 (rfl)
def s6_T : Nat := 0x1bfa1bfa1bfa1bfa1bfa1bfa1bfa1bfa
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s1_B s1_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s6_t : Tabs := (1,0,s6_C.map (mkCut true s6_Z),RE,RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D4 : BTree StP := BL []
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := levelEmpty
noncomputable def s6_G5x0:=[([w2,w1,w4,w0],[1])]
noncomputable def s6_D5:=(BL s6_G5x0)
theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_C5x0)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 5 (rfl)
def s7_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,4,s7_C.map (mkCut true s7_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D1 : BTree StP := BL []
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := levelEmpty
noncomputable def s7_G2x0:=[([w2,w1,w4],[1,2,4,3])]
noncomputable def s7_D2:=(BL s7_G2x0)
theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
theorem s7_L : LowN true s7_R s7_T 3 := lowSearchT s7_B s7_I2 63 (rfl)
def s8_T : Nat := 0x8fa08fa08fa08fa08fa08fa08fa08fa
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,7,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (4,0)) (RL (6,14)))) (RN (RN (RL (11,14)) (RL (1,9))) (RL (11,10)))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w2,w1,w4,w0],[1,3,4,6,7,5,2])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 5 (rfl)
def s9_T : Nat := 0x78fffaa078fffaa078fffaa078fffaa
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,16,20),(3,0,8),(4,0,16)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,3,4,1]),(0xcccccccccccccccccccccccccccccccc,6,[0,2,3,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,5,[0,3,4]),(0x330033003300330033003300330033,3,[0,4,2]),(0x44444444444444444444444444444444,3,[3,4,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3,4]),(0x11111111111111111111111111111111,3,[3,4,2])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s5_B s5_L rfl,mkSlice (w:=2) s9_B s6_B s6_L rfl,mkSlice (w:=2) s9_B s1_B s1_L rfl,mkSlice (w:=0) s9_B s7_B s7_L rfl,mkSlice (w:=2) s9_B s7_B s7_L rfl,mkSlice (w:=4) s9_B s8_B s8_L rfl,mkSlice (w:=0) s9_B s7_B s7_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(3,0,1)]))) (RL (1,[(3,2,3)]))) (RN (RL (1,[(1,0,2)])) (RL (0,[(0,2,3),(0,4,0),(1,0,2)])))) (RN (RN (RL (0,[(0,0,3),(1,0,2)])) (RL (0,[(0,1,2),(1,1,2)]))) (RN (RL (0,[(1,1,2),(0,4,3)])) (RL (0,[(1,0,1)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,2),(3,4,3)]))) (RL (1,[(3,1,3),(0,2,3)]))) (RN (RL (0,[(1,0,2)])) (RL (0,[(0,0,3),(2,0,1),(1,5,2)])))) (RN (RN (RL (1,[(1,0,3)])) (RL (0,[(2,1,2),(3,4,3)]))) (RN (RL (0,[(3,0,2)])) (RL (0,[(2,0,1)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(0,0,2)]))) (RL (0,[(0,2,3),(1,1,2)]))) (RN (RL (0,[(1,0,2),(0,4,3)])) (RL (1,[(3,1,3),(2,4,0)])))) (RN (RN (RL (0,[(0,0,3),(3,4,2)])) (RL (0,[(2,1,2),(1,4,0)]))) (RN (RL (1,[(3,0,2)])) (RL (0,[(2,0,1),(1,4,2)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,2),(3,4,1)]))) (RL (1,[(0,2,3)]))) (RN (RL (0,[(2,0,2)])) (RL (0,[(0,0,3),(2,0,2),(1,5,1)])))) (RN (RN (RL (2,[(3,0,2),(3,3,1)])) (RL (0,[(2,0,1),(3,4,2)]))) (RN (RL (0,[(3,0,2),(0,2,3)])) (RL (0,[(3,0,1),(1,4,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(0,0,2),(1,0,2)]))) (RL (0,[(3,0,2),(1,4,1),(0,2,3)]))) (RN (RL (0,[(0,0,3)])) (RL (0,[(0,2,3),(0,4,0)])))) (RN (RN (RL (1,[(3,0,3)])) (RL (1,[(1,2,3)]))) (RN (RL (1,[(1,2,3),(2,4,1)])) (RL (0,[(1,0,1),(0,4,3)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,0,2),(1,4,1)]))) (RL (1,[(3,1,3),(2,2,3)]))) (RN (RL (1,[(2,2,3)])) (RL (0,[(0,0,3),(2,0,1)])))) (RN (RN (RL (1,[(2,2,3),(1,4,0)])) (RL (1,[(2,2,3),(1,4,1)]))) (RN (RL (0,[(0,2,3),(3,4,0)])) (RL (0,[(3,0,1),(3,4,3)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(1,0,2),(0,2,3)]))) (RL (0,[(0,2,3),(3,1,2)]))) (RN (RL (0,[(2,1,2)])) (RL (0,[(0,0,3),(1,0,1)])))) (RN (RN (RL (0,[(1,1,2)])) (RL (0,[(2,1,2),(3,4,0)]))) (RN (RL (1,[(1,0,3),(2,4,1)])) (RL (0,[(3,0,2),(3,4,3)]))))) (RN (RN (RN (RL (1,[(3,0,3),(1,4,2)])) (RL (0,[(0,1,2)]))) (RN (RL (0,[(0,0,3),(2,0,2)])) (RL (0,[(0,0,1)])))) (RN (RN (RL (0,[(3,1,2)])) (RL (1,[(1,0,1)]))) (RN (RL (0,[(3,0,2),(1,4,1)])) (RL (0,[(3,0,1),(3,4,2)]))))))))
def s9_t : Tabs := (71,53,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RN (RL (19,27)) (RL (3,4))) (RN (RL (3,2)) (RL (7,6)))) (RN (RN (RL (23,27)) (RL (14,30))) (RL (23,22)))) (RN (RN (RN (RL (23,21)) (RL (19,6))) (RN (RL (16,20)) (RL (26,2)))) (RN (RN (RL (5,21)) (RL (10,2))) (RL (11,2))))) (RN (RN (RN (RN (RL (25,27)) (RL (12,4))) (RN (RL (26,28)) (RL (14,22)))) (RN (RN (RL (8,2)) (RL (18,2))) (RL (19,2)))) (RN (RN (RN (RL (17,21)) (RL (16,6))) (RL (12,28))) (RN (RN (RL (8,0)) (RL (24,2))) (RL (5,20)))))) (RN (RN (RN (RN (RN (RL (26,27)) (RL (17,20))) (RN (RL (16,0)) (RL (14,21)))) (RN (RN (RL (18,20)) (RL (13,28))) (RL (12,6)))) (RN (RN (RN (RL (11,27)) (RL (7,20))) (RL (19,21))) (RN (RN (RL (5,4)) (RL (5,29))) (RL (23,6))))) (RN (RN (RN (RN (RL (1,0)) (RL (23,31))) (RN (RL (25,29)) (RL (18,22)))) (RN (RN (RL (14,28)) (RL (24,0))) (RL (16,2)))) (RN (RN (RN (RL (15,31)) (RL (13,21))) (RL (23,30))) (RN (RN (RL (15,27)) (RL (24,28))) (RL (18,21))))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D1 : BTree StP := BL []
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := levelEmpty
noncomputable def s9_G2x0:=[([w2,w117,w95],[4,16,22,11,10])]
noncomputable def s9_D2:=(BL s9_G2x0)
theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := rfl
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LL s9_B s9_W s9_I1 s9_C2x0)
noncomputable def s9_G3x0:=[([w13,w17,w69,w5],[2,4,1,22,19,16,12,8]),([w44,w2,w117,w0],[4,22,11,39,9,16,10,0]),([w101,w13,w17,w0],[2,5,4,8,10,19,16]),([w229,w4,w0,w5],[10,2,11,38,22,9,37,1,54]),([w44,w4,w0,w143],[10,11,2,38,4,9,14,1,55]),([w2,w118,w95,w5],[4,22,11,16,33,37,10,0]),([w44,w4,w69,w5],[10,4,2,5,8,33,16,1,55]),([w17,w117,w0,w34],[9,11,10,16,17,12]),([w125,w2,w95,w5],[4,22,11,2,10,16,37,68,0])]
noncomputable def s9_D3:=(BL s9_G3x0)
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
noncomputable def s9_G4x0:=[([w227,w4,w0,w5,w34],[10,11,2,1,5,6,55,9,8,17,49]),([w89,w4,w0,w5,w34],[2,10,1,6,17,31,5,14,9,29,56]),([w59,w44,w4,w0,w5],[10,11,4,2,5,30,33,6,9,37,1,55,0]),([w89,w2,w4,w75,w5],[4,10,3,6,1,7,17,22,56,12,27,8]),([w2,w51,w4,w75,w5],[4,26,2,5,3,12,14,87,6,54]),([w70,w2,w51,w0,w5],[2,14,1,11,58,55,6]),([w13,w2,w1,w69,w5],[2,1,15,3,8,34,16,42,12,55,56,0]),([w17,w2,w117,w0,w5],[9,11,22,4,39,17,34,16,55,59,0]),([w70,w2,w112,w0,w5],[2,14,1,11,12,6,3,57]),([w214,w2,w4,w0,w5],[12,10,2,28,1,7,54,27,9,55])]
noncomputable def s9_G4x1:=[([w44,w2,w4,w95,w5],[4,10,1,26,3,6,33,27,8,54,61,0]),([w70,w17,w0,w5,w34],[11,1,2,10,8,22,16,38,49,12,58]),([w193,w2,w1,w4,w5],[1,2,7,18,3,13,21,54,10,43]),([w60,w91,w1,w4,w5],[5,7,6,13,21,3,2,54,55]),([w104,w45,w4,w0,w5],[10,11,4,3,7,30,2,9,37,1,55,54,0]),([w59,w13,w17,w0,w5],[11,2,1,4,5,39,12,30,62,58,0]),([w17,w2,w4,w75,w5],[10,12,1,26,6,17,22,3,14,4]),([w225,w4,w0,w36,w5],[10,28,12,19,2,54,55]),([w150,w17,w4,w0,w5],[5,10,6,2,19,12,14,1,11,47,55]),([w17,w4,w0,w5,w188],[10,2,6,5,19,12,17,14,50,1,11,28,58]),([w17,w4,w0,w5,w143],[2,10,11,1,31,14,22,17,9,106,55,0]),([w70,w17,w2,w0,w5],[19,11,1,12,6,3,22,32,4,2])]
noncomputable def s9_G4x2:=[([w17,w118,w0,w5,w34],[9,11,16,10,2,22,38,33,4,14,28,0]),([w125,w44,w2,w0,w5],[4,11,9,19,22,32,12,16,37,59,54,104,0]),([w13,w44,w2,w0,w5],[4,11,1,3,5,32,19,16,12,8,30,58]),([w17,w169,w4,w0,w5],[10,11,6,1,12,17,22,3,14,9,58]),([w127,w4,w0,w5,w34],[10,11,1,22,2,6,9,38,14,102,55,0])]
noncomputable def s9_G4x3:=[([w224,w2,w1,w4,w5],[4,24,6,3,8,54,10,59,57,55]),([w44,w4,w0,w5,w34],[10,11,1,2,5,55,9,16,8,4,14])]
noncomputable def s9_G4x4:=[([w13,w2,w1,w75,w5],[4,2,5,1,3,8,13,16,57]),([w60,w44,w4,w0,w5],[19,5,2,8,4,54,33,1,16,0]),([w17,w4,w0,w69,w5],[2,6,5,10,28,19,12,55]),([w45,w1,w4,w69,w5],[21,4,2,8,1,56,34,24,9,16,55]),([w13,w89,w2,w0,w5],[4,3,1,19,8,5,13,32,16,17,29,30,54]),([w88,w2,w51,w0,w5],[2,4,1,26,3,5,6,58,54]),([w13,w2,w113,w0,w5],[2,4,3,1,11,58,16]),([w88,w2,w113,w0,w5],[2,4,3,1,26,8,5,16,12,54]),([w60,w17,w4,w5,w58],[5,4,10,1,6,12,11,14,2,29,26,54]),([w226,w2,w4,w0,w5],[4,1,6,8,56,2,54,33,9,59,57,60]),([w196,w2,w1,w4,w5],[1,17,3,51,44,14,2,10,56,57,54]),([w61,w91,w1,w4,w5],[7,17,3,1,6,14,24,54,9,2,10,8])]
noncomputable def s9_G4x5:=[([w101,w17,w4,w0,w5],[10,2,1,14,28,5,12,27,9,47,55,67,58,0]),([w101,w13,w2,w1,w0],[2,3,1,8,30,5,13,16,4,7,9,0]),([w13,w2,w1,w0,w185],[4,2,7,1,3,13,8,10,9,11,59]),([w13,w2,w112,w0,w5],[2,4,1,11,3,58,16]),([w44,w4,w0,w36,w5],[10,2,8,19,4,54,22,16,27,67,55]),([w44,w230,w2,w4,w5],[4,10,1,6,5,3,9,33,27,8,68,54,55]),([w17,w2,w4,w95,w5],[1,26,6,12,10,17,3,4,14,0])]
noncomputable def s9_G4x6:=[([w228,w2,w4,w0,w5],[4,10,3,1,6,12,22,33,29,9,55,54]),([w13,w2,w175,w0,w5],[2,4,1,15,3,58,18]),([w13,w127,w2,w0,w5],[11,1,4,19,22,32,39,2,3,8,38,12]),([w13,w104,w2,w0,w5],[11,1,3,2,5,12,7,19,39,4,30,58]),([w216,w2,w4,w0,w5],[4,10,11,3,2,8,54,33,9,16,60,57]),([w204,w17,w2,w0,w5],[19,12,11,1,6,3,22,32,4,2])]
noncomputable def s9_G4x7:=[([w13,w17,w0,w36,w5],[2,19,12,10,5,4,16,17,8,11,50,1,0]),([w61,w17,w4,w36,w5],[19,5,4,2,10,6,12,1,17,47,55,54]),([w13,w17,w0,w5,w34],[11,1,2,5,16,38,8,17,77]),([w13,w129,w2,w1,w5],[1,4,3,7,13,8,34,10,16,2,11,17,30,57]),([w13,w17,w171,w0,w5],[1,11,2,12,8,32,22,16,17,55])]
noncomputable def s9_G4x8:=[([w125,w17,w2,w0,w5],[9,11,4,12,16,19,3,32,39,17,54]),([w17,w4,w69,w5],[5,6,10,14,1,12,2,19,28,55,108,0]),([w88,w17,w2,w0,w5],[19,12,1,26,6,3,22,32,4,17]),([w13,w2,w1,w181,w5],[2,4,1,3,41,13,18,11,57,55,56]),([w13,w1,w271,w0,w5],[3,2,4,1,5,8,13,9,16,54]),([w13,w91,w1,w0,w5],[2,4,3,1,5,13,8,9,16,54]),([w13,w168,w1,w0,w5],[2,4,1,3,41,13,9,18,11,54,55]),([w13,w2,w174,w0,w5],[2,4,3,1,13,9,18,11,58,12,54]),([w60,w13,w17,w0,w5],[2,5,12,19,13,32,4,1,16,11,8,54]),([w13,w2,w134,w0,w5],[2,4,3,1,11,16,12,8,57]),([w13,w162,w2,w0,w5],[3,4,1,7,12,19,5,8,16,29,13,58]),([w13,w235,w2,w0,w5],[3,2,4,1,11,58,16])]
noncomputable def s9_G4x9:=[([w221,w1,w4,w0,w5],[2,1,7,30,15,56,9,37,55,57,54]),([w44,w2,w118,w0,w5],[4,10,11,9,22,16,33,37,101,59,54,0]),([w17,w237,w2,w0,w5],[11,9,12,16,32,22,2,4,60]),([w13,w17,w163,w0,w5],[2,36,5,12,8,11,32,10,19,39]),([w200,w13,w1,w0,w5],[2,4,1,3,8,13,9,18,11,54,55]),([w201,w13,w2,w0,w5],[3,4,2,1,13,58,9,18,12,57,54])]
noncomputable def s9_D4:=(BN (BN (BL s9_G4x0) (BN (BL s9_G4x1) (BL s9_G4x2))) (BN (BN (BN (BL s9_G4x3) (BL s9_G4x4)) (BL s9_G4x5)) (BN (BL s9_G4x6) (BN (BL s9_G4x7) (BN (BL s9_G4x8) (BL s9_G4x9))))))
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x1 : K true s9_T s9_t 3 s9_D3 s9_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x2 : K true s9_T s9_t 3 s9_D3 s9_G4x2 = true := rfl
theorem s9_C4x3 : K true s9_T s9_t 3 s9_D3 s9_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x4 : K true s9_T s9_t 3 s9_D3 s9_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x5 : K true s9_T s9_t 3 s9_D3 s9_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x6 : K true s9_T s9_t 3 s9_D3 s9_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x7 : K true s9_T s9_t 3 s9_D3 s9_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x8 : K true s9_T s9_t 3 s9_D3 s9_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C4x9 : K true s9_T s9_t 3 s9_D3 s9_G4x9 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LN (LN (LL s9_B s9_W s9_I3 s9_C4x0) (LN (LL s9_B s9_W s9_I3 s9_C4x1) (LL s9_B s9_W s9_I3 s9_C4x2))) (LN (LN (LN (LL s9_B s9_W s9_I3 s9_C4x3) (LL s9_B s9_W s9_I3 s9_C4x4)) (LL s9_B s9_W s9_I3 s9_C4x5)) (LN (LL s9_B s9_W s9_I3 s9_C4x6) (LN (LL s9_B s9_W s9_I3 s9_C4x7) (LN (LL s9_B s9_W s9_I3 s9_C4x8) (LL s9_B s9_W s9_I3 s9_C4x9))))))
noncomputable def s9_G5x0:=[([w60,w17,w4,w0,w5],[54,6,19,5,14,2,107,55,1,31,26,12,0]),([w2,w51,w4,w0,w36,w5],[7,28,3,13,21,1,2,5,54,9,12,55,0]),([w2,w1,w4,w0,w276,w5],[4,5,7,2,15,3,13,20,14,1,40,55,100,61]),([w2,w1,w4,w0,w75,w5],[4,5,6,7,2,13,3,20,14,1])]
noncomputable def s9_G5x1:=[([w2,w134,w4,w0,w5],[54,2,6,14,3,7,1,26,8,55,57,111,0]),([w162,w2,w4,w0,w5],[56,6,1,17,19,5,54,25,12,115,15,0]),([w45,w129,w2,w1,w4,w5],[21,3,1,7,6,4,13,24,18,9,27,10,68,56,61,54]),([w2,w1,w4,w181,w5],[54,2,55,15,7,13,18,14,1,57,124,0]),([w59,w13,w2,w1,w0,w5],[3,1,15,2,7,23,4,18,30,41,74,55,58,0]),([w91,w1,w4,w0,w5],[54,2,6,3,21,1,7,18,5,8,4,36,96,67,0]),([w2,w91,w1,w4,w0,w5],[3,21,1,18,8,7,5,54,9,67,55,0]),([w168,w1,w4,w0,w5],[54,2,55,7,36,13,29,18,4,56,97,0]),([w2,w174,w4,w0,w5],[54,2,12,14,5,36,7,15,18,56,98,60,0]),([w2,w1,w265,w0,w5],[54,2,8,18,3,7,1,35,57,17,99,55,59])]
noncomputable def s9_G5x2:=[([w45,w1,w4,w0,w36,w5],[21,3,2,13,4,6,5,7,1,54,17,9,27,55]),([w2,w112,w4,w0,w5,w34],[1,26,7,3,2,6,56,4,10,8,62,60,72,0])]
noncomputable def s9_G5x3:=[([w127,w2,w4,w0,w5],[1,26,10,14,12,55,103,5,54,2,6,38,64,0]),([w70,w2,w1,w0,w5,w34],[1,15,3,7,2,8,16,31,14,13,23,55,59,81,0]),([w104,w2,w4,w0,w5],[55,7,1,26,3,12,25,5,2,19,83,54,27,60,0]),([w2,w51,w4,w0,w5,w34],[1,26,7,2,3,13,56,4,10,55,121,0]),([w45,w2,w51,w4,w0,w5],[21,11,3,1,7,4,13,2,56,10,9,60,54,55,84,0]),([w61,w2,w1,w4,w5,w58],[4,3,7,2,1,5,6,45,35,24,9,54,14,12,8]),([w2,w175,w4,w0,w5],[54,2,55,15,7,36,13,18,14,122,0]),([w17,w2,w118,w0,w5],[11,9,16,28,4,10,22,55,71,54,33,0]),([w45,w1,w4,w0,w5,w34],[3,21,1,2,13,6,4,34,24,55,10,11,17,9,14,29,0]),([w45,w2,w1,w4,w75,w5],[3,7,21,1,6,4,13,2,61,23,27,56,54,0]),([w45,w89,w2,w4,w0,w5],[7,1,3,10,6,4,13,56,17,22,9,60,54,0])]
noncomputable def s9_G5x4:=[([w2,w169,w1,w4,w0,w5],[3,7,1,15,6,25,4,34,31,10,12,9,8,56,60,59,57,54,0]),([w100,w60,w2,w1,w4,w5],[5,7,18,13,35,21,3,2,15,6,43,54,55,0]),([w129,w2,w1,w4,w5],[68,54,24,8,1,18,3,7,56,17,21,10,57,0]),([w13,w2,w1,w0,w5,w58],[4,2,3,1,5,8,9,16,12,40,15,73,54,58,0]),([w88,w2,w1,w0,w5,w58],[4,2,3,1,8,5,9,16,12,40,35,13,54,59,79,0]),([w89,w2,w4,w0,w5],[56,6,1,17,10,5,54,8,14,36,64,15,113,0]),([w2,w113,w4,w0,w5],[54,2,8,14,3,26,7,78,56,60,57,0])]
noncomputable def s9_G5x5:=[([w17,w4,w0,w36,w5],[6,19,28,5,36,10,2,14,54,12,105,17,55,0]),([w17,w2,w4,w0,w36,w5],[6,7,28,19,3,5,10,2,55,12,80,54]),([w2,w1,w4,w85,w36,w5],[7,3,2,18,13,21,5,1,54,45,43,9,6,0]),([w2,w1,w4,w0,w278,w5],[7,18,8,3,1,21,2,5,54,9,55]),([w2,w134,w4,w0,w36,w5],[7,28,8,3,10,5,2,1,54,9,55]),([w60,w45,w1,w4,w0,w5],[21,3,13,6,2,7,20,25,4,17,1,55,54,11]),([w2,w1,w4,w75,w5],[4,3,21,1,23,2,6,7,5,13,61,14,55,85,0]),([w61,w13,w2,w1,w0,w5],[4,3,2,5,20,25,8,15,1,13,54,16,12,46])]
noncomputable def s9_G5x6:=[([w17,w4,w0,w5,w34],[10,1,11,2,6,31,5,14,62,19,55,17,63,0]),([w17,w2,w4,w0,w5,w34],[1,10,11,6,3,55,2,22,34,32,9,8,63,58,0]),([w2,w1,w4,w0,w5,w188],[3,21,2,1,6,13,5,34,24,31,4,9,15,18,54,60,59,57,0]),([w2,w1,w4,w0,w5,w143],[2,3,1,7,15,13,55,4,9,112,54,57,0]),([w13,w6,w2,w1,w0,w5],[1,15,3,7,4,23,55,18,2,8,17,31,41,58,0]),([w70,w2,w1,w0,w5],[2,14,7,1,15,3,23,6,5,20,13,59,81,0])]
noncomputable def s9_G5x7:=[([w190,w2,w1,w4,w0,w5],[5,7,4,2,6,13,3,25,18,14,9,1,61,54,59,57]),([w45,w17,w2,w4,w0,w5],[10,11,1,7,6,3,55,17,22,9,8,66,54,0]),([w220,w2,w1,w4,w0,w5],[1,6,5,7,4,13,3,2,56,17,14,29,27,9,61,59,57,54]),([w2,w112,w4,w0,w5],[56,1,7,3,26,2,14,12,5,72,54,60,0]),([w150,w2,w1,w4,w0,w5],[25,3,6,7,13,2,5,20,1,31,0])]
noncomputable def s9_G5x8:=[([w44,w17,w2,w4,w0,w5],[10,11,4,1,6,55,3,17,14,9,8,62,54,64,0]),([w90,w2,w1,w4,w5,w58],[5,7,6,17,24,3,54,2,9,1,8,15,35,55,0]),([w6,w1,w4,w0,w36,w5],[7,5,1,18,42,2,55,4,25,6,3,9,14,54]),([w60,w2,w1,w4,w5,w58],[3,7,1,2,6,15,5,21,40,42,29,12,8,35,54,55,61,0]),([w2,w1,w4,w0,w69,w5],[2,3,6,7,18,25,20,55,8,56,0]),([w13,w2,w51,w0,w5],[4,2,11,1,7,3,5,12,13,58,20,56,0]),([w2,w51,w4,w0,w5,w58],[2,14,7,1,3,5,12,6,9,11,54,88,75,0]),([w2,w113,w4,w0,w5,w58],[2,14,7,3,5,6,1,54,9,8,11,60,78,0]),([w2,w1,w4,w0,w185,w5],[4,5,1,7,2,15,43,14,3,28,9,6,54,60,59,57,0]),([w2,w1,w4,w0,w279,w5],[4,7,2,8,18,1,56,55,9,59,57]),([w100,w61,w2,w1,w4,w5],[3,4,7,15,1,2,53,46,11,35,6,24,9,14,10,54,0])]
noncomputable def s9_G5x9:=[([w59,w17,w4,w0,w5],[55,1,26,5,10,14,12,28,2,19,62,27,60,77,0]),([w61,w17,w2,w4,w0,w5],[10,5,4,3,19,6,12,11,1,17,14,54,55,0]),([w59,w45,w1,w4,w0,w5],[21,1,4,2,30,15,17,56,14,6,34,24,9,37,55,0]),([w160,w2,w1,w4,w0,w5],[4,15,20,6,55,54,17,2,1,24,8,59,57]),([w13,w45,w2,w1,w0,w5],[1,3,7,4,8,13,55,9,16,2,23,17,29,30,11,58,0]),([w6,w1,w4,w0,w5,w34],[3,1,7,15,2,31,14,55,6,9,119,0]),([w61,w2,w1,w4,w36,w5],[3,7,1,6,2,45,5,21,9,42,11,12,8,44,55,54,0]),([w2,w1,w179,w0,w5],[55,20,13,1,14,2,15,57,8,56,59,54])]
noncomputable def s9_G5x10:=[([w44,w2,w4,w0,w5],[4,10,11,3,6,5,1,64,55,7,19,27,8,63,54,0]),([w61,w2,w51,w4,w0,w5],[25,7,4,3,5,20,2,12,1,54,6,89]),([w17,w2,w4,w0,w5,w283],[1,10,11,14,6,3,55,2,22,4,9,8,64,62,0])]
noncomputable def s9_G5x11:=[([w2,w240,w1,w4,w0,w5],[25,1,4,15,3,41,54,117,10,9,57,55]),([w13,w2,w1,w0,w5,w34],[1,15,3,2,7,8,16,31,4,13,55,76,58,0]),([w13,w2,w171,w1,w0,w5],[3,1,15,23,8,2,57,16,55,58,0]),([w13,w67,w2,w1,w0,w5],[3,48,8,7,23,1,4,5,16,2,15,17,29,13,58,0]),([w13,w2,w1,w0,w273,w5],[2,4,3,5,8,13,57,1,16,54]),([w13,w2,w1,w85,w0,w5],[4,2,3,5,20,13,15,54,18,1,8,40,90]),([w13,w2,w1,w0,w36,w5],[3,7,8,2,1,21,5,13,9,16,24,4,42,15,58,0])]
noncomputable def s9_G5x12:=[([w13,w17,w2,w0,w5],[11,1,5,4,7,12,8,3,19,58,13,0]),([w13,w90,w2,w1,w0,w5],[5,20,13,3,8,4,15,55,16,2,1,17,24,30,54]),([w61,w67,w2,w1,w4,w5],[7,3,23,6,1,17,15,14,9,2,11,35,10,56,54,0]),([w2,w1,w4,w69,w5],[55,7,6,1,3,2,18,20,8,15,25,123,56,0]),([w13,w163,w2,w1,w0,w5],[1,3,15,8,23,5,2,36,7,57,18,0]),([w100,w13,w2,w1,w0,w5],[4,3,2,1,5,13,15,9,18,46,65,91,54,0]),([w88,w2,w1,w0,w5],[2,4,7,1,35,3,23,6,5,20,13,55,59,79,0]),([w17,w2,w4,w0,w5,w58],[10,3,4,6,1,12,5,17,54,14,9,11,55,58,0]),([w2,w1,w4,w0,w5,w284],[17,3,1,7,15,2,14,6,54,9,8,55,59,57]),([w2,w1,w4,w0,w5,w282],[17,3,1,2,41,14,5,54,116,9,15,57,60]),([w2,w1,w4,w85,w5,w58],[17,3,7,2,5,14,51,45,35,9,1,6,54,94,0])]
noncomputable def s9_G5x13:=[([w101,w2,w1,w4,w0,w5],[2,3,21,1,18,5,55,54,6,34,24,27,43,9,44,59,57,0]),([w60,w13,w2,w1,w0,w5],[3,7,8,5,13,20,2,4,1,16,15,29,42,55,0]),([w13,w2,w1,w263,w0,w5],[2,3,4,8,13,5,57,20,1,18,58,0])]
noncomputable def s9_D5:=(BN (BN (BN (BN (BN (BL s9_G5x0) (BL s9_G5x1)) (BL s9_G5x2)) (BL s9_G5x3)) (BN (BN (BL s9_G5x4) (BN (BL s9_G5x5) (BL s9_G5x6))) (BL s9_G5x7))) (BN (BN (BL s9_G5x8) (BL s9_G5x9)) (BN (BL s9_G5x10) (BN (BL s9_G5x11) (BN (BL s9_G5x12) (BL s9_G5x13))))))
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x1 : K true s9_T s9_t 4 s9_D4 s9_G5x1 = true := rfl
theorem s9_C5x2 : K true s9_T s9_t 4 s9_D4 s9_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x3 : K true s9_T s9_t 4 s9_D4 s9_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x4 : K true s9_T s9_t 4 s9_D4 s9_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x5 : K true s9_T s9_t 4 s9_D4 s9_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x6 : K true s9_T s9_t 4 s9_D4 s9_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x7 : K true s9_T s9_t 4 s9_D4 s9_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x8 : K true s9_T s9_t 4 s9_D4 s9_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x9 : K true s9_T s9_t 4 s9_D4 s9_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x10 : K true s9_T s9_t 4 s9_D4 s9_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x11 : K true s9_T s9_t 4 s9_D4 s9_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x12 : K true s9_T s9_t 4 s9_D4 s9_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C5x13 : K true s9_T s9_t 4 s9_D4 s9_G5x13 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I4 s9_C5x0) (LL s9_B s9_W s9_I4 s9_C5x1)) (LL s9_B s9_W s9_I4 s9_C5x2)) (LL s9_B s9_W s9_I4 s9_C5x3)) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x4) (LN (LL s9_B s9_W s9_I4 s9_C5x5) (LL s9_B s9_W s9_I4 s9_C5x6))) (LL s9_B s9_W s9_I4 s9_C5x7))) (LN (LN (LL s9_B s9_W s9_I4 s9_C5x8) (LL s9_B s9_W s9_I4 s9_C5x9)) (LN (LL s9_B s9_W s9_I4 s9_C5x10) (LN (LL s9_B s9_W s9_I4 s9_C5x11) (LN (LL s9_B s9_W s9_I4 s9_C5x12) (LL s9_B s9_W s9_I4 s9_C5x13))))))
noncomputable def s9_G6x0:=[([w90,w2,w1,w4,w0,w5],[55,20,6,5,54,3,109,17,2,1,24,25,8,15,0]),([w60,w2,w1,w4,w0,w5],[55,7,13,3,15,6,2,5,20,114,1,29,54,70,56,0]),([w2,w1,w4,w0,w36,w5],[3,7,18,8,2,1,21,5,70,110,20,54,55,24,0]),([w2,w1,w4,w85,w0,w5],[54,2,20,3,14,5,18,13,15,21,93,92,1,6,40,55,69,0]),([w45,w2,w1,w4,w0,w5],[3,7,1,4,6,13,15,21,63,82,20,56,2,27,5,54,66,0]),([w2,w51,w4,w0,w5],[58,14,2,1,11,7,13,5,56,3,20,12,54,52,0]),([w17,w2,w4,w0,w5],[10,11,28,71,1,6,5,14,54,3,19,60,55,7,12,0]),([w100,w2,w1,w4,w0,w5],[54,2,3,14,21,1,18,13,5,7,36,65,75,15,44,73,55,0]),([w67,w2,w1,w4,w0,w5],[54,48,23,3,6,17,1,25,5,7,118,2,80,29,55,70,0]),([w2,w1,w4,w0,w5,w34],[3,7,1,15,2,6,13,74,66,25,55,20,31,4,5,54,63,0])]
noncomputable def s9_G6x1:=[([w61,w2,w1,w4,w0,w5],[4,3,20,25,5,21,23,15,6,86,2,69,54,1,44,55,65,0]),([w13,w2,w1,w0,w5],[58,4,15,2,1,7,23,3,13,20,5,57,55,0]),([w6,w2,w1,w4,w0,w5],[55,7,1,3,18,23,4,20,15,120,2,6,17,31,63,56,54,0]),([w59,w2,w1,w4,w0,w5],[55,7,3,1,18,23,2,20,15,76,4,6,25,27,66,56,54,0]),([w2,w1,w4,w0,w5,w58],[4,3,21,2,1,23,6,5,20,95,65,54,40,15,55,69,0])]
noncomputable def s9_D6:=(BN (BL s9_G6x0) (BL s9_G6x1))
set_option maxHeartbeats 0 in theorem s9_C6x0 : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s9_C6x1 : K true s9_T s9_t 5 s9_D5 s9_G6x1 = true := rfl
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LN (LL s9_B s9_W s9_I5 s9_C6x0) (LL s9_B s9_W s9_I5 s9_C6x1))
noncomputable def s9_G7x0:=[([w2,w1,w4,w0,w5],[4,60,7,15,18,8,59,2,1,3,21,20,5,0])]
noncomputable def s9_D7:=(BL s9_G7x0)
theorem s9_C7x0 : K true s9_T s9_t 6 s9_D6 s9_G7x0 = true := rfl
theorem s9_I7 : LevelNT true s9_T 7 s9_D7 := (LL s9_B s9_W s9_I6 s9_C7x0)
theorem s9_L : LowN true s9_R s9_T 8 := lowSearchT s9_B s9_I7 48 (rfl)
def s10_T : Nat := 0x257aeae0257aeae0257aeae0257aeae
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,16,24),(4,0,16)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,7,[1,2,0,4])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s3_B s3_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s10_t : Tabs := (1,0,s10_C.map (mkCut true s10_Z),RE,RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D6 : BTree StP := BL []
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := levelEmpty
noncomputable def s10_G7x0:=[([w2,w1,w4,w0,w5],[1])]
noncomputable def s10_D7:=(BL s10_G7x0)
theorem s10_C7x0 : K true s10_T s10_t 6 s10_D6 s10_G7x0 = true := rfl
theorem s10_I7 : LevelNT true s10_T 7 s10_D7 := (LL s10_B s10_W s10_I6 s10_C7x0)
theorem s10_L : LowN true s10_R s10_T 8 := lowSearchT s10_B s10_I7 48 (rfl)
def s11_T : Nat := 0x6eee6eee6eee6eee6eee6eee6eee6eee
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s11_B s2_B s2_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0:=[([w2,w1,w4,w0],[1])]
noncomputable def s11_D4:=(BL s11_G4x0)
theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchT s11_B s11_I4 5 (rfl)
def s12_T : Nat := 0x1aba1aba1aba1aba1aba1aba1aba1aba
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s2_B s2_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s12_t : Tabs := (1,0,s12_C.map (mkCut true s12_Z),RE,RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D3 : BTree StP := BL []
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := levelEmpty
noncomputable def s12_G4x0:=[([w2,w1,w4,w0],[1])]
noncomputable def s12_D4:=(BL s12_G4x0)
theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_C4x0)
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchT s12_B s12_I4 5 (rfl)
def s13_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  intro s hs; cases hs
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s13_t : Tabs := (0,8,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D0 : BTree StP := BL []
theorem s13_I0 : LevelNT true s13_T 0 s13_D0 := levelEmpty
noncomputable def s13_G1x0:=[([w255,w4],[1,2]),([w2,w172],[1,3,2])]
noncomputable def s13_D1:=(BL s13_G1x0)
theorem s13_C1x0 : K true s13_T s13_t 0 s13_D0 s13_G1x0 = true := rfl
theorem s13_I1 : LevelNT true s13_T 1 s13_D1 := (LL s13_B s13_W s13_I0 s13_C1x0)
noncomputable def s13_G2x0:=[([w2,w110,w4],[1,2,3,4,6,0]),([w157,w2,w4],[1,5,3]),([w2,w33,w4],[3,4,1]),([w159,w2,w4],[3,4,7,2,0])]
noncomputable def s13_D2:=(BL s13_G2x0)
set_option maxHeartbeats 0 in theorem s13_C2x0 : K true s13_T s13_t 1 s13_D1 s13_G2x0 = true := rfl
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := (LL s13_B s13_W s13_I1 s13_C2x0)
noncomputable def s13_G3x0:=[([w2,w1,w4],[1,2,4,6,8,5,0])]
noncomputable def s13_D3:=(BL s13_G3x0)
theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
theorem s13_L : LowN true s13_R s13_T 4 := lowSearchT s13_B s13_I3 63 (rfl)
def s14_T : Nat := 0x7aa07aa07aa07aa07aa07aa07aa07aa
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s14_B s13_B s13_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D3 : BTree StP := BL []
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := levelEmpty
noncomputable def s14_G4x0:=[([w2,w1,w4,w0],[1])]
noncomputable def s14_D4:=(BL s14_G4x0)
theorem s14_C4x0 : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_C4x0)
theorem s14_L : LowN true s14_R s14_T 5 := lowSearchT s14_B s14_I4 5 (rfl)
def s15_T : Nat := 0x78faaaa078faaaa078faaaa078faaaa
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,16,20),(3,19,27),(4,0,16)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,4,1,3]),(0xcccccccccccccccccccccccccccccccc,5,[0,2,4,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0,1,2,4]),(0x330033003300330033003300330033,3,[0,4,2])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s15_B s11_B s11_L rfl,mkSlice (w:=2) s15_B s12_B s12_L rfl,mkSlice (w:=8) s15_B s14_B s14_L rfl,mkSlice (w:=0) s15_B s7_B s7_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (3,[])) (RL (0,[(0,0,3)]))) (RN (RL (0,[(2,0,2)])) (RL (2,[(3,2,3)])))) (RN (RN (RL (1,[])) (RL (0,[(0,1,2)]))) (RN (RL (0,[(0,0,2)])) (RL (1,[(0,2,3)]))))) (RN (RN (RN (RL (2,[])) (RL (2,[(0,1,3)]))) (RN (RL (2,[(0,0,1)])) (RL (1,[(3,1,2),(0,2,3)])))) (RN (RN (RL (0,[])) (RL (1,[(3,1,2)]))) (RN (RL (1,[(0,0,3)])) (RL (0,[(0,1,3)]))))))
def s15_t : Tabs := (16,32,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RN (RL (23,21)) (RL (16,2))) (RN (RL (23,22)) (RL (24,8)))) (RN (RN (RL (15,31)) (RL (19,2))) (RN (RL (26,27)) (RL (15,29))))) (RN (RN (RN (RL (25,27)) (RL (16,0))) (RN (RL (9,8)) (RL (1,4)))) (RN (RN (RL (11,27)) (RL (23,31))) (RN (RL (3,2)) (RL (7,20)))))) (RN (RN (RN (RN (RL (19,27)) (RL (24,22))) (RN (RL (7,21)) (RL (24,10)))) (RN (RN (RL (1,0)) (RL (16,8))) (RN (RL (25,21)) (RL (13,20))))) (RN (RN (RN (RL (17,21)) (RL (5,4))) (RN (RL (13,21)) (RL (5,20)))) (RN (RN (RL (16,20)) (RL (18,2))) (RN (RL (18,20)) (RL (3,4))))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0:=[([w59,w13,w17,w0],[3,2,1,6,5,7,16,18])]
noncomputable def s15_D3:=(BL s15_G3x0)
theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
noncomputable def s15_G4x0:=[([w104,w2,w4,w0,w5],[16,2,17,10,4,33,13,18,26,34]),([w192,w2,w1,w4,w5],[4,1,22,12,8,3,13,24,33]),([w17,w4,w0,w5,w34],[16,2,3,7,1,6,31,15,18,5,20,30,11,17]),([w70,w2,w1,w0,w5],[4,20,13,1,2,7,3,10,12,36,34])]
noncomputable def s15_G4x1:=[([w59,w17,w4,w0,w5],[16,3,2,6,17,1,27,11,7,21,18,26,35,0]),([w59,w13,w2,w1,w0],[1,2,8,9,5,3,13,7,6,10,12,14,0]),([w44,w2,w4,w0,w5],[6,16,2,1,7,3,32,11,21,18,5,33,35]),([w13,w17,w2,w0,w5],[2,3,6,4,5,1,16,18,7,15,10,11,12,0]),([w13,w2,w1,w85,w5],[6,13,3,1,4,22,2,10,5,34,46]),([w13,w90,w2,w1,w5],[3,2,6,4,5,1,9,14,8,7,11,12,10]),([w13,w6,w2,w1,w0],[4,3,2,8,5,6,1,14,9,10,12,15,11]),([w13,w2,w51,w0,w5],[6,2,4,9,1,3,8,14,17,11,5,10,29]),([w160,w2,w1,w4,w5],[4,15,3,9,2,7,33,14,16,5]),([w2,w1,w179,w0,w5],[27,13,1,8,2,5,3,17,12,36,34])]
noncomputable def s15_D4:=(BN (BL s15_G4x0) (BL s15_G4x1))
set_option maxHeartbeats 0 in theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C4x1 : K true s15_T s15_t 3 s15_D3 s15_G4x1 = true := rfl
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LN (LL s15_B s15_W s15_I3 s15_C4x0) (LL s15_B s15_W s15_I3 s15_C4x1))
noncomputable def s15_G5x0:=[([w13,w2,w1,w0,w5],[6,13,1,23,8,5,3,2,44,4,45,36,10,12,0]),([w90,w2,w1,w4,w5],[33,7,15,9,1,8,3,23,5,4,22,41,34,40,0]),([w45,w2,w1,w4,w0,w5],[8,3,2,4,7,6,1,9,19,15,11,21,10,14,5,12,33,35,34]),([w6,w2,w1,w4,w0,w5],[4,3,2,8,19,6,1,9,7,15,11,28,24,14,25,33,35,34,0]),([w59,w2,w1,w4,w0,w5],[4,1,2,9,19,13,3,6,7,21,24,14,25,33,35,36,34,0]),([w2,w51,w4,w0,w5],[33,9,11,2,8,17,10,1,4,42,43,35,0]),([w17,w2,w4,w0,w5],[33,7,11,16,2,1,3,20,17,5,4,38,15,37,39,0]),([w2,w1,w4,w85,w5],[33,13,20,1,8,22,12,2,3,4,23,47,34,48,0]),([w2,w1,w4,w0,w5,w34],[1,8,2,9,7,13,3,28,6,10,14,5,12,19,33,35,36,34,0])]
noncomputable def s15_D5:=(BL s15_G5x0)
set_option maxHeartbeats 0 in theorem s15_C5x0 : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_C5x0)
noncomputable def s15_G6x0:=[([w2,w1,w4,w0,w5],[6,35,4,19,34,36,9,1,5,2,8,0])]
noncomputable def s15_D6:=(BL s15_G6x0)
theorem s15_C6x0 : K true s15_T s15_t 5 s15_D5 s15_G6x0 = true := rfl
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := (LL s15_B s15_W s15_I5 s15_C6x0)
theorem s15_L : LowN true s15_R s15_T 7 := lowSearchT s15_B s15_I6 48 (rfl)
def s16_T : Nat := 0x2ae02ae02ae02ae02ae02ae02ae02ae
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,1,3])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s7_B s7_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s16_t : Tabs := (1,9,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RL (1,0)) (RL (5,13))) (RL (2,6))) (RN (RL (7,6)) (RL (2,10)))) (RN (RN (RL (2,0)) (RL (9,13))) (RN (RL (9,11)) (RL (9,8))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D3 : BTree StP := BL []
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := levelEmpty
noncomputable def s16_G4x0:=[([w2,w1,w4,w0],[1,2,5,6,7,9,3,4,8,10])]
noncomputable def s16_D4:=(BL s16_G4x0)
theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_C4x0)
theorem s16_L : LowN true s16_R s16_T 5 := lowSearchT s16_B s16_I4 5 (rfl)
def s17_T : Nat := 0x8aafa0008aafa0008aafa0008aafa
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,0,4),(3,4,12),(4,1,17)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s17_B s16_B s16_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D4 : BTree StP := BL []
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := levelEmpty
noncomputable def s17_G5x0:=[([w2,w1,w4,w0,w5],[1])]
noncomputable def s17_D5:=(BL s17_G5x0)
theorem s17_C5x0 : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := rfl
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_C5x0)
theorem s17_L : LowN true s17_R s17_T 6 := lowSearchT s17_B s17_I5 48 (rfl)
def s18_T : Nat := 0x2ce02ce02ce02ce02ce02ce02ce02ce
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,1,3])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s18_B s7_B s7_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s18_t : Tabs := (1,0,s18_C.map (mkCut true s18_Z),RE,RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D2 : BTree StP := BL []
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := levelEmpty
noncomputable def s18_G3x0:=[([w2,w1,w4,w0],[1])]
noncomputable def s18_D3:=(BL s18_G3x0)
theorem s18_C3x0 : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_C3x0)
theorem s18_L : LowN true s18_R s18_T 4 := lowSearchT s18_B s18_I3 5 (rfl)
def stop_T : Nat := 0x5270f0faaeeaaee05270f0faaeeaaee
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,32,36),(3,2,10),(4,35,51),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,8,[1,3,0,5,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,8,[0,4,2,1,5]),(0xffff0000ffff0000ffff0000ffff0000,8,[0,1,3,2,5]),(0x33333333333333333333333333333333,7,[0,4,2,3,5]),(0xf0f00000f0f00000f0f00000f0f0000,7,[1,3,0,5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0,4,1,3,5]),(0x33003300330033003300330033003300,5,[0,4,2,5]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,5,[0,4,2,5]),(0xff000000ff000000ff000000ff0000,6,[0,2,1,5]),(0xcc000000cc000000cc000000cc000000,4,[0,2,5]),(0xc000c000c000c000c000c000c000c00,4,[0,5,4]),(0xcc000000cc000000cc000000cc00,3,[0,5,2]),(0x5555000055550000555500005555,4,[1,5,3,2]),(0x33000000330000003300000033,3,[0,5,2]),(0x55000000550000005500000055,3,[1,5,2]),(0x3300000033000000330000003300,3,[0,5,2])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s4_B s4_L rfl,mkSlice (w:=0) stop_B s9_B s9_L rfl,mkSlice (w:=16) stop_B s10_B s10_L rfl,mkSlice (w:=0) stop_B s15_B s15_L rfl,mkSlice (w:=16) stop_B s3_B s3_L rfl,mkSlice (w:=4) stop_B s17_B s17_L rfl,mkSlice (w:=8) stop_B s14_B s14_L rfl,mkSlice (w:=10) stop_B s14_B s14_L rfl,mkSlice (w:=16) stop_B s6_B s6_L rfl,mkSlice (w:=26) stop_B s13_B s13_L rfl,mkSlice (w:=10) stop_B s2_B s2_L rfl,mkSlice (w:=10) stop_B s7_B s7_L rfl,mkSlice (w:=0) stop_B s18_B s18_L rfl,mkSlice (w:=0) stop_B s7_B s7_L rfl,mkSlice (w:=0) stop_B s7_B s7_L rfl,mkSlice (w:=8) stop_B s7_B s7_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (12,[])) (RL (2,[(1,0,3),(1,0,4)]))) (RL (3,[(0,0,1),(2,0,4),(3,2,4)]))) (RN (RN (RL (0,[(0,2,4),(1,2,3),(3,5,6)])) (RL (1,[(0,0,1),(2,0,4),(3,2,4)]))) (RL (1,[(2,0,4),(3,5,3)])))) (RN (RN (RN (RL (4,[(3,2,3),(2,2,3)])) (RL (2,[(3,3,4),(2,5,0),(1,1,6)]))) (RL (2,[(1,0,1),(3,5,4)]))) (RN (RL (1,[(0,0,1),(1,5,2),(0,4,6)])) (RL (1,[(0,1,4)]))))) (RN (RN (RN (RN (RL (5,[(0,0,1)])) (RL (2,[(1,0,3),(3,0,4),(1,6,1)]))) (RL (1,[(0,0,1),(2,0,4),(1,6,3)]))) (RN (RN (RL (3,[(0,0,4)])) (RL (2,[(0,0,1)]))) (RL (2,[(2,0,4),(1,5,3),(1,2,5)])))) (RN (RN (RN (RL (3,[(0,0,1),(2,0,4)])) (RL (0,[(0,2,3),(0,3,4)]))) (RL (1,[(2,0,4)]))) (RN (RL (1,[(0,0,1),(3,5,4),(0,2,6)])) (RL (0,[(1,2,3),(3,2,3),(0,3,4)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (1,[(0,0,1),(1,0,4),(3,2,4)]))) (RL (0,[(1,2,3),(3,5,0)]))) (RN (RN (RL (0,[(0,2,4),(3,5,3),(2,2,3)])) (RL (1,[(0,0,1),(3,2,4),(1,0,6)]))) (RL (2,[(2,0,4),(3,5,1),(1,3,5)])))) (RN (RN (RN (RL (3,[(3,0,4)])) (RL (1,[(0,0,1),(3,5,4),(0,0,4)]))) (RL (1,[(2,0,3),(3,5,4)]))) (RN (RL (0,[(0,2,4),(3,5,3),(2,2,6)])) (RL (0,[(0,3,4),(2,5,0)]))))) (RN (RN (RN (RN (RL (10,[(0,0,2)])) (RL (1,[(0,0,1),(1,4,5),(3,2,6)]))) (RL (0,[(1,2,3),(2,2,3)]))) (RN (RL (0,[(1,2,3),(1,5,0)])) (RL (0,[(3,0,3),(0,3,4)])))) (RN (RN (RN (RL (2,[(1,0,1)])) (RL (0,[(3,0,2),(3,5,3)]))) (RL (0,[(1,2,3),(0,3,4),(3,2,6)]))) (RN (RL (0,[(3,2,3),(3,5,4)])) (RL (1,[(3,0,4),(3,2,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (1,[(0,0,1),(0,0,4)]))) (RL (2,[(1,0,4),(2,0,4)]))) (RN (RN (RL (0,[(0,2,3),(1,2,3),(3,5,6)])) (RL (0,[(0,2,4),(2,0,3)]))) (RL (0,[(2,2,3),(1,5,0),(2,4,5)])))) (RN (RN (RN (RL (2,[])) (RL (2,[(3,3,4),(2,5,0),(2,4,6)]))) (RL (0,[(1,0,2),(2,5,3),(2,4,6)]))) (RN (RL (3,[(1,0,4),(2,5,2)])) (RL (0,[(0,3,4),(3,2,5)]))))) (RN (RN (RN (RN (RL (2,[(1,0,4)])) (RL (1,[(0,0,4),(0,5,1),(1,0,4)]))) (RL (1,[(2,0,4),(3,5,1)]))) (RN (RL (1,[(1,0,3),(0,0,1)])) (RL (2,[(3,3,4),(2,1,4)])))) (RN (RN (RN (RL (1,[(0,0,1),(2,0,4)])) (RL (8,[(1,0,2)]))) (RL (0,[(1,0,2),(2,5,3)]))) (RN (RL (1,[(2,0,4),(1,5,2)])) (RL (3,[(2,0,3)])))))) (RN (RN (RN (RN (RN (RL (4,[(0,2,3),(1,2,3)])) (RL (0,[(0,2,4),(2,2,3),(1,0,6)]))) (RL (1,[(1,0,4),(0,5,1)]))) (RN (RN (RL (0,[(0,3,4),(3,5,2)])) (RL (0,[(0,2,3)]))) (RL (1,[(1,0,3),(0,5,1)])))) (RN (RN (RN (RL (1,[(3,2,4),(0,1,4)])) (RL (8,[(1,0,1),(1,0,2)]))) (RL (2,[(2,1,4),(1,5,0)]))) (RN (RL (2,[(3,0,1),(0,5,4)])) (RL (1,[(3,0,4),(1,5,3),(3,2,4)]))))) (RN (RN (RN (RN (RL (1,[(0,0,1),(3,5,4)])) (RL (2,[(3,0,4),(3,5,1),(3,3,5)]))) (RL (2,[(1,0,3)]))) (RN (RL (2,[(2,0,4),(3,5,1)])) (RL (1,[(3,2,4),(2,0,5)])))) (RN (RN (RN (RL (3,[(0,1,4),(3,5,0)])) (RL (0,[(1,0,2),(0,3,4)]))) (RL (0,[(1,0,2),(2,5,1)]))) (RN (RL (0,[(0,3,4),(3,5,2),(1,1,6)])) (RL (0,[(3,2,3),(0,3,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (1,[(0,0,1),(1,5,2),(2,0,4)]))) (RL (1,[(3,0,4),(3,5,1),(3,2,4)]))) (RN (RN (RL (1,[(1,0,4),(2,5,2)])) (RL (1,[(0,0,1),(3,0,4)]))) (RL (0,[(2,2,3),(1,5,0)])))) (RN (RN (RN (RL (0,[(0,2,4),(3,5,3),(1,0,6)])) (RL (2,[(3,3,4),(2,5,0),(1,2,6)]))) (RL (0,[(0,2,4),(2,3,4),(3,6,2)]))) (RN (RL (0,[(1,0,2)])) (RL (2,[(3,0,1)]))))) (RN (RN (RN (RN (RL (0,[(0,3,4),(0,5,2),(1,2,3),(3,6,7)])) (RL (1,[(0,0,1),(1,5,2)]))) (RL (0,[(2,2,3),(3,5,4)]))) (RN (RN (RL (7,[(3,2,3)])) (RL (0,[(0,2,4),(1,5,0),(3,1,6)]))) (RL (0,[(2,2,3),(1,5,1)])))) (RN (RN (RN (RL (2,[(0,0,4),(1,0,4),(3,5,6)])) (RL (0,[(3,0,2),(0,3,4)]))) (RL (0,[(2,2,3),(1,5,0),(0,3,4)]))) (RN (RL (0,[(3,0,2),(1,5,3)])) (RL (0,[(3,2,3),(3,5,0),(2,4,5)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (1,[(0,0,1),(1,0,4),(2,0,4)]))) (RL (0,[(0,2,3),(2,2,3)]))) (RN (RN (RL (0,[(0,2,4),(1,3,5)])) (RL (2,[(3,3,4),(0,0,1)]))) (RL (0,[(2,2,3),(1,5,1),(2,4,5)])))) (RN (RN (RN (RL (3,[(0,0,1),(1,0,4)])) (RL (0,[(0,2,4),(1,5,0)]))) (RL (0,[(3,0,2),(1,5,3),(0,4,6)]))) (RN (RL (1,[(0,0,1),(3,5,4),(2,0,4)])) (RL (0,[(3,2,3),(1,5,0),(2,4,5)]))))) (RN (RN (RN (RN (RL (2,[(1,0,4),(2,5,3)])) (RL (1,[(0,0,1),(1,4,5),(2,0,4)]))) (RL (0,[(0,2,4),(3,5,3),(0,2,3)]))) (RN (RL (0,[(1,0,2),(2,5,1),(2,2,4)])) (RL (1,[(3,2,4),(1,0,5)])))) (RN (RN (RN (RL (3,[(3,2,4)])) (RL (0,[(3,0,2),(1,5,3),(0,3,4)]))) (RL (1,[(2,0,4),(3,0,4)]))) (RN (RL (2,[(3,0,4),(3,5,1),(1,2,5)])) (RL (0,[(3,2,3),(0,3,4),(1,2,6)]))))))) (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (1,[(0,0,1),(1,0,4),(3,5,6)]))) (RL (2,[(0,0,4),(3,0,4)]))) (RN (RN (RL (2,[(3,3,4),(2,5,0)])) (RL (2,[(3,3,4),(0,0,5)]))) (RL (1,[(2,0,4),(1,5,3),(3,2,4)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(0,2,4),(3,5,3),(2,1,6)]))) (RL (1,[(0,0,1),(1,5,2),(2,4,6)]))) (RN (RL (2,[(3,0,4),(3,3,5)])) (RL (0,[(0,3,4),(1,5,0),(3,1,6)]))))) (RN (RN (RN (RN (RL (0,[(0,2,4),(1,2,3)])) (RL (1,[(0,0,1),(3,5,4),(1,0,4)]))) (RL (1,[(1,3,4),(2,5,2)]))) (RN (RL (3,[(0,0,1),(2,0,3)])) (RL (0,[(1,0,3),(0,3,4)])))) (RN (RN (RN (RL (3,[(0,0,1),(3,5,4)])) (RL (1,[(1,0,4),(3,0,4)]))) (RL (0,[(1,0,2),(0,5,3)]))) (RN (RL (2,[(3,0,4),(3,5,1),(3,3,4)])) (RL (0,[(0,2,4),(1,0,2),(2,6,1)])))))) (RN (RN (RN (RN (RN (RL (9,[(3,1,2)])) (RL (1,[(0,0,1),(2,0,4),(2,3,6)]))) (RL (2,[(2,0,4),(3,5,1),(3,3,4)]))) (RN (RN (RL (2,[(3,3,4),(0,0,4)])) (RL (0,[(0,2,3),(0,4,5)]))) (RL (0,[(1,0,2),(0,3,4),(2,5,6)])))) (RN (RN (RN (RL (8,[])) (RL (1,[(0,0,4),(1,0,4)]))) (RL (0,[(1,0,2),(0,5,4),(0,3,6)]))) (RN (RL (3,[(2,0,4),(1,5,2)])) (RL (1,[(1,0,3),(3,5,4)]))))) (RN (RN (RN (RN (RL (2,[(2,0,4),(1,5,3)])) (RL (1,[(0,0,4),(0,5,1),(2,0,4)]))) (RL (1,[(0,0,1),(1,5,2),(2,4,5),(1,3,7),(0,4,6)]))) (RN (RL (2,[(3,0,4),(3,5,1)])) (RL (0,[(0,3,4),(2,0,3)])))) (RN (RN (RN (RL (0,[(0,3,4),(0,5,2),(2,3,6)])) (RL (1,[(0,0,1),(3,2,4),(2,0,6)]))) (RL (1,[(2,0,4),(3,2,4),(1,5,6)]))) (RN (RL (0,[(0,3,4),(3,5,2),(1,0,6)])) (RL (1,[(0,0,1),(1,5,2),(2,4,5)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (1,[(0,0,1),(3,5,4),(3,2,4)]))) (RL (2,[(3,0,4),(1,5,1),(3,3,5)]))) (RN (RN (RL (2,[(3,0,4),(3,3,4)])) (RL (1,[(0,0,1),(3,0,4),(1,5,6)]))) (RL (2,[(2,0,4),(1,5,1),(1,3,5)])))) (RN (RN (RN (RL (1,[(0,0,1),(3,2,4)])) (RL (2,[(3,3,4),(2,5,0),(2,1,6)]))) (RL (1,[(0,0,1),(1,5,2),(2,4,5),(0,4,6)]))) (RN (RL (0,[(1,2,3),(3,2,3)])) (RL (0,[(0,3,4),(3,5,2),(2,0,6)]))))) (RN (RN (RN (RN (RL (2,[(2,0,4),(3,0,4)])) (RL (1,[(0,0,1),(2,0,4),(1,2,6)]))) (RL (0,[(0,2,4),(1,2,3),(2,2,3)]))) (RN (RN (RL (1,[(1,3,4),(1,5,0)])) (RL (0,[(0,2,3),(3,2,3)]))) (RL (0,[(2,2,3),(1,5,1),(0,3,4)])))) (RN (RN (RN (RL (3,[(0,1,4)])) (RL (1,[(1,0,4)]))) (RL (0,[(1,2,3),(0,3,4),(2,5,6)]))) (RN (RL (1,[(0,0,1),(3,5,4),(1,3,6)])) (RL (2,[(1,0,1),(1,5,4)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (1,[(0,0,1),(3,5,4),(2,0,4),(1,7,3)]))) (RL (0,[(2,2,3)]))) (RN (RN (RL (6,[(0,0,1)])) (RL (1,[(1,0,4),(2,5,2),(0,1,4)]))) (RL (0,[(2,2,3),(3,5,0)])))) (RN (RN (RN (RL (0,[(0,2,4)])) (RL (0,[(1,2,3),(2,2,3),(3,6,4)]))) (RL (0,[(0,2,4),(1,3,5),(2,2,3)]))) (RN (RL (1,[(3,0,4),(1,5,3)])) (RL (0,[(3,2,3),(2,0,5),(0,3,4)]))))) (RN (RN (RN (RN (RL (0,[(0,2,4),(2,2,3)])) (RL (1,[(0,0,1),(1,4,5)]))) (RL (0,[(3,2,3),(1,5,0),(0,3,4)]))) (RN (RL (1,[(0,1,4),(3,5,0)])) (RL (1,[(3,2,4),(1,0,5),(0,1,6)])))) (RN (RN (RN (RL (2,[(2,0,4)])) (RL (0,[(0,2,4),(3,5,3),(1,0,6),(2,2,6)]))) (RL (1,[(1,0,4),(2,5,2),(0,1,5)]))) (RN (RL (1,[(0,0,1),(3,5,4),(2,3,6)])) (RL (1,[(3,0,4),(0,1,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (14,[])) (RL (0,[(0,2,4),(0,2,3)]))) (RL (0,[(1,2,3),(3,2,3),(3,6,4)]))) (RN (RN (RL (5,[(0,1,4)])) (RL (1,[(0,0,1),(3,2,4),(1,5,6)]))) (RL (1,[(2,0,4),(1,5,3),(3,0,4)])))) (RN (RN (RN (RL (3,[(0,0,1)])) (RL (1,[(0,0,1)]))) (RL (0,[(0,2,4),(0,3,5)]))) (RN (RL (0,[(0,3,4),(0,5,2),(2,2,5)])) (RL (0,[(0,3,4),(1,5,0)]))))) (RN (RN (RN (RN (RL (2,[(3,0,4)])) (RL (0,[(0,2,4),(3,5,3),(1,1,6),(2,2,6)]))) (RL (1,[(2,0,4),(3,5,1),(3,2,4)]))) (RN (RL (2,[(3,3,4),(3,0,1)])) (RL (0,[(1,0,3),(2,5,1),(0,3,4)])))) (RN (RN (RN (RL (0,[(0,2,4),(0,3,5),(1,2,3)])) (RL (0,[(3,0,2)]))) (RL (1,[(1,0,4),(0,1,4)]))) (RN (RL (0,[(0,2,4),(3,3,5)])) (RL (0,[(3,2,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(0,3,4),(0,5,2),(1,2,3)])) (RL (1,[(0,0,1),(2,0,4),(1,6,3),(3,2,4)]))) (RL (1,[(2,0,4),(1,5,3)]))) (RN (RN (RL (0,[(0,2,4),(3,5,3),(2,0,6)])) (RL (0,[(0,2,3),(0,3,4),(3,6,2)]))) (RL (1,[(2,0,4),(3,5,3),(3,2,4)])))) (RN (RN (RN (RL (2,[(3,3,4),(2,0,4)])) (RL (0,[(0,2,3),(1,2,3),(3,5,6),(2,4,7)]))) (RL (0,[(0,3,4),(0,5,2),(3,2,3)]))) (RN (RL (0,[(1,0,2),(0,5,4)])) (RL (1,[(3,0,4),(1,5,3),(0,1,4)]))))) (RN (RN (RN (RN (RL (4,[(3,2,3),(1,1,4)])) (RL (1,[(0,0,4),(0,5,1)]))) (RL (0,[(1,0,2),(2,5,1),(0,3,4)]))) (RN (RL (2,[(1,0,3),(3,0,4),(3,6,1)])) (RL (1,[(3,2,4)])))) (RN (RN (RN (RL (2,[(3,0,4),(1,1,5)])) (RL (1,[(3,2,4),(1,0,4),(0,6,1)]))) (RL (3,[(2,0,3),(0,1,4)]))) (RN (RL (1,[(3,0,4),(3,5,1)])) (RL (0,[(2,0,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (13,[])) (RL (1,[(0,0,1),(1,5,2),(1,0,4),(0,4,6)]))) (RL (0,[(0,2,4),(2,2,3),(2,0,6)]))) (RN (RN (RL (2,[(1,0,4),(3,0,4)])) (RL (0,[(0,2,4),(3,2,3)]))) (RL (3,[(0,0,4),(0,5,1)])))) (RN (RN (RN (RL (0,[(0,3,4),(0,5,2)])) (RL (1,[(0,0,1),(3,5,4),(3,2,6)]))) (RL (0,[(1,0,2),(2,5,1),(2,3,4),(3,7,2)]))) (RN (RL (1,[(0,0,1),(3,0,4),(1,6,3)])) (RL (0,[(0,3,4),(3,2,5),(1,0,6)]))))) (RN (RN (RN (RN (RL (0,[(0,2,4),(3,5,3)])) (RL (0,[(0,2,4),(2,2,3),(1,1,6)]))) (RL (1,[(0,0,1),(1,0,4),(3,2,6)]))) (RN (RL (3,[(3,2,4),(0,1,4)])) (RL (1,[(3,2,4),(0,1,4),(3,6,0)])))) (RN (RN (RN (RL (3,[(1,0,4)])) (RL (0,[(3,0,2),(0,2,4)]))) (RL (0,[(3,2,3),(1,5,0)]))) (RN (RL (2,[(1,0,3),(3,0,4)])) (RL (1,[(3,0,4),(3,5,3),(3,2,4)])))))) (RN (RN (RN (RN (RN (RL (1,[(0,0,1),(1,0,4)])) (RL (2,[(1,0,3),(3,0,4),(1,6,2)]))) (RL (0,[(0,3,4),(2,2,3)]))) (RN (RN (RL (1,[(0,0,4),(0,5,1),(1,0,4),(3,6,7)])) (RL (0,[(0,2,4),(0,0,5)]))) (RL (0,[(2,2,3),(3,5,0),(2,4,5)])))) (RN (RN (RN (RL (3,[(2,0,4)])) (RL (3,[(0,0,1),(1,5,2),(3,3,5)]))) (RL (0,[(0,2,4),(0,3,5),(1,2,3),(3,6,7)]))) (RN (RL (1,[(0,0,4),(1,0,4),(3,5,6)])) (RL (1,[(3,0,4),(1,5,3),(2,1,5)]))))) (RN (RN (RN (RN (RL (15,[])) (RL (1,[(0,0,4),(0,5,1),(3,2,4)]))) (RL (7,[(0,2,3)]))) (RN (RL (3,[(2,0,4),(3,2,4)])) (RL (2,[(3,3,4),(2,0,5)])))) (RN (RN (RN (RL (2,[(3,0,4),(1,0,3),(0,6,4)])) (RL (1,[(1,0,4),(3,2,4)]))) (RL (0,[(1,2,3),(0,3,4),(3,6,2)]))) (RN (RL (0,[(0,2,4),(3,5,3),(2,0,6),(2,1,6)])) (RL (1,[(3,0,4),(0,1,4),(3,6,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(0,0,1),(1,5,2),(1,0,4)]))) (RL (1,[(1,0,4),(3,0,4),(3,6,1)]))) (RN (RN (RL (2,[(1,0,1),(2,5,2)])) (RL (5,[(2,0,1)]))) (RL (2,[(2,0,4),(1,1,5)])))) (RN (RN (RN (RL (1,[(3,0,4)])) (RL (1,[(0,0,1),(3,5,4),(2,3,6),(0,2,6)]))) (RL (0,[(0,3,4),(0,5,2),(2,2,3)]))) (RN (RL (3,[(0,0,4),(3,2,4)])) (RL (2,[(0,1,4)]))))) (RN (RN (RN (RN (RL (4,[(1,2,3)])) (RL (0,[(0,2,4),(3,3,5),(1,2,3)]))) (RL (1,[(3,3,4)]))) (RN (RL (6,[(3,2,3)])) (RL (2,[(2,1,4)])))) (RN (RN (RN (RL (0,[(1,2,3),(0,2,4),(3,6,3)])) (RL (0,[(3,0,2),(3,5,3),(0,3,4)]))) (RL (2,[(1,0,1),(2,5,2),(3,3,4)]))) (RN (RL (1,[(0,0,1),(3,5,4),(1,3,6),(3,2,6)])) (RL (0,[(0,2,4),(1,0,2)])))))) (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[(0,0,1),(1,5,2),(2,4,5),(1,3,7)]))) (RL (1,[(3,0,4),(3,5,3)]))) (RN (RN (RL (3,[(0,0,1),(3,2,4)])) (RL (0,[(0,2,3),(0,4,5),(1,2,3),(3,6,7)]))) (RL (0,[(2,2,3),(0,5,0)])))) (RN (RN (RN (RL (3,[(2,0,3),(3,2,4)])) (RL (1,[(0,0,4),(3,2,4)]))) (RL (2,[(2,0,4),(1,2,5)]))) (RN (RL (2,[(0,0,4),(2,0,4)])) (RL (0,[(3,2,3),(3,5,0)]))))) (RN (RN (RN (RN (RL (2,[(0,0,4)])) (RL (1,[(0,0,1),(1,3,4),(1,6,0)]))) (RL (6,[(0,0,1),(1,4,2)]))) (RN (RL (1,[(0,0,4)])) (RL (2,[(3,3,4),(0,1,4)])))) (RN (RN (RN (RL (0,[(0,2,4),(3,5,3),(1,1,6)])) (RL (1,[(0,0,1),(2,0,4),(3,2,4),(1,6,7)]))) (RL (1,[(2,0,4),(3,2,4)]))) (RN (RL (2,[(3,0,1),(1,5,4)])) (RL (2,[(1,0,3),(0,5,4),(1,0,4)]))))))))))
def stop_t : Tabs := (339,93,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (49,57)) (RL (13,36))) (RL (9,10))) (RN (RN (RL (22,38)) (RL (32,38))) (RL (17,4)))) (RN (RN (RN (RL (19,51)) (RL (17,51))) (RL (7,37))) (RN (RN (RL (5,36)) (RL (1,37))) (RL (56,57))))) (RN (RN (RN (RN (RL (1,0)) (RL (5,39))) (RL (5,37))) (RN (RN (RL (32,16)) (RL (34,16))) (RL (9,8)))) (RN (RN (RN (RL (21,37)) (RL (29,36))) (RL (33,16))) (RN (RN (RL (41,57)) (RL (40,44))) (RL (29,37)))))) (RN (RN (RN (RN (RN (RL (49,51)) (RL (3,0))) (RL (27,57))) (RN (RN (RL (11,10)) (RL (40,14))) (RL (22,39)))) (RN (RN (RN (RL (35,51)) (RL (48,51))) (RL (7,38))) (RN (RN (RL (11,14)) (RL (3,10))) (RL (6,4))))) (RN (RN (RN (RN (RL (50,51)) (RL (33,51))) (RL (42,30))) (RN (RN (RL (27,26)) (RL (17,16))) (RL (49,20)))) (RN (RN (RN (RL (6,10)) (RL (7,51))) (RL (21,20))) (RN (RL (32,0)) (RL (41,45))))))) (RN (RN (RN (RN (RN (RN (RL (2,10)) (RL (34,51))) (RL (25,57))) (RN (RN (RL (35,37)) (RL (32,37))) (RL (40,26)))) (RN (RN (RN (RL (53,37)) (RL (6,36))) (RL (29,61))) (RN (RN (RL (50,54)) (RL (2,4))) (RL (35,39))))) (RN (RN (RN (RN (RL (32,36)) (RL (32,10))) (RL (48,24))) (RN (RN (RL (53,52)) (RL (34,0))) (RL (53,61)))) (RN (RN (RN (RL (18,51)) (RL (7,55))) (RL (48,16))) (RN (RL (53,55)) (RL (53,39)))))) (RN (RN (RN (RN (RN (RL (2,0)) (RL (33,20))) (RL (58,59))) (RN (RN (RL (15,14)) (RL (42,44))) (RL (23,39)))) (RN (RN (RN (RL (23,55)) (RL (21,36))) (RL (48,52))) (RN (RN (RL (53,20)) (RL (42,26))) (RL (42,14))))) (RN (RN (RN (RN (RL (33,37)) (RL (3,51))) (RL (22,54))) (RN (RN (RL (6,38)) (RL (49,36))) (RL (53,54)))) (RN (RN (RN (RL (49,37)) (RL (21,52))) (RL (41,44))) (RN (RL (6,14)) (RL (5,4)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0:=[([w55,w26,w0,w3],[5,4,2,6,1,3,101]),([w55,w6,w1,w18],[9,4,2,1,3,96,97]),([w55,w1,w18,w3],[5,4,6,2,1,3,101]),([w2,w272,w18,w3],[33,9,5,4,35,95,14])]
noncomputable def stop_G3x1:=[([w26,w19,w0,w8],[4,2,1,3,14]),([w55,w2,w1,w18],[6,9,2,1,4,3]),([w35,w1,w19,w18],[5,4,2,1,3,6,14]),([w1,w19,w94,w8],[4,2,1,3,14]),([w92,w19,w0,w8],[4,2,1,3,14]),([w199,w2,w18,w3],[3,5,9,1,4,33,14,35,95]),([w1,w19,w18,w8],[4,2,1,3,14]),([w55,w37,w6,w0],[4,9,2,1,3,97,96]),([w54,w1,w19,w8],[1,2,3,6,7,5,19,14]),([w35,w26,w19,w0],[5,4,2,1,3,6,14])]
noncomputable def stop_D3:=(BN (BL stop_G3x0) (BL stop_G3x1))
set_option maxHeartbeats 0 in theorem stop_C3x0 : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C3x1 : K true stop_T stop_t 2 stop_D2 stop_G3x1 = true := rfl
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LN (LL stop_B stop_W stop_I2 stop_C3x0) (LL stop_B stop_W stop_I2 stop_C3x1))
noncomputable def stop_G4x0:=[([w15,w2,w26,w142,w3],[5,4,9,19,2,1,36,29,39,14,3,95,97]),([w9,w15,w1,w18,w3],[4,2,1,5,19,3,9,26,6,7,38,0]),([w9,w10,w1,w19,w0],[4,2,39,16,1,5,19,3,9,112]),([w10,w2,w1,w19,w142],[5,16,39,4,9,19,2,1,14,3]),([w27,w37,w4,w0,w3],[5,6,30,2,14,13,1,16,4,15,101,103]),([w9,w7,w6,w1,w18],[29,3,2,1,5,4,12,9,19,6,14]),([w9,w15,w6,w1,w18],[4,5,2,9,1,3,19,29,26,6,21,0]),([w2,w1,w19,w18,w3],[5,4,2,1,3,6,38,9,98,0])]
noncomputable def stop_G4x1:=[([w27,w231,w4,w0,w3],[6,2,14,13,1,5,16,30,4,15,101,103]),([w27,w32,w4,w0,w3],[5,6,4,2,14,13,1,16,18,15,101,103]),([w9,w54,w1,w21,w3],[1,6,3,2,5,21,17,9,7,394,96]),([w2,w26,w19,w0,w3],[5,4,2,1,3,6,39,9,98,0]),([w55,w10,w1,w0,w3],[5,4,2,16,1,3,94,17,96,0]),([w2,w249,w26,w0,w3],[19,9,5,34,1,2,14,100])]
noncomputable def stop_G4x2:=[([w63,w6,w47,w0,w3],[7,4,1,2,3,5,17,35,16]),([w16,w27,w1,w0,w3],[4,6,1,13,7,2,20,3,14,10]),([w15,w2,w18,w186,w3],[5,9,33,35,8,11,38,14,1,4,3,95,0]),([w15,w27,w1,w0,w3],[4,2,5,1,26,48,19,16,3,7,112]),([w9,w26,w21,w0,w3],[4,2,6,1,5,3,27,9,39,14,96]),([w198,w27,w1,w0,w3],[4,14,2,26,20,16,48,1,3,112]),([w7,w27,w1,w0,w3],[7,4,1,2,5,3,14,98]),([w27,w28,w4,w0,w3],[6,5,4,2,14,13,1,16,7,8,15,101]),([w27,w252,w4,w0,w3],[6,2,14,20,7,4,30,1,15,13,104]),([w15,w2,w26,w18,w3],[5,4,9,19,2,1,8,29,11,39,14,3,95]),([w15,w2,w1,w19,w18],[5,4,9,19,38,2,1,39,21,14,3,103,0])]
noncomputable def stop_G4x3:=[([w15,w2,w135,w18,w3],[5,4,9,19,2,1,36,11,39,14,3,95,103]),([w27,w1,w4,w23,w3],[6,10,4,2,14,13,1,98,18,8]),([w27,w111,w4,w0,w3],[5,6,30,2,14,13,1,16,4,15,96]),([w27,w1,w4,w31,w3],[6,2,4,14,1,28,98,16,18,15,94,103,132]),([w27,w72,w4,w0,w3],[6,20,2,4,14,1,13,8,3,15,97,98]),([w10,w2,w1,w19,w18],[5,9,6,4,19,38,39,16,2,1,0]),([w27,w1,w21,w0,w3],[5,4,2,1,3,6,14,96,94,100,112]),([w27,w1,w74,w0,w3],[5,4,2,1,3,112,14,96,94]),([w27,w1,w30,w0,w3],[4,27,7,6,2,1,3,10,18,15,14,13]),([w9,w10,w71,w1,w0],[4,6,1,9,7,5,29,2,25,19,16,3])]
noncomputable def stop_G4x4:=[([w54,w2,w1,w19,w3],[5,1,2,3,8,21,19,6,39,9,101,0]),([w55,w6,w1,w0,w3],[16,5,3,1,2,4,17,7,14,95,94]),([w63,w6,w1,w31,w3],[7,4,19,1,2,3,17,34,16]),([w27,w47,w4,w0,w3],[4,5,6,2,14,13,1,16,18,15,101,103]),([w15,w2,w26,w19,w0],[5,2,1,4,3,39,21,9,14,252,0]),([w10,w2,w26,w19,w0],[5,9,2,1,39,4,6,3,16,252,0]),([w9,w1,w21,w18,w3],[4,2,6,1,5,3,27,9,38,14,96]),([w10,w2,w135,w19,w0],[5,16,39,4,9,19,2,1,14,3]),([w55,w10,w6,w1,w0],[5,4,2,9,17,1,3,16,94,96,0]),([w9,w15,w26,w0,w3],[2,4,1,5,19,3,9,29,6,48,39,0])]
noncomputable def stop_G4x5:=[([w1,w57,w19,w0,w8],[2,1,16,3,6,7,5,19,4,14,0]),([w15,w1,w18,w3,w8],[4,2,1,3,26,6,7,14,371,0]),([w10,w2,w133,w19,w0],[5,16,4,2,8,1,21,3,39,38,6]),([w27,w1,w4,w18,w3],[6,20,14,4,2,1,28,9,18,32,103,98,132]),([w27,w1,w4,w277,w3],[6,13,14,4,20,2,18,1,32,103,98,132]),([w27,w1,w4,w86,w3],[6,20,4,2,14,13,18,1,8,97,98]),([w55,w6,w1,w19,w0],[16,4,1,2,5,3,19,112,94]),([w102,w1,w94,w3,w8],[4,9,2,1,3,26,6,7,19,14,0]),([w10,w37,w2,w19,w0],[5,2,8,1,16,21,4,3,39,38,6]),([w15,w35,w1,w18,w3],[4,5,9,19,2,1,36,8,7,14,3,95,0])]
noncomputable def stop_G4x6:=[([w46,w1,w19,w0,w8],[4,2,1,16,3,7,5,14,94,0]),([w9,w15,w2,w1,w18],[4,2,6,1,9,8,3,5,35,13,26,11,0]),([w27,w29,w4,w0,w3],[4,6,7,2,14,1,43,16,91,18,3,15,104]),([w10,w1,w19,w0,w8],[4,2,1,16,3,7,21,14,94,0]),([w146,w10,w1,w19,w0],[16,4,2,39,5,1,19,3,8,112]),([w9,w15,w37,w6,w0],[2,5,4,9,1,3,19,39,29,6,38,0]),([w10,w35,w1,w19,w0],[5,16,4,8,2,1,3,21,7,14,0]),([w149,w15,w2,w18,w3],[5,9,35,33,3,4,2,8,38,14,95,389,0])]
noncomputable def stop_G4x7:=[([w27,w26,w4,w0,w3],[6,20,4,7,2,30,1,15,14,41,104]),([w15,w2,w133,w18,w3],[5,4,9,19,2,1,8,6,38,14,3,101,217]),([w15,w14,w2,w1,w18],[4,8,26,2,1,3,11,14]),([w24,w1,w19,w0,w8],[4,16,1,2,3,7,5,23,14,94]),([w54,w1,w21,w3,w8],[1,2,6,3,9,5,20,7,35,21,0]),([w15,w37,w2,w18,w3],[5,4,2,1,3,8,6,38,9,14,98,217])]
noncomputable def stop_G4x8:=[([w54,w15,w2,w1,w3],[5,1,3,2,11,6,9,21,19,14,35]),([w15,w2,w1,w182,w3],[5,4,2,1,8,3,11,38,9,14,95]),([w26,w21,w0,w3,w8],[4,2,1,3,6,9,5,20,17,0]),([w55,w6,w1,w0,w8],[4,1,2,9,3,6,34,5,14]),([w92,w21,w0,w3,w8],[4,2,1,3,6,9,33,20,17,0]),([w64,w1,w19,w0,w8],[1,2,34,7,5,3,49,33,4,14]),([w15,w26,w0,w3,w8],[2,1,4,3,29,6,48,14,407,0]),([w55,w10,w2,w1,w0],[8,14,16,2,4,17,1,3,96,94,109,0]),([w102,w92,w0,w3,w8],[2,1,9,4,3,6,29,48,33,14,0]),([w15,w35,w26,w0,w3],[2,1,5,4,3,29,8,36,9,14,95,0])]
noncomputable def stop_G4x9:=[([w63,w6,w29,w0,w3],[7,4,6,33,1,2,3,16,17,9]),([w2,w1,w137,w19,w0],[5,4,16,39,2,1,33,98,94,97]),([w1,w21,w18,w3,w8],[4,2,1,3,6,9,5,20,38,0]),([w1,w21,w94,w3,w8],[4,2,1,3,6,9,19,20,38,0])]
noncomputable def stop_D4:=(BN (BN (BN (BL stop_G4x0) (BL stop_G4x1)) (BN (BN (BL stop_G4x2) (BL stop_G4x3)) (BL stop_G4x4))) (BN (BN (BL stop_G4x5) (BN (BL stop_G4x6) (BL stop_G4x7))) (BN (BL stop_G4x8) (BL stop_G4x9))))
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x1 : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x2 : K true stop_T stop_t 3 stop_D3 stop_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x3 : K true stop_T stop_t 3 stop_D3 stop_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x4 : K true stop_T stop_t 3 stop_D3 stop_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x5 : K true stop_T stop_t 3 stop_D3 stop_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x6 : K true stop_T stop_t 3 stop_D3 stop_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x7 : K true stop_T stop_t 3 stop_D3 stop_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x8 : K true stop_T stop_t 3 stop_D3 stop_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C4x9 : K true stop_T stop_t 3 stop_D3 stop_G4x9 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LN (LN (LL stop_B stop_W stop_I3 stop_C4x0) (LL stop_B stop_W stop_I3 stop_C4x1)) (LN (LN (LL stop_B stop_W stop_I3 stop_C4x2) (LL stop_B stop_W stop_I3 stop_C4x3)) (LL stop_B stop_W stop_I3 stop_C4x4))) (LN (LN (LL stop_B stop_W stop_I3 stop_C4x5) (LN (LL stop_B stop_W stop_I3 stop_C4x6) (LL stop_B stop_W stop_I3 stop_C4x7))) (LN (LL stop_B stop_W stop_I3 stop_C4x8) (LL stop_B stop_W stop_I3 stop_C4x9))))
noncomputable def stop_G5x0:=[([w39,w7,w2,w1,w12,w3],[19,1,2,3,7,8,11,10,21,33,13,17,12,96]),([w147,w7,w2,w1,w0,w3],[7,3,19,11,2,1,13,6,4,12,21,33,17,96]),([w6,w1,w4,w18,w3,w8],[4,6,1,32,3,29,9,77,23,18,12,5,20,38,0]),([w63,w2,w1,w31,w5,w3],[8,4,2,1,3,7,10,24,34,94,95,0]),([w22,w2,w1,w4,w23,w3],[8,1,13,38,96,10,2,99,121]),([w22,w56,w2,w1,w0,w3],[3,8,13,2,17,1,10,96,22,21,94]),([w10,w2,w71,w1,w0,w3],[5,4,8,2,1,11,3,29,9,106,113,94,0]),([w9,w24,w28,w4,w0,w3],[6,3,7,1,23,2,5,14,24,27,9,16,8,15,94]),([w22,w7,w2,w111,w0,w3],[2,1,8,17,13,3,4,29,10,5,21,94,98])]
noncomputable def stop_G5x1:=[([w10,w2,w1,w19,w21,w0],[5,16,4,2,1,21,3,20,50,38,9,6,94]),([w22,w7,w20,w1,w0,w3],[4,1,2,5,8,19,13,17,7,22,21,28,94,109,96]),([w9,w10,w2,w1,w4,w18],[4,6,14,1,12,29,32,61,5,35,9,38,50,10,3,8,18,96,0]),([w9,w10,w1,w4,w31,w3],[4,6,2,7,1,53,10,3,27,34,29,18,15,14,28,94,96,97,0]),([w6,w1,w4,w94,w3,w8],[4,6,1,32,3,29,25,9,23,18,19,20,38,0]),([w22,w16,w2,w1,w0,w3],[8,4,13,2,1,17,11,3,10,20,29,21,94]),([w25,w32,w4,w0,w5,w3],[5,6,4,2,11,14,25,1,22,18,3,15,16,101,103]),([w40,w7,w2,w1,w12,w3],[5,7,1,2,3,10,98,39,41,17,12,95,97])]
noncomputable def stop_G5x2:=[([w211,w6,w2,w1,w0,w3],[8,12,4,2,1,3,17,11,9,7,5,94,100]),([w9,w10,w1,w21,w0,w3],[4,6,2,1,5,16,3,27,9,7,14,96,94,0]),([w9,w10,w1,w30,w0,w3],[4,2,6,7,1,27,49,10,3,5,12,29,18,15,14,28,94,0]),([w16,w2,w1,w0,w38,w3],[8,13,4,2,1,3,20,7,10,31,9,102]),([w7,w2,w1,w31,w38,w3],[11,4,2,1,3,19,7,8,31,17,42,95]),([w9,w32,w24,w4,w0,w3],[6,3,2,11,23,1,14,28,97,27,9,18,16,21,15,94]),([w22,w7,w2,w72,w0,w3],[2,1,8,13,4,3,17,11,94,33,10,21,98])]
noncomputable def stop_G5x3:=[([w7,w2,w1,w116,w48,w0],[5,8,4,2,1,7,3,6,12,95]),([w7,w6,w2,w1,w18,w3],[2,1,4,3,29,5,8,12,6,23,61,157,0]),([w25,w6,w1,w4,w0,w3],[10,6,3,1,25,2,8,11,94,7,14,18,4,15,68,97,95]),([w9,w56,w6,w1,w0,w3],[7,6,3,2,19,17,5,1,59,9,16,15,21,14,95]),([w9,w24,w1,w4,w23,w3],[3,11,6,2,23,14,5,1,4,27,9,16,18,8,28,99]),([w10,w20,w1,w4,w0,w8],[4,2,6,1,3,13,7,41,77,12,9,14,18,15,5,20,112,94]),([w9,w77,w6,w1,w0,w3],[4,7,6,1,2,5,3,19,17,16,21,28,120,116]),([w9,w15,w10,w6,w1,w0],[4,2,5,9,1,26,48,17,3,25,19,21,16,0]),([w25,w1,w4,w0,w52,w3],[5,6,4,2,11,25,7,1,3,8,18,15,16,68,14,96]),([w22,w2,w28,w4,w0,w3],[3,6,2,17,8,1,10,7,96,14,39,94,95])]
noncomputable def stop_G5x4:=[([w10,w6,w2,w1,w19,w0],[9,4,2,1,21,3,5,39,94,16,23,147]),([w7,w20,w35,w1,w0,w3],[4,1,2,3,7,5,8,22,12,13,17,100,94,112]),([w10,w14,w2,w1,w4,w18],[4,6,9,5,29,2,1,38,3,8,50,10,14,18,32,0]),([w15,w6,w2,w1,w18,w3],[4,2,1,3,5,9,8,29,38,23,61,79,95,206,0]),([w9,w7,w6,w1,w31,w3],[4,7,1,2,3,19,53,5,42,16,21,17,28,108,94,0]),([w27,w1,w4,w0,w12,w3],[6,20,4,7,2,1,3,44,18,15,13,14,97,112]),([w9,w15,w6,w1,w0,w3],[4,1,16,2,5,3,19,26,48,9,7,21,17,14,198,0]),([w9,w7,w10,w6,w1,w0],[4,1,6,5,2,12,17,3,9,25,19,21,14,7,222,0]),([w9,w16,w6,w1,w0,w3],[7,4,6,1,2,20,3,64,17,16,21,28,116,120]),([w22,w68,w1,w4,w0,w3],[8,3,2,13,5,1,6,96,10,39,94,97]),([w7,w2,w1,w183,w12,w3],[5,36,4,2,1,3,8,21,10,12,95])]
noncomputable def stop_G5x5:=[([w2,w1,w57,w19,w0,w3],[5,2,1,16,3,8,21,19,39,4,9,101,94,0]),([w15,w10,w2,w1,w142,w3],[5,4,2,1,16,3,63,48,13,9,14,157,96,97,384,0]),([w25,w161,w4,w0,w5,w3],[6,2,11,14,25,1,5,22,4,18,3,15,16,101,103]),([w16,w25,w1,w0,w5,w3],[4,1,11,25,7,2,20,3,16,14,22,28,94]),([w11,w27,w1,w4,w0,w3],[4,8,2,5,14,13,6,19,1,16,18,15,94,169,0]),([w6,w114,w4,w0,w3,w8],[3,1,6,2,4,7,9,16,23,18,15,12,5,20,94]),([w9,w10,w2,w26,w4,w0],[6,2,3,11,12,17,1,8,41,5,35,9,10,50,30,15,94,96]),([w10,w37,w2,w4,w18,w3],[5,6,4,2,30,1,29,9,27,14,32,12,97,101,216,0]),([w22,w11,w32,w4,w0,w3],[6,2,5,4,14,8,13,19,1,21,18,15,96,97,121,0])]
noncomputable def stop_G5x6:=[([w9,w1,w57,w21,w0,w3],[6,2,5,21,17,7,1,16,96,27,9,94,0]),([w6,w1,w19,w0,w3,w8],[4,1,2,3,16,7,23,9,21,107,0]),([w15,w10,w2,w135,w0,w3],[5,2,4,1,16,3,58,26,13,9,14,128,97,96,382,0]),([w7,w25,w1,w0,w5,w3],[3,1,11,5,2,7,4,8,16,14,25,28,98]),([w27,w1,w4,w0,w3,w8],[4,6,2,1,7,3,10,13,29,9,18,15,112,94,0]),([w6,w29,w4,w0,w3,w8],[3,1,6,2,4,7,9,16,23,18,15,12,33,20,94]),([w7,w81,w6,w1,w0,w3],[11,4,5,2,1,10,12,58,6,19,17,9,69]),([w16,w2,w29,w0,w5,w3],[8,4,2,1,3,20,7,10,9,17,95,98])]
noncomputable def stop_G5x7:=[([w64,w2,w1,w19,w0,w3],[1,2,21,5,4,16,22,3,29,33,98,39,9,94,97,0]),([w149,w10,w2,w4,w18,w3],[6,5,9,3,1,4,29,96,30,27,14,54,12,207,95,97,0]),([w9,w10,w47,w4,w0,w3],[6,2,4,7,1,5,10,3,49,53,35,29,18,15,14,28,96,94,0]),([w6,w92,w4,w0,w3,w8],[3,6,1,2,7,25,9,33,94,23,30,15,20,17,0]),([w7,w10,w2,w26,w0,w3],[5,2,1,8,4,3,11,6,10,17,12,28,128,108]),([w10,w81,w1,w4,w0,w3],[4,5,6,2,10,9,28,96,7,27,1,98])]
noncomputable def stop_G5x8:=[([w15,w10,w2,w26,w0,w3],[5,2,1,4,3,8,6,17,9,14,171,98,96,223,213,0]),([w10,w14,w2,w26,w4,w0],[8,2,9,5,11,3,17,1,6,10,50,14,19,30,15,94]),([w9,w7,w6,w47,w0,w3],[7,1,2,4,3,5,33,53,25,16,6,21,17,28,236,0]),([w7,w2,w47,w0,w38,w3],[3,1,2,4,11,5,7,8,16,31,13,42]),([w63,w2,w47,w0,w5,w3],[8,4,11,35,24,2,1,3,7,16,94,0]),([w54,w7,w6,w2,w1,w3],[1,2,3,11,5,8,17,12,6,9,7,62,19,37,95,0]),([w153,w10,w2,w26,w0,w3],[5,2,1,6,12,19,11,34,9,16,14,128,96,95]),([w6,w26,w4,w0,w3,w8],[3,6,1,2,7,41,9,5,20,23,30,15,17,94,0]),([w167,w1,w4,w0,w3,w8],[3,7,1,6,2,4,13,20,16,9,18,15,395,94,112]),([w16,w2,w1,w0,w97,w3],[8,4,2,1,3,20,7,13,9,10,95])]
noncomputable def stop_G5x9:=[([w22,w39,w2,w1,w4,w3],[6,13,1,3,21,8,96,10,7,56,94]),([w6,w1,w251,w4,w0,w3],[7,1,9,4,6,5,2,25,20,75,23,49,18,15,94]),([w77,w20,w2,w1,w0,w3],[8,4,1,2,3,13,5,11,21,7,9,17,100,94]),([w22,w11,w28,w4,w0,w3],[6,2,5,8,14,13,19,1,7,17,15,97,96,0]),([w22,w7,w11,w1,w0,w3],[4,1,8,5,2,3,7,19,10,22,14,36,17,94,0]),([w7,w2,w1,w116,w0,w3],[5,4,2,1,7,3,8,21,12,109,100]),([w15,w10,w20,w2,w1,w0],[2,4,5,1,8,13,3,17,21,61,14,113,96,94]),([w10,w2,w114,w4,w0,w3],[5,6,4,2,9,1,96,7,97,16,27,12,94,98]),([w25,w1,w4,w23,w5,w3],[6,5,4,2,11,14,1,8,3,95,9,18,16,28,77])]
noncomputable def stop_G5x10:=[([w15,w20,w2,w1,w0,w3],[4,2,1,3,8,5,21,22,9,13,17,96,109,94]),([w16,w20,w2,w1,w0,w3],[8,4,1,2,3,13,20,11,21,7,9,17,100,94]),([w9,w10,w37,w4,w0,w3],[6,2,30,5,4,1,19,29,10,27,9,7,21,15,14,28,0]),([w9,w106,w1,w4,w0,w3],[6,7,2,3,5,1,17,96,27,9,16,18,50,15,39,94]),([w9,w7,w24,w1,w0,w3],[7,4,1,2,3,5,23,16,14,17,28,227,94]),([w22,w40,w2,w1,w4,w3],[3,6,1,17,10,7,96,8,4,14,39,121,95])]
noncomputable def stop_G5x11:=[([w43,w7,w2,w1,w0,w96],[7,3,19,2,1,6,10,11,39,17,4,12,33,95]),([w43,w7,w2,w1,w0,w12],[7,3,19,2,1,6,10,11,39,17,4,12,33,95]),([w10,w2,w1,w19,w0,w3],[5,4,2,1,3,16,8,21,9,153,109,94,0]),([w6,w1,w19,w21,w0,w8],[4,1,2,3,16,5,20,9,49,6,17,94,112]),([w7,w10,w20,w2,w1,w0],[8,2,4,1,13,3,17,21,113,5,61,28,94]),([w10,w2,w29,w4,w0,w3],[33,1,4,6,10,9,2,3,96,27,12,94,98]),([w9,w6,w28,w4,w0,w3],[6,3,7,1,5,2,17,95,27,9,16,14,8,15,39,94]),([w25,w1,w4,w184,w5,w3],[6,25,14,4,11,8,19,2,1,18,3,16,103,132,95]),([w25,w1,w30,w0,w5,w3],[4,27,8,22,2,1,3,11,14,25,18,15,16,109]),([w25,w1,w4,w31,w5,w3],[6,4,2,11,14,1,8,3,99,95,18,15,16,28,103]),([w7,w2,w28,w0,w12,w3],[5,4,2,1,7,3,8,39,12,95]),([w7,w2,w176,w0,w12,w3],[5,4,2,1,7,3,8,21,12,95])]
noncomputable def stop_G5x12:=[([w7,w2,w1,w48,w0,w12],[5,8,4,2,1,7,3,13,10,6,12,95]),([w27,w1,w4,w0,w3],[4,6,2,14,13,1,112,169,26,3,96,104,15,100,94,0]),([w10,w1,w4,w18,w3,w8],[4,6,2,1,3,36,29,7,77,18,32,9,12,5,20,14,95,0]),([w10,w2,w1,w4,w182,w3],[5,6,2,4,9,1,3,96,7,27,14,32,12,95,103,98,132,0]),([w46,w1,w4,w94,w3,w8],[4,6,9,25,2,1,36,3,29,7,18,32,23,47,14,95,0]),([w25,w2,w177,w4,w0,w5],[6,2,25,10,8,1,9,11,14,3,15,96,104,94]),([w7,w50,w24,w1,w0,w3],[7,4,1,2,3,5,10,19,12,24,8,14]),([w7,w2,w72,w0,w12,w3],[4,33,7,3,2,1,8,21,12,95])]
noncomputable def stop_G5x13:=[([w9,w39,w6,w1,w4,w3],[7,6,2,3,53,1,21,10,17,33,27,9,8,14,18,178,257]),([w2,w1,w178,w0,w96,w3],[19,3,7,2,1,10,13,11,31,33,4,17,12,95]),([w146,w6,w1,w19,w0,w3],[16,4,1,2,5,3,19,21,8,7,17,147,94,0]),([w7,w20,w1,w0,w3,w8],[4,1,2,3,7,16,6,12,261,112,0]),([w15,w10,w2,w1,w19,w0],[5,4,2,16,9,1,3,21,13,14,153,255,386,0]),([w9,w7,w10,w1,w0,w3],[4,1,2,7,3,10,5,19,14,29,17,149,0]),([w7,w2,w1,w31,w12,w3],[4,2,1,3,19,7,8,21,42,95]),([w22,w11,w1,w4,w23,w3],[4,6,5,8,14,19,13,2,1,18,99,96,121,0]),([w22,w11,w111,w4,w0,w3],[8,2,30,14,6,13,7,1,33,53,5,4,15,121,94,0])]
noncomputable def stop_G5x14:=[([w7,w2,w1,w0,w96,w3],[5,4,2,1,7,3,10,8,31,13,12,95]),([w9,w15,w10,w1,w0,w3],[4,2,1,5,19,26,48,16,3,9,7,17,0]),([w9,w40,w6,w1,w4,w3],[6,7,1,3,5,17,10,27,9,4,15,14,18,50,39,95,99,381]),([w9,w6,w1,w4,w23,w3],[3,11,6,2,5,1,4,38,95,27,9,16,14,18,8,51]),([w25,w28,w4,w0,w5,w3],[6,5,2,3,11,14,7,1,8,43,15,16,94,101]),([w25,w24,w1,w4,w0,w3],[10,5,6,3,1,14,25,2,11,8,18,15,96,130]),([w7,w2,w1,w23,w12,w3],[5,36,4,2,1,3,8,39,10,12,95]),([w24,w2,w1,w19,w0,w3],[5,16,3,1,2,4,8,31,22,9,156,94,0])]
noncomputable def stop_G5x15:=[([w20,w1,w21,w0,w3,w8],[3,1,2,4,6,7,9,13,5,20,94,107,0]),([w10,w2,w26,w21,w0,w3],[5,6,2,1,9,4,3,128,55,97,366,96,365,0]),([w20,w1,w74,w0,w3,w8],[3,1,2,4,107,12,13,20,94,0]),([w16,w20,w1,w0,w3,w8],[4,1,2,3,6,7,16,13,9,17,112,0]),([w22,w27,w1,w4,w0,w3],[8,13,4,2,14,7,22,1,5,18,15,94,169,96,0]),([w22,w11,w72,w4,w0,w3],[8,2,6,14,4,13,22,1,5,33,11,3,15,96,94,0]),([w7,w20,w1,w0,w98,w3],[4,1,2,3,8,5,7,16,21,66,12,13,17,94])]
noncomputable def stop_G5x16:=[([w15,w10,w2,w1,w18,w3],[5,4,9,19,8,2,1,6,16,61,14,3,206,96,123,0]),([w202,w10,w2,w1,w18,w3],[5,4,6,9,19,34,29,96,16,14,32,54,157,95]),([w7,w10,w2,w1,w18,w3],[5,4,8,2,1,3,29,6,10,61,12,28,157,108]),([w7,w6,w2,w26,w0,w3],[4,2,1,3,11,5,8,17,12,6,7,128]),([w9,w10,w37,w6,w4,w0],[6,2,9,3,14,21,1,25,27,17,10,38,30,55,15,96,94,97,0]),([w7,w130,w2,w1,w0,w3],[4,2,1,3,11,5,8,13,9,7,12,17,100,94]),([w10,w2,w1,w21,w18,w3],[5,4,6,9,2,1,3,157,55,96,361,253,97,0]),([w15,w6,w2,w26,w0,w3],[2,1,4,3,17,9,8,11,95,39,23,171]),([w25,w47,w4,w0,w5,w3],[4,5,6,2,11,14,25,1,7,8,18,3,15,16,103]),([w54,w6,w1,w4,w3,w8],[1,32,3,6,7,25,9,5,20,56,23,30,21,0]),([w130,w1,w4,w0,w3,w8],[3,1,6,2,4,7,9,16,23,18,15,12,5,20,94]),([w148,w16,w2,w1,w0,w3],[7,10,13,8,3,1,2,4,11,20,29,9,46,25,94])]
noncomputable def stop_G5x17:=[([w54,w10,w2,w1,w4,w3],[2,5,6,1,11,9,97,96,32,27,14,12,95,0]),([w7,w6,w2,w114,w0,w3],[4,2,1,3,11,5,8,17,12,16,9,7,94]),([w7,w10,w50,w1,w0,w3],[4,1,7,2,10,3,5,19,8,14,29,13,12,28]),([w27,w20,w1,w4,w0,w3],[6,3,1,2,5,4,20,13,7,14,18,15,112,94,0]),([w223,w2,w1,w4,w0,w3],[5,13,4,2,6,96,7,27,1,79,94,97,109,100]),([w46,w92,w4,w0,w3,w8],[6,2,9,4,30,1,7,25,10,36,15,23,47,14,95,0]),([w7,w6,w2,w29,w0,w3],[4,1,2,3,11,33,8,17,12,16,9,7,94]),([w27,w2,w1,w4,w0,w3],[3,8,1,13,94,2,7,5,18,4,15,101,112,104,100,132]),([w10,w27,w2,w1,w4,w0],[4,2,6,13,9,1,3,8,94,41,61,12,18,15,112,97,96]),([w10,w26,w4,w0,w3,w8],[6,2,4,30,1,7,10,36,41,15,9,12,5,20,14,95,0]),([w16,w46,w6,w1,w0,w3],[4,6,1,25,9,2,20,3,64,158])]
noncomputable def stop_G5x18:=[([w10,w37,w4,w0,w3,w8],[6,2,30,4,1,29,10,7,13,15,9,12,5,20,14,187]),([w15,w10,w1,w0,w3,w8],[4,2,1,3,26,48,16,7,13,14,198,0]),([w16,w10,w1,w0,w3,w8],[4,1,2,3,7,6,10,12,9,5,29,13,28,120]),([w15,w2,w26,w0,w3],[5,2,1,4,17,34,8,19,3,95,29,213,39,223,171,0]),([w7,w10,w14,w2,w1,w0],[11,8,3,1,2,4,17,29,94,28]),([w40,w10,w2,w1,w4,w3],[1,3,6,5,10,9,96,4,27,14,35,12,94,95,98]),([w102,w46,w1,w0,w3,w8],[4,2,9,1,26,16,3,48,7,13,14,158,0]),([w7,w46,w1,w0,w3,w8],[4,1,2,7,3,10,9,126,29,12,13]),([w40,w6,w1,w4,w3,w8],[1,3,6,2,7,43,10,9,5,20,15,23,18,35,17]),([w9,w7,w6,w29,w0,w3],[7,1,2,4,3,33,5,12,16,21,17,28,108,363,94,0]),([w7,w2,w132,w1,w0,w3],[11,5,4,2,1,3,22,8,9,12,13,94,100])]
noncomputable def stop_G5x19:=[([w7,w10,w1,w0,w3,w8],[4,1,2,3,7,10,9,29,13,166,102]),([w46,w232,w4,w0,w3,w8],[6,2,9,30,4,1,29,10,7,13,15,12,23,47,14,97]),([w16,w46,w1,w0,w3,w8],[4,1,2,7,3,6,12,10,9,23,29,13,20,28]),([w7,w32,w24,w2,w0,w3],[3,11,5,2,1,4,8,12,16,6,9,22,13,28]),([w39,w10,w2,w1,w4,w3],[1,3,8,19,10,2,9,6,96,33,14,35,12,257]),([w39,w6,w1,w4,w3,w8],[2,8,1,3,7,9,10,19,6,13,23,18,35,33,12,20,21]),([w20,w2,w71,w1,w0,w3],[4,2,1,3,8,5,17,7,16,9,25,21,94]),([w15,w10,w14,w2,w1,w0],[2,4,8,16,26,17,1,3,11,63,14,0]),([w124,w6,w1,w4,w3,w8],[1,3,6,2,7,9,10,19,15,13,23,18,35,33,12,20,17]),([w9,w63,w6,w1,w0,w3],[7,4,2,1,3,17,106,16,21,28,94,413,0]),([w25,w1,w4,w0,w38,w3],[5,6,4,2,11,14,25,1,7,8,18,3,15,16,96])]
noncomputable def stop_G5x20:=[([w40,w2,w1,w30,w5,w3],[7,3,27,6,1,10,12,11,4,22,41,98,17,99]),([w11,w24,w2,w1,w19,w0],[4,8,1,2,3,31,5,60,16,21,23,9,94,0]),([w22,w11,w1,w4,w86,w3],[8,4,13,6,14,2,33,53,5,18,1,121,99,96,0]),([w9,w6,w1,w4,w18,w3],[6,4,29,1,32,5,3,38,95,27,9,14,18,0]),([w7,w24,w1,w0,w3,w8],[7,4,1,2,3,126,16,9,13,12,94]),([w40,w16,w2,w1,w5,w3],[6,2,1,7,10,3,20,9,11,22,35,17,98])]
noncomputable def stop_G5x21:=[([w43,w7,w6,w2,w1,w0],[3,2,1,10,19,12,11,17,8,9,4,6,7,33,96]),([w10,w2,w26,w4,w18,w3],[5,6,9,4,2,30,1,36,11,27,14,32,12,95,103,98,96,0]),([w10,w37,w14,w2,w4,w0],[2,8,9,5,10,4,21,30,1,6,11,38,14,15]),([w32,w2,w4,w0,w121,w3],[5,4,6,2,1,3,22,10,9,18,15,8,12,13]),([w39,w16,w2,w1,w5,w3],[8,2,1,7,11,12,3,20,10,9,56,35,13,101]),([w39,w2,w1,w30,w5,w3],[7,1,3,27,6,2,10,12,11,56,41,9,21,100,101]),([w64,w1,w21,w0,w3,w8],[1,2,34,4,7,9,5,20,3,29,49,6,94,0]),([w16,w24,w1,w0,w3,w8],[7,4,1,2,3,12,9,16,5,13,20,47,24,94]),([w124,w16,w2,w1,w5,w3],[6,2,1,7,10,3,20,9,11,22,35,13,98]),([w7,w2,w243,w1,w0,w3],[11,5,4,2,1,3,22,8,9,12,13,94,100])]
noncomputable def stop_G5x22:=[([w43,w16,w2,w1,w0,w5],[9,7,3,20,2,1,10,6,11,4,13,22,100,101]),([w6,w2,w1,w19,w0,w8],[4,1,2,3,9,94,22,17,153]),([w9,w7,w10,w2,w1,w0],[4,1,11,8,2,3,17,12,42,29,9,13,5,94]),([w25,w2,w28,w4,w0,w5],[6,2,9,3,43,10,8,1,14,11,15,96,94,104]),([w2,w1,w137,w21,w0,w3],[4,2,6,1,16,34,96,94,29,98,97,0]),([w9,w10,w1,w4,w0,w53],[4,6,2,5,14,7,9,10,1,28,13,27,29,18,15,94,96]),([w6,w1,w139,w0,w3,w8],[3,1,6,2,4,7,12,16,49,18,15,9,5,94,102]),([w6,w1,w4,w119,w3,w8],[3,1,6,2,4,7,34,25,16,23,18,15,5,20,94]),([w9,w46,w1,w4,w0,w8],[4,6,2,9,7,1,34,10,3,13,12,23,29,18,15,14,28,94]),([w6,w1,w4,w23,w3,w8],[4,6,2,1,3,11,9,16,13,23,18,8,12,5,20,38]),([w16,w24,w2,w1,w0,w3],[8,12,20,10,3,1,2,4,24,9,7,102,94]),([w107,w1,w4,w0,w3,w8],[3,7,1,6,2,4,9,5,16,23,18,15,12,20,94])]
noncomputable def stop_G5x23:=[([w43,w6,w1,w4,w0,w8],[9,3,2,6,1,7,21,20,10,13,4,12,23,18,15]),([w6,w1,w140,w0,w3,w8],[1,2,4,6,7,9,25,16,5,20,23,3,94]),([w6,w2,w1,w19,w0,w53],[4,1,2,3,9,5,22,94,21,17,156,147]),([w9,w6,w1,w19,w0,w3],[4,16,1,2,3,5,19,7,21,17,153,256,147,94,0]),([w6,w1,w74,w0,w3,w8],[3,1,2,4,16,12,147,23,20,94]),([w10,w62,w1,w4,w0,w3],[4,5,6,2,10,9,20,96,1,3,12,94,98]),([w9,w15,w10,w2,w1,w0],[4,2,14,8,16,9,34,26,17,1,13,5,11,63,3,0]),([w9,w27,w1,w4,w0,w3],[4,6,2,7,14,10,1,28,29,18,15,112,96,94,169,0]),([w10,w27,w6,w1,w4,w0],[4,2,6,9,14,25,1,13,41,65,12,3,55,18,15,94,265,97,96]),([w6,w1,w30,w0,w3,w8],[3,1,6,2,4,7,12,16,49,18,15,9,119,94]),([w7,w24,w2,w1,w23,w3],[11,5,4,2,1,3,8,12,16,9,23,13,28,99])]
noncomputable def stop_G5x24:=[([w122,w6,w1,w21,w0,w8],[4,32,1,3,9,5,20,2,35,7,49,94,147]),([w9,w10,w1,w4,w0,w8],[4,6,2,9,7,1,34,10,3,13,12,29,18,15,14,28,94,96]),([w6,w1,w4,w31,w3,w8],[3,1,6,2,4,7,34,16,23,18,15,42,19,20,94]),([w7,w2,w29,w0,w12,w3],[4,33,7,2,1,3,8,21,12,95])]
noncomputable def stop_G5x25:=[([w77,w10,w2,w1,w0,w3],[8,5,4,2,1,11,3,12,10,9,29,13,28,94,120]),([w10,w2,w1,w139,w0,w3],[5,6,4,2,12,1,96,7,97,27,9,94,109,100]),([w10,w2,w1,w4,w119,w3],[5,6,4,2,34,1,96,7,16,27,42,94,97,98]),([w10,w14,w1,w4,w0,w8],[3,8,1,10,2,4,11,94,29,14,18,5,15,20]),([w106,w1,w4,w0,w3,w8],[3,7,6,2,1,9,5,20,16,18,35,15,12,17,94]),([w16,w46,w2,w1,w0,w3],[8,3,1,12,10,2,4,11,9,7,20,29,13,25,28,94]),([w25,w2,w1,w4,w184,w5],[25,14,6,3,10,8,1,2,11,18,99,95,103]),([w16,w25,w2,w1,w0,w5],[8,3,1,11,9,2,4,25,34,28,16,13,94])]
noncomputable def stop_G5x26:=[([w154,w2,w1,w0,w120,w3],[8,17,4,19,7,3,2,1,10,21,12,95]),([w9,w77,w6,w1,w0,w53],[9,4,19,1,2,3,7,5,16,6,21,28]),([w9,w7,w6,w1,w0,w53],[4,1,2,5,3,12,7,9,19,16,6,21,28]),([w10,w2,w4,w18,w186,w3],[6,5,9,2,4,30,29,11,96,27,14,32,12,215,95,0]),([w56,w10,w2,w1,w0,w3],[19,3,2,12,10,5,96,9,97,14,1,35,98,95]),([w9,w16,w6,w1,w0,w8],[4,1,2,9,3,7,12,34,13,20,16,6,21,28]),([w25,w20,w1,w4,w0,w3],[6,3,1,5,2,4,25,7,8,16,11,14,18,15,68,96,94])]
noncomputable def stop_G5x27:=[([w7,w6,w2,w1,w48,w0],[8,4,12,1,2,3,17,6,11,16,7]),([w16,w2,w1,w93,w0,w3],[8,11,12,4,20,7,3,2,1,9,13,100]),([w16,w2,w1,w48,w0,w5],[6,11,4,20,7,3,2,1,8,16,13,9]),([w7,w2,w1,w0,w120,w3],[5,4,2,1,7,3,10,8,21,13,12,95]),([w10,w2,w1,w140,w0,w3],[5,6,4,2,1,9,96,7,97,27,12,94,109,100]),([w10,w2,w1,w74,w0,w3],[6,5,4,2,1,16,12,96,27,94,156,97]),([w153,w10,w2,w1,w0,w3],[19,1,2,16,12,5,96,9,34,97,14,98,95]),([w10,w2,w1,w30,w0,w3],[27,4,1,6,11,12,2,10,3,94,29,5,9,96]),([w10,w2,w1,w4,w31,w3],[19,6,3,2,10,34,1,96,94,27,42,98]),([w9,w6,w26,w4,w0,w3],[6,3,7,1,5,2,17,95,27,9,14,30,15,39,94,0]),([w222,w1,w4,w0,w3,w8],[3,7,6,2,1,9,19,16,23,18,35,33,15,12,20,17,94]),([w25,w2,w1,w4,w23,w5],[9,6,3,1,65,14,10,8,2,11,18,99,103]),([w7,w24,w2,w28,w0,w3],[11,5,4,2,1,3,8,12,24,16,6,9,7])]
noncomputable def stop_G5x28:=[([w16,w10,w2,w1,w0,w3],[8,4,2,20,1,10,3,12,11,9,29,13,28,94,120]),([w9,w7,w6,w1,w0,w8],[4,1,2,3,7,12,25,9,42,16,6,21,28,102]),([w6,w28,w4,w0,w3,w8],[3,6,1,2,7,9,5,20,16,13,23,8,15,12,17,94]),([w7,w25,w2,w1,w0,w5],[8,3,1,11,12,2,4,25,28,16,41,13,94,98])]
noncomputable def stop_G5x29:=[([w54,w2,w1,w21,w3],[96,5,8,1,2,21,9,20,393,95,0]),([w15,w2,w1,w26,w0,w3],[5,1,2,9,8,19,34,95,29,39,14,4]),([w50,w6,w71,w1,w0,w3],[5,4,17,1,2,3,12,19,110,7,130]),([w50,w6,w35,w1,w0,w3],[4,12,1,2,17,3,8,7,18,63,88,100,102]),([w7,w10,w35,w1,w0,w3],[3,1,2,7,4,5,10,9,29,13,12,28,94,102]),([w123,w7,w2,w1,w12,w3],[1,2,5,7,3,8,95,21,62,13,17,12,98]),([w22,w123,w2,w1,w4,w3],[8,32,21,1,13,96,99,10,97])]
noncomputable def stop_G5x30:=[([w10,w2,w1,w48,w4,w0],[5,21,6,9,4,2,1,96,8,7,16,14,3]),([w15,w64,w2,w1,w0,w3],[2,1,9,8,34,5,4,29,21,22,3,33,14,101,94]),([w2,w26,w21,w0,w3],[96,5,17,6,3,4,2,1,20,9,50,128,0]),([w9,w10,w37,w2,w4,w0],[2,8,14,3,9,10,34,21,1,13,5,12,11,38,30,6,15,94]),([w15,w10,w35,w1,w0,w3],[4,2,5,1,16,3,58,63,7,13,9,14,198,0]),([w15,w37,w6,w2,w0,w3],[2,1,5,4,3,9,8,29,6,21,22,13,16,118,96,0]),([w9,w6,w71,w1,w0,w3],[4,2,1,5,3,17,19,7,106,16,21,94,0]),([w25,w29,w4,w0,w5,w3],[4,6,2,11,14,43,1,8,3,95,18,15,16,99,104]),([w9,w10,w26,w4,w0,w3],[6,2,4,5,30,1,7,27,9,10,36,17,15,14,28,96,0])]
noncomputable def stop_G5x31:=[([w10,w37,w2,w21,w0,w3],[5,6,2,1,3,4,16,9,29,55,96,187,253,0]),([w27,w6,w1,w4,w0,w3],[6,20,3,1,25,2,4,265,23,13,14,18,15,97,94,0]),([w15,w156,w2,w1,w0,w3],[5,2,8,4,1,16,3,95,39,13,9,14,164,128,0]),([w27,w14,w1,w4,w0,w3],[10,19,4,8,1,2,3,14,18,15,25,94,429]),([w25,w177,w4,w0,w5,w3],[6,2,11,14,8,1,25,7,33,3,15,16,99,104]),([w32,w24,w4,w0,w3,w8],[3,6,2,1,11,9,23,20,94,18,16,13,15,12,14])]
noncomputable def stop_G5x32:=[([w43,w10,w2,w1,w4,w0],[3,6,19,1,12,21,2,96,14,4,9,7,16,33,27]),([w7,w210,w2,w1,w0,w3],[11,5,1,2,7,8,12,42,100,21,96]),([w122,w10,w2,w1,w21,w0],[5,4,2,16,8,9,1,21,3,13,50,38,6,94,97,156,96]),([w9,w10,w6,w1,w4,w18],[6,4,9,14,1,32,38,65,27,29,50,21,3,55,18,96,97,0]),([w25,w161,w2,w4,w0,w5],[14,6,2,25,11,1,35,3,8,18,15,16,97,101,94]),([w63,w2,w29,w0,w5,w3],[8,4,2,1,3,7,10,24,9,94,95,0]),([w7,w24,w35,w1,w0,w3],[7,4,1,2,3,12,24,8,9,22,5,100,94])]
noncomputable def stop_G5x33:=[([w1,w57,w21,w0,w3,w8],[6,2,1,16,3,9,5,20,7,35,13,94,0]),([w15,w2,w1,w57,w0,w3],[5,2,8,9,19,3,16,1,101,21,14,4,35,13,94,0]),([w11,w6,w2,w1,w19,w0],[4,8,1,2,3,39,21,9,349,23,94]),([w15,w10,w2,w133,w0,w3],[5,2,4,1,16,3,8,84,29,13,9,14,128,383,0]),([w9,w10,w29,w4,w0,w3],[6,2,4,7,1,33,10,3,27,9,29,18,15,14,28,97,94,359,0]),([w7,w2,w29,w0,w38,w3],[11,4,33,7,2,1,3,8,31,17,12,95])]
noncomputable def stop_G5x34:=[([w7,w6,w2,w1,w31,w3],[4,2,1,3,11,19,8,17,42,16,21,7,94]),([w2,w28,w30,w0,w5,w3],[3,6,2,27,7,1,10,12,94,13,98,100,95]),([w46,w1,w21,w0,w3,w8],[4,6,2,1,16,3,9,158,94,0]),([w10,w27,w1,w4,w0,w3],[4,6,2,5,14,20,1,28,9,18,15,94,112,169,0]),([w22,w7,w14,w1,w0,w3],[5,4,1,2,3,10,8,19,94,21,13]),([w24,w28,w4,w0,w3,w8],[3,6,7,1,2,9,23,20,94,16,13,8,15,12,14]),([w7,w2,w1,w86,w12,w3],[4,2,1,3,19,7,8,21,42,95])]
noncomputable def stop_G5x35:=[([w9,w54,w6,w1,w4,w3],[6,7,1,3,32,5,21,17,27,9,56,14,30,402,95,0]),([w7,w6,w2,w1,w119,w3],[4,2,1,3,11,5,8,17,42,16,21,7,94]),([w7,w6,w2,w1,w23,w3],[4,2,1,3,11,5,8,12,16,9,23,13,51,99]),([w7,w14,w2,w1,w23,w5],[8,3,11,2,1,4,12,5,16,28,13,23,99]),([w16,w2,w28,w0,w5,w3],[8,4,2,1,3,20,7,10,9,13,98,95]),([w7,w107,w2,w1,w0,w3],[11,4,5,2,1,3,8,12,17,9,100,94,102]),([w10,w1,w21,w0,w3,w8],[4,6,2,1,3,16,7,94,9,5,20,0]),([w7,w50,w20,w1,w0,w3],[4,1,2,3,5,7,19,8,100,21,13,17,12]),([w2,w28,w4,w0,w121,w3],[5,6,4,2,1,7,8,3,9,15,12,95,96]),([w25,w1,w4,w0,w12,w3],[6,7,4,2,1,3,11,25,8,18,15,16,68,14,97,95,94])]
noncomputable def stop_G5x36:=[([w39,w7,w6,w2,w1,w3],[2,1,3,8,12,17,11,19,10,6,9,7,33,41,96]),([w15,w2,w1,w18,w3],[5,4,2,1,9,8,3,19,34,95,11,38,14,123,206,388,0]),([w56,w6,w1,w0,w3,w8],[6,3,2,1,7,12,5,19,10,4,15,9,13,23,35,17]),([w24,w1,w141,w0,w3,w8],[3,1,2,4,16,6,9,23,5,7,94,0]),([w9,w7,w2,w1,w23,w5],[4,2,10,1,3,12,8,28,9,5,41,13,11,51,98,99])]
noncomputable def stop_G5x37:=[([w2,w1,w21,w18,w3],[96,5,38,9,6,1,2,4,3,20,157,0]),([w10,w2,w1,w19,w0],[5,21,4,9,2,1,16,39,3,19,255,94,97,153,156,0]),([w102,w6,w1,w0,w3,w8],[4,2,1,3,26,9,48,7,13,16,23,17,147]),([w7,w10,w37,w2,w0,w3],[5,1,2,3,4,29,10,8,6,9,13,12,28,98,212]),([w9,w10,w1,w4,w18,w3],[6,4,2,5,1,36,3,27,9,29,7,38,18,32,14,28,96,0]),([w2,w1,w4,w23,w121,w3],[5,4,6,10,9,36,2,1,8,3,18,12,95]),([w7,w106,w2,w1,w0,w3],[11,5,3,2,1,8,12,19,17,6,9,4,41,100,96]),([w7,w6,w62,w1,w0,w3],[4,2,1,3,11,5,6,12,17,16,26,9,7]),([w25,w167,w1,w4,w0,w3],[6,3,1,14,25,2,5,11,8,16,18,4,15,96,130]),([w16,w2,w1,w31,w5,w3],[8,4,2,1,3,20,7,10,34,17,95,98])]
noncomputable def stop_G5x38:=[([w15,w10,w37,w2,w0,w3],[5,2,1,4,3,8,84,16,29,13,9,14,128,378,0]),([w9,w10,w6,w26,w4,w0],[6,1,9,3,14,17,50,2,41,27,7,21,55,30,15,96,94,97]),([w155,w6,w1,w0,w3,w8],[6,3,2,1,7,12,20,10,4,15,9,13,23,35,33,17,102]),([w6,w1,w138,w0,w3,w8],[4,1,2,3,6,7,12,16,13,126,18,48,9]),([w7,w6,w2,w28,w0,w3],[4,2,1,3,11,5,8,12,17,16,6,9,7]),([w40,w7,w6,w2,w1,w3],[1,2,3,11,5,8,17,10,12,6,9,7,19,41,95]),([w2,w1,w30,w23,w5,w3],[3,27,1,10,12,6,2,4,98,49,99,100,95]),([w63,w2,w1,w0,w38,w3],[8,4,2,1,3,7,10,24,31,28,9,94,130,107]),([w22,w7,w2,w1,w86,w3],[4,8,17,13,2,1,3,29,94,19,10,21,98])]
noncomputable def stop_G5x39:=[([w6,w1,w19,w0,w8],[4,2,1,3,16,9,6,5,19,353,23,17,107,153,0]),([w15,w6,w1,w0,w3,w8],[4,2,1,3,26,48,13,7,16,9,23,17,147,256]),([w9,w7,w20,w1,w0,w3],[4,1,2,3,5,19,7,16,6,21,28,107,179]),([w24,w1,w4,w23,w3,w8],[4,6,11,2,1,3,9,23,20,16,13,18,8,12,99]),([w16,w2,w1,w23,w5,w3],[8,4,2,1,3,20,36,10,9,13,98,95]),([w16,w2,w1,w0,w187,w3],[8,4,2,1,3,20,7,10,9,13,95,98]),([w2,w1,w138,w0,w52,w3],[4,8,2,1,3,7,10,21,12,96,94,119,130]),([w25,w32,w2,w4,w0,w5],[14,9,6,3,2,25,1,11,8,18,15,16,103,94,97])]
noncomputable def stop_D5:=(BN (BN (BN (BN (BN (BL stop_G5x0) (BN (BL stop_G5x1) (BL stop_G5x2))) (BN (BL stop_G5x3) (BL stop_G5x4))) (BN (BN (BL stop_G5x5) (BL stop_G5x6)) (BN (BL stop_G5x7) (BL stop_G5x8)))) (BN (BN (BN (BL stop_G5x9) (BN (BL stop_G5x10) (BL stop_G5x11))) (BN (BN (BL stop_G5x12) (BL stop_G5x13)) (BN (BL stop_G5x14) (BL stop_G5x15)))) (BN (BL stop_G5x16) (BL stop_G5x17)))) (BN (BN (BN (BN (BL stop_G5x18) (BL stop_G5x19)) (BN (BL stop_G5x20) (BL stop_G5x21))) (BN (BN (BL stop_G5x22) (BN (BL stop_G5x23) (BL stop_G5x24))) (BN (BN (BL stop_G5x25) (BL stop_G5x26)) (BN (BL stop_G5x27) (BL stop_G5x28))))) (BN (BN (BN (BL stop_G5x29) (BL stop_G5x30)) (BN (BN (BL stop_G5x31) (BL stop_G5x32)) (BL stop_G5x33))) (BN (BN (BL stop_G5x34) (BL stop_G5x35)) (BN (BN (BL stop_G5x36) (BL stop_G5x37)) (BN (BL stop_G5x38) (BL stop_G5x39)))))))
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
set_option maxHeartbeats 0 in theorem stop_C5x25 : K true stop_T stop_t 4 stop_D4 stop_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x26 : K true stop_T stop_t 4 stop_D4 stop_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x27 : K true stop_T stop_t 4 stop_D4 stop_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x28 : K true stop_T stop_t 4 stop_D4 stop_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x29 : K true stop_T stop_t 4 stop_D4 stop_G5x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x30 : K true stop_T stop_t 4 stop_D4 stop_G5x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x31 : K true stop_T stop_t 4 stop_D4 stop_G5x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x32 : K true stop_T stop_t 4 stop_D4 stop_G5x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x33 : K true stop_T stop_t 4 stop_D4 stop_G5x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x34 : K true stop_T stop_t 4 stop_D4 stop_G5x34 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x35 : K true stop_T stop_t 4 stop_D4 stop_G5x35 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x36 : K true stop_T stop_t 4 stop_D4 stop_G5x36 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x37 : K true stop_T stop_t 4 stop_D4 stop_G5x37 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x38 : K true stop_T stop_t 4 stop_D4 stop_G5x38 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x39 : K true stop_T stop_t 4 stop_D4 stop_G5x39 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LN (LL stop_B stop_W stop_I4 stop_C5x1) (LL stop_B stop_W stop_I4 stop_C5x2))) (LN (LL stop_B stop_W stop_I4 stop_C5x3) (LL stop_B stop_W stop_I4 stop_C5x4))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x5) (LL stop_B stop_W stop_I4 stop_C5x6)) (LN (LL stop_B stop_W stop_I4 stop_C5x7) (LL stop_B stop_W stop_I4 stop_C5x8)))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x9) (LN (LL stop_B stop_W stop_I4 stop_C5x10) (LL stop_B stop_W stop_I4 stop_C5x11))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x12) (LL stop_B stop_W stop_I4 stop_C5x13)) (LN (LL stop_B stop_W stop_I4 stop_C5x14) (LL stop_B stop_W stop_I4 stop_C5x15)))) (LN (LL stop_B stop_W stop_I4 stop_C5x16) (LL stop_B stop_W stop_I4 stop_C5x17)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x18) (LL stop_B stop_W stop_I4 stop_C5x19)) (LN (LL stop_B stop_W stop_I4 stop_C5x20) (LL stop_B stop_W stop_I4 stop_C5x21))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x22) (LN (LL stop_B stop_W stop_I4 stop_C5x23) (LL stop_B stop_W stop_I4 stop_C5x24))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x25) (LL stop_B stop_W stop_I4 stop_C5x26)) (LN (LL stop_B stop_W stop_I4 stop_C5x27) (LL stop_B stop_W stop_I4 stop_C5x28))))) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_C5x29) (LL stop_B stop_W stop_I4 stop_C5x30)) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x31) (LL stop_B stop_W stop_I4 stop_C5x32)) (LL stop_B stop_W stop_I4 stop_C5x33))) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x34) (LL stop_B stop_W stop_I4 stop_C5x35)) (LN (LN (LL stop_B stop_W stop_I4 stop_C5x36) (LL stop_B stop_W stop_I4 stop_C5x37)) (LN (LL stop_B stop_W stop_I4 stop_C5x38) (LL stop_B stop_W stop_I4 stop_C5x39)))))))
noncomputable def stop_G6x0:=[([w7,w2,w1,w33,w0,w12,w3],[2,1,8,10,13,6,3,19,7,11,21,33,5,4,17,12,95,138,0]),([w7,w49,w2,w1,w0,w12,w3],[2,1,8,11,17,13,10,19,4,7,95,21,5,3,67,12]),([w9,w10,w2,w1,w4,w0,w3],[3,8,1,10,2,4,94,11,5,9,29,14,18,15,166,148,122,0]),([w9,w11,w1,w30,w0,w5,w3],[4,2,11,6,7,1,27,47,3,22,14,94,5,12,36,18,15,16,28,0]),([w22,w2,w111,w4,w0,w3],[99,8,13,1,3,32,319,4,154,10,29,22,30,97,101,186,0])]
noncomputable def stop_G6x1:=[([w43,w6,w2,w1,w4,w0,w3],[6,3,1,2,10,19,21,96,11,5,4,7,33,27,266,146,110,135,0]),([w39,w2,w1,w4,w12,w3],[96,7,8,13,1,32,20,10,21,11,283,6,9,251,165,0]),([w2,w1,w116,w4,w0,w3],[96,5,6,21,4,2,13,30,1,7,20,268,94,9,100,254,0]),([w43,w7,w2,w1,w0,w5,w3],[7,3,19,1,2,10,108,6,4,31,33,182,176,185,0]),([w22,w2,w1,w33,w4,w0,w3],[8,2,21,13,3,6,1,96,10,22,94,289,183,0]),([w147,w2,w1,w4,w0,w3],[96,21,7,8,3,20,1,32,13,154,300,101,94,100,130,0]),([w2,w1,w4,w0,w12,w3,w87],[3,19,6,2,1,4,7,95,27,16,11,13,408,163]),([w122,w6,w2,w1,w21,w0,w3],[4,2,1,3,5,21,16,8,97,9,22,11,6,89,135,96,94,190,0]),([w9,w10,w1,w4,w0,w3],[4,6,2,5,20,10,28,7,1,14,200,26,166,3,94,9,29,15,149,0]),([w7,w50,w6,w1,w0,w3],[7,3,1,2,5,12,4,10,26,19,17,48,412,30,37,110,8,21,54,119,102,116,0]),([w9,w11,w1,w4,w31,w5,w3],[4,6,11,2,7,1,53,3,23,22,14,94,27,5,34,36,18,15,16,28,0]),([w7,w2,w1,w0,w38,w3],[5,4,2,1,11,7,3,8,24,44,13,10,243,40,126,96,129,170]),([w22,w7,w2,w1,w0,w3],[4,2,1,11,22,8,17,13,3,10,7,305,94,5,21,102,96,195,129,98,0])]
noncomputable def stop_G6x2:=[([w20,w2,w1,w21,w0,w3],[96,5,13,6,3,1,2,21,20,94,22,11,9,97,211,113,129,0]),([w6,w2,w1,w19,w0,w3],[4,2,1,3,16,5,21,259,190,19,39,22,94,9,153,97,95,110,0]),([w22,w20,w1,w4,w0,w3],[96,5,13,6,3,1,21,22,195,2,94,27,14,97,107,111,0]),([w20,w2,w1,w74,w0,w3],[96,13,3,94,1,129,2,22,12,20,97,0]),([w99,w10,w2,w1,w4,w0,w3],[6,4,2,5,11,72,1,96,23,9,16,27,78,94,97,148,113,122,0]),([w6,w2,w1,w4,w18,w3],[118,12,4,38,1,32,8,3,29,5,6,95,96,122,0]),([w41,w6,w1,w4,w0,w3,w8],[26,2,1,7,10,6,43,4,9,5,20,3,25,23,73,15,142]),([w2,w29,w4,w0,w5,w3,w8],[3,8,1,10,2,4,7,9,94,33,18,15,11,12,98,95,0]),([w2,w1,w30,w0,w38,w3],[99,3,2,13,1,11,6,27,7,30,10,4,31,24,32,22,126,96,139]),([w40,w2,w1,w4,w12,w3],[121,7,17,1,32,20,3,6,10,307,95,52,8,0]),([w22,w2,w1,w72,w4,w0,w3],[8,2,21,7,1,13,6,96,154,11,94])]
noncomputable def stop_G6x3:=[([w6,w2,w1,w48,w4,w0,w3],[4,6,2,1,3,10,5,21,8,96,7,11,25,202,131,146,0]),([w43,w2,w1,w178,w0,w5,w3],[7,3,19,1,2,10,6,31,108,90,33,176,109,0]),([w2,w1,w4,w31,w38,w3],[96,7,6,31,10,3,20,2,1,4,24,99,296,95,0]),([w9,w11,w1,w4,w23,w5,w3],[4,6,10,2,5,1,23,36,3,8,14,27,9,57,18,11,28,45,99,0]),([w7,w20,w2,w1,w0,w12,w3],[4,2,1,3,8,44,5,21,7,10,13,17,40,102,163,159,0]),([w22,w2,w72,w4,w0,w3],[99,8,13,1,3,2,21,220,11,7,6,4,154,15,95,96,0])]
noncomputable def stop_G6x4:=[([w7,w2,w1,w253,w0,w5,w3],[19,3,7,1,2,11,10,30,12,31,33,41,13,176,109]),([w64,w6,w1,w4,w0,w3,w8],[1,6,2,34,4,12,7,5,20,10,3,75,23,18,15,94,116,0]),([w9,w24,w1,w4,w0,w3],[99,126,32,30,1,20,24,4,10,6,31,97,9,7,26,161,0]),([w9,w11,w24,w1,w4,w0,w3],[4,8,2,11,5,1,23,3,6,14,27,9,7,99,16,18,15,28,0]),([w7,w105,w2,w1,w0,w12,w3],[4,2,1,3,44,8,5,21,7,10,66,13,17,12,172,177,138,0]),([w7,w2,w1,w0,w12,w144,w3],[5,2,7,1,8,3,13,17,95,21,62,4,10,12,98,138,0]),([w6,w2,w1,w137,w4,w0,w3],[1,6,11,5,34,2,95,94,71,97,27,42,122,105,135,110,0]),([w10,w20,w2,w1,w4,w0],[97,3,1,94,13,156,96,5,6,14,12,27,2,0]),([w10,w14,w2,w1,w4,w0,w3],[3,8,1,2,10,4,94,11,29,5,18,15,111,248,0]),([w9,w7,w6,w1,w0,w3],[7,4,2,1,3,5,6,17,19,10,414,26,116,139,21,28,119,222,0]),([w25,w2,w1,w4,w0,w5,w3],[3,8,1,10,94,2,144,4,5,14,18,15,101,162,104,100,132,0]),([w9,w11,w28,w4,w0,w5,w3],[6,2,10,3,5,1,23,8,14,36,11,28,27,9,22,7,24,15,45,0])]
noncomputable def stop_G6x5:=[([w7,w2,w1,w48,w0,w5,w3],[5,4,2,1,7,3,10,8,6,108,31,0]),([w2,w1,w115,w4,w0,w12,w3],[5,4,6,2,7,1,95,8,10,13,3,11,138,405]),([w54,w6,w2,w1,w4,w3],[96,9,3,1,32,8,5,11,21,6,12,432,62,95,97,0]),([w10,w6,w2,w1,w21,w0,w3],[3,1,2,5,6,9,94,113,16,97,96,49,116,0]),([w148,w2,w1,w4,w0,w3,w8],[4,8,1,2,10,3,7,13,11,29,9,6,25,111,18,15,271,107,0]),([w7,w2,w1,w0,w12,w98,w3],[4,2,1,3,8,7,17,13,11,94,16,21,5,12,170,0]),([w7,w158,w2,w1,w0,w12,w3],[5,2,1,44,22,8,4,21,3,10,33,71,17,13,12,95,317,98]),([w22,w11,w1,w4,w0,w12,w3],[8,4,2,44,13,7,1,5,3,19,94,10,18,15,126,97,96,0]),([w2,w1,w4,w183,w12,w3],[97,36,2,20,1,123,10,95,6,21,13,94,0])]
noncomputable def stop_G6x6:=[([w7,w14,w1,w0,w5,w3,w8],[3,1,2,4,11,8,106,12,25,5,232,0]),([w7,w2,w29,w0,w5,w3],[108,33,7,3,2,1,4,10,8,24,12,98,11,94,0]),([w2,w1,w30,w0,w5,w3,w42],[22,6,2,10,27,1,3,12,47,11,98,41,4,17,31,99,301,100,124,0]),([w6,w14,w1,w4,w0,w3,w8],[3,1,8,2,4,10,106,23,9,18,15,25,20,94,0]),([w9,w6,w1,w4,w0,w3,w8],[3,1,6,7,2,4,16,18,15,239,114,107,94,136,105,111,0]),([w6,w2,w29,w4,w0,w3],[118,99,3,12,10,1,20,6,2,95,97,0]),([w16,w2,w1,w0,w5,w3,w42],[8,22,1,10,2,20,3,9,47,11,98,35,4,17,37,100,230,160,120,0]),([w7,w2,w1,w0,w12,w3,w8],[3,1,2,4,7,8,11,16,25,13,5,12,233,94,107,139,0]),([w9,w11,w47,w4,w0,w5,w3],[6,2,11,4,7,1,47,53,3,22,14,33,94,35,36,18,15,16,28,0])]
noncomputable def stop_G6x7:=[([w99,w6,w1,w4,w0,w3,w8],[3,1,6,2,4,7,25,9,16,72,111,18,15,373,20,107,136,105,0]),([w16,w14,w1,w0,w5,w3,w8],[3,1,2,4,11,8,106,25,9,20,24,0]),([w14,w1,w4,w0,w52,w3,w8],[3,8,1,2,4,10,106,9,18,15,25,20,94,0]),([w16,w2,w1,w0,w12,w3,w8],[3,1,2,4,8,7,11,13,16,25,20,9,17,107,94,0]),([w11,w2,w29,w4,w0,w5,w3],[6,1,10,4,2,3,8,9,99,7,95,33,23,18,15,11,12,137])]
noncomputable def stop_G6x8:=[([w64,w10,w2,w1,w4,w0,w3],[1,6,34,5,2,12,96,10,87,3,7,97,27,94,113,98,0]),([w9,w6,w1,w4,w0,w3,w53],[3,1,6,2,5,4,7,114,27,16,18,15,96,94,263,111,0]),([w6,w2,w114,w4,w0,w3],[118,94,1,12,6,10,2,20,97,95,0]),([w10,w2,w1,w26,w4,w0,w3],[5,6,2,9,1,11,96,148,27,14,4,12,95,113,0]),([w10,w37,w6,w2,w4,w0,w3],[6,2,5,3,1,9,97,10,94,30,27,15,12,188,171,95,136,167,0]),([w20,w1,w4,w0,w12,w3,w8],[3,1,6,2,4,44,22,7,10,18,15,13,20,80,107,205,161,0]),([w2,w47,w4,w0,w38,w3],[97,22,1,32,5,30,4,8,10,31,13,11,94,35,297,186,0]),([w11,w2,w1,w4,w23,w12,w3],[8,4,10,2,1,6,3,5,13,123,36,45,18,121,99,95,0])]
noncomputable def stop_G6x9:=[([w6,w2,w26,w4,w0,w3],[118,17,3,2,9,8,1,5,96,6,94,11,30,95,128,0]),([w130,w2,w1,w4,w0,w3],[118,99,12,5,2,6,1,95,97,27,104,100,122,0]),([w25,w1,w4,w0,w5,w3,w8],[4,10,6,2,1,7,3,25,22,162,36,9,18,15,80,94,144,0]),([w9,w40,w2,w1,w4,w5,w3],[6,1,3,10,7,24,22,11,5,98,9,4,15,99,14,18,74,60,40,175,103,96,95,0]),([w156,w10,w2,w1,w4,w0,w3],[6,2,5,4,11,9,96,62,27,14,1,3,12,97,115,128,122,95,0]),([w15,w10,w6,w2,w1,w0,w3],[4,2,5,1,3,8,9,16,17,23,79,96,102,94,164,260,0]),([w11,w25,w1,w4,w0,w5,w3],[4,8,2,10,5,14,6,23,1,3,9,18,15,11,28,45,94,201,144,0]),([w11,w2,w28,w4,w0,w12,w3],[8,2,10,1,6,3,5,13,11,7,17,19,45,15,9,95,97,331,96,94,247,0]),([w7,w2,w1,w0,w97,w3],[108,5,8,4,7,2,1,3,11,24,12,98,94,102,0])]
noncomputable def stop_G6x10:=[([w41,w10,w2,w1,w4,w0,w3],[6,2,5,1,10,96,9,3,27,14,4,73,12,97,95,98,0]),([w7,w6,w2,w1,w0,w3,w42],[2,1,11,5,3,8,17,19,10,12,6,9,7,41,4,418,96,127,0]),([w105,w1,w4,w0,w12,w3,w8],[4,6,2,1,3,7,22,36,106,18,15,16,11,13,20,9,278,111]),([w9,w39,w2,w1,w4,w5,w3],[3,6,1,10,2,7,31,8,11,24,19,96,9,56,14,18,38,178,180,184,165,0]),([w10,w2,w1,w57,w4,w0,w3],[5,6,2,11,9,3,96,97,27,14,1,12,95,94,122,0]),([w7,w10,w6,w2,w1,w0,w3],[4,2,1,3,8,5,12,113,10,17,23,78,102,94,116,173,127,0]),([w7,w14,w35,w1,w0,w5,w3],[3,1,2,4,11,106,8,24,22,12,5,94,0]),([w9,w7,w11,w1,w0,w5,w3],[4,1,11,2,3,7,5,23,22,8,16,14,36,24,51,28,191,0])]
noncomputable def stop_G6x11:=[([w7,w20,w2,w1,w0,w3],[4,2,1,3,5,8,10,17,13,19,377,129,94,7,12,96,98,170,113,0]),([w9,w16,w2,w1,w0,w5,w3],[4,2,10,8,1,3,24,7,182,20,11,31,28,40,194,160,120,94,0]),([w9,w7,w2,w1,w31,w5,w3],[4,10,1,2,3,7,8,24,19,42,11,31,28,40,108,181,127,94,0]),([w9,w11,w32,w4,w0,w5,w3],[6,2,10,4,5,1,23,57,3,22,14,27,9,7,31,18,15,11,28,45,0]),([w7,w11,w50,w1,w0,w5,w3],[4,1,11,2,7,3,5,10,57,19,12,8,14,22,24,28,13,100,0]),([w11,w1,w4,w0,w12,w98,w3],[8,4,2,7,1,3,6,13,94,18,15,16,11,9,97,96,344,111])]
noncomputable def stop_G6x12:=[([w10,w6,w1,w4,w0,w3,w8],[4,6,2,1,3,9,7,94,149,72,23,18,15,12,20,136,105,0]),([w7,w238,w6,w2,w1,w0,w3],[4,2,54,30,17,12,8,11,16,21,7,94,96,420,168]),([w7,w50,w6,w2,w1,w0,w3],[4,1,2,3,11,12,17,30,54,100,8,48,21,5,7,94,0]),([w14,w2,w1,w4,w23,w5,w3],[8,1,10,4,2,3,6,38,5,36,9,23,65,18,11,99,96,95,0]),([w25,w1,w4,w0,w5,w3],[4,8,2,10,5,14,25,26,1,30,201,11,32,144,101,162,94,0]),([w9,w2,w1,w4,w23,w5,w3],[3,8,1,10,2,4,36,38,6,5,98,9,14,18,11,103,99,133,96,95,0]),([w2,w28,w4,w0,w12,w3],[96,5,8,13,10,3,2,1,7,247,6,17,94,95,0]),([w11,w2,w1,w4,w0,w97,w3],[6,10,4,2,1,3,8,9,5,94,7,95,23,18,15,11,12,97]),([w68,w2,w1,w4,w0,w12,w3],[6,3,2,1,10,13,17,8,95,5,39,94,221,98,0]),([w2,w176,w4,w0,w12,w3],[97,20,7,2,1,21,13,95,10,6,321,94,0])]
noncomputable def stop_G6x13:=[([w7,w6,w14,w2,w1,w0,w3],[3,1,2,4,11,8,17,5,94,16,21,23,12,25,102,129,119,0]),([w6,w2,w71,w1,w0,w3],[4,2,1,17,3,9,5,8,29,11,19,117,419,37,110,95,0]),([w11,w1,w4,w0,w12,w3,w8],[4,6,2,1,3,7,22,10,334,36,18,15,13,20,9,94,107,111]),([w46,w6,w1,w4,w0,w3,w8],[4,6,2,9,25,1,3,158,18,15,136,105,94,0]),([w9,w56,w2,w1,w0,w5,w3],[3,2,8,11,1,59,24,22,98,5,9,15,16,31,7,14,40,141,244,96,95,0]),([w11,w81,w1,w4,w0,w5,w3],[4,11,26,2,5,9,22,10,1,28,19,7,98,94,27,6,15]),([w7,w11,w2,w1,w0,w12,w3],[3,1,2,4,8,11,5,94,16,7,17,13,51,12,102,267,177,138,129,0]),([w2,w62,w1,w4,w0,w12,w3],[4,6,2,1,3,10,13,26,22,96,8,25,39,124,95,97]),([w7,w2,w35,w1,w0,w12,w3],[3,1,2,4,11,7,17,13,8,82,5,12,94,100,107,102,139,0])]
noncomputable def stop_G6x14:=[([w20,w1,w4,w0,w3,w8],[4,1,26,2,3,107,10,13,20,370,7,6,43,94,9,15,97,149,0]),([w99,w7,w6,w2,w1,w0,w3],[4,2,1,3,8,17,11,5,16,21,7,78,25,168,172,173,127,94,0]),([w10,w2,w26,w4,w0,w3],[5,6,2,3,9,11,1,4,128,96,8,34,95,148,207,14,30,15,12,155,0]),([w9,w6,w1,w4,w31,w3],[99,3,7,1,6,32,21,17,53,20,10,30,26,4,34,14,95,140,369,0]),([w16,w14,w2,w1,w0,w5,w3],[8,3,1,2,4,11,24,20,94,16,31,7,9,47,25,40,120,0]),([w14,w62,w1,w4,w0,w5,w3],[4,8,2,1,3,10,5,25,6,40,7,9,20,23,18,15,11,60,96,95]),([w2,w1,w4,w0,w38,w3,w8],[3,8,1,10,2,4,7,13,94,5,18,15,391,9,107,124,0]),([w2,w1,w30,w0,w12,w3],[99,3,2,27,7,21,17,1,6,30,11,10,4,32,22,12,102,95,124]),([w9,w68,w1,w4,w0,w5,w3],[6,2,3,10,7,1,5,28,24,47,11,19,9,8,18,15,55,101,94]),([w22,w7,w2,w1,w0,w12,w3],[4,2,1,3,8,44,13,17,5,10,21,7,66,40,177,138,0]),([w2,w1,w74,w0,w12,w3],[96,22,21,99,16,5,3,163,2,1,106,97,129]),([w22,w2,w1,w4,w0,w144,w3],[8,2,21,96,13,99,97,1,0])]
noncomputable def stop_G6x15:=[([w9,w6,w1,w21,w0,w3],[3,1,94,2,6,5,21,4,16,17,352,26,96,250,9,7,55,116,119,0]),([w20,w2,w1,w4,w0,w3,w8],[3,1,8,2,4,13,94,7,16,11,9,5,18,15,107,0]),([w9,w6,w1,w30,w0,w3],[3,7,1,32,6,21,27,94,17,64,10,30,367,26,4,119,12,14,124,0]),([w194,w14,w2,w1,w4,w5,w3],[1,8,2,10,3,6,31,5,23,24,11,7,9,25,18,38,96,103,95]),([w40,w14,w2,w1,w4,w5,w3],[1,3,6,10,5,24,8,23,11,99,4,15,7,9,43,18,74,60,40,96,103,95]),([w16,w2,w1,w0,w12,w3],[20,8,4,2,1,3,7,11,13,44,17,10,423,22,163,9,102,120,95,0]),([w22,w2,w1,w4,w0,w3,w8],[3,8,1,2,4,11,13,94,29,18,15,111,281,107,0]),([w2,w1,w4,w31,w12,w3],[99,95,7,3,20,6,10,21,17,303,2,1,4,0]),([w22,w11,w1,w4,w0,w3],[8,4,2,5,13,26,14,7,19,1,22,10,30,345,32,94,36,126,0]),([w2,w72,w4,w0,w12,w3],[99,95,7,44,20,30,4,13,2,1,220,0])]
noncomputable def stop_G6x16:=[([w2,w1,w4,w0,w96,w3],[95,5,6,31,94,30,7,1,32,13,20,4,258,100,0]),([w9,w11,w6,w1,w4,w0,w3],[4,8,2,11,5,1,3,19,6,51,27,9,7,16,14,18,15,68,99,115,142,0]),([w14,w2,w28,w4,w0,w5,w3],[3,8,2,1,10,6,24,5,23,11,7,9,94,43,15,83,40,96,95]),([w56,w14,w2,w1,w0,w5,w3],[6,3,2,11,59,1,19,24,5,15,16,31,7,9,23,25,40,100,98,96,95]),([w9,w2,w28,w4,w0,w5,w3],[6,2,3,10,1,7,24,8,11,5,98,9,14,15,83,40,94,134,193,96,95,0]),([w2,w1,w4,w23,w12,w3],[121,36,1,32,20,123,10,95,8,13,99,0]),([w20,w1,w4,w0,w98,w3],[96,5,21,6,3,1,13,2,106,94,16,66,9,27,161,97,0]),([w39,w14,w2,w1,w4,w5,w3],[1,3,8,2,10,6,31,19,11,24,7,9,33,23,43,18,38,96,180,165]),([w11,w20,w2,w1,w4,w0,w3],[6,3,1,2,4,8,13,94,111,16,11,18,15,97,96,107,267]),([w20,w2,w1,w4,w0,w3,w53],[3,1,6,2,5,13,94,96,106,7,16,9,27,97,0]),([w9,w7,w6,w2,w1,w0,w3],[4,2,1,3,10,8,17,5,11,21,7,51,116,94,102,129,173,127,0]),([w56,w2,w1,w0,w12,w3],[96,5,8,13,7,30,32,1,92,59,10,3,94,95,98,102,0])]
noncomputable def stop_G6x17:=[([w6,w1,w57,w4,w0,w3,w8],[6,1,2,25,9,5,20,26,7,56,3,10,23,15,94,105,0]),([w7,w41,w6,w2,w1,w0,w3],[2,1,11,5,8,10,17,4,12,95,6,9,3,37,7,33,69,0]),([w7,w233,w2,w1,w0,w5,w3],[4,2,1,3,10,58,24,12,11,5,94,22,98]),([w10,w2,w1,w4,w18,w3],[5,4,6,1,32,9,29,3,123,96,8,34,122,14,18,12,95,0]),([w6,w1,w4,w0,w3,w8,w42],[1,6,10,2,3,5,20,43,7,9,23,18,35,4,15,17,25,116,105,0]),([w81,w6,w1,w4,w0,w3],[118,99,10,12,4,2,20,6,142,59,105,95,0]),([w7,w131,w2,w1,w0,w5,w3],[4,2,1,3,10,8,24,12,5,94,49,98,95,102,0]),([w7,w81,w2,w1,w0,w5,w3],[4,2,10,1,58,24,6,12,11,22,98,3,69,127,0])]
noncomputable def stop_G6x18:=[([w7,w6,w2,w1,w136,w0,w3],[2,1,11,5,10,12,37,19,58,54,26,81,3,9,7,17,4,97]),([w2,w29,w30,w0,w5,w3],[99,3,12,2,1,31,27,7,6,11,10,98,4,22,32,100,287]),([w2,w1,w29,w30,w0,w5,w3],[27,6,22,2,1,11,31,12,10,98,94]),([w22,w11,w2,w1,w4,w0,w3],[4,8,2,13,6,1,11,3,29,99,5,7,18,15,154,126,0]),([w7,w64,w6,w2,w1,w0,w3],[2,1,8,12,4,17,42,11,5,9,10,3,7,71,33,94,110,95,424,0]),([w9,w10,w6,w1,w4,w0],[4,6,2,9,14,21,94,17,28,1,200,26,12,166,25,97,7,38,15,96,0]),([w2,w1,w4,w0,w97,w3,w8],[3,8,1,10,2,4,7,9,94,5,18,15,11,12,98,95,0]),([w16,w41,w2,w1,w0,w5,w3],[6,7,2,1,11,22,10,9,20,4,98,3,37,73,17]),([w9,w7,w2,w47,w0,w5,w3],[2,10,1,3,4,7,8,24,5,236,41,31,28,98,181,299,94,0]),([w11,w2,w1,w4,w0,w38,w3],[8,10,4,2,1,3,6,13,5,126,7,97,18,15,96,94])]
noncomputable def stop_G6x19:=[([w9,w6,w1,w33,w4,w0,w3],[6,1,10,3,21,19,17,2,7,8,5,27,9,22,14,4,18,15,150,131,178,146,0]),([w7,w6,w2,w1,w57,w0,w3],[1,2,8,17,5,37,19,11,3,95,9,7,62,10,12,4,94,127,0]),([w9,w6,w47,w4,w0,w3],[10,1,6,32,3,21,94,17,64,53,7,30,364,4,142,35,14,186,95,136,225,0]),([w10,w2,w1,w4,w0,w3,w42],[5,6,2,3,10,9,96,27,14,1,35,4,12,97,95,98,113,122,0]),([w131,w1,w4,w0,w5,w3,w8],[3,8,1,10,2,4,7,9,47,94,19,18,15,11,12,98,0]),([w41,w2,w1,w30,w0,w5,w3],[22,6,27,1,2,10,11,12,98,3,31,4,69,17]),([w11,w32,w2,w4,w0,w12,w3],[8,2,4,1,3,10,6,5,13,22,21,18,45,15,11,97,188,95,121,327,0])]
noncomputable def stop_G6x20:=[([w7,w6,w2,w71,w1,w0,w3],[3,1,2,4,17,12,110,117,11,94,0]),([w7,w6,w35,w1,w0,w3],[3,1,2,4,7,17,8,12,5,10,19,422,58,37,117,22,119,110,421,164,0]),([w7,w6,w2,w35,w1,w0,w3],[3,1,2,4,12,17,8,11,82,9,7,164,100,94,0]),([w14,w1,w4,w0,w12,w3,w8],[3,8,1,2,4,7,10,106,13,18,15,25,20,94,205,0]),([w2,w1,w138,w0,w5,w3,w8],[4,2,10,1,3,8,7,12,126,25,18,63,11,9,13,94,0]),([w16,w2,w1,w0,w52,w3,w8],[3,1,2,4,8,11,12,7,106,25,20,17,120,94]),([w9,w63,w2,w1,w0,w5,w3],[4,2,10,1,3,8,7,24,106,11,31,28,40,284,94,0]),([w32,w24,w2,w4,w0,w3],[97,9,20,2,10,3,6,1,336,31,94,18,22,8,12,187,148,121,0]),([w7,w2,w170,w1,w0,w3],[5,11,4,2,1,7,3,8,17,117,311,37,10,94,96])]
noncomputable def stop_G6x21:=[([w11,w6,w2,w1,w21,w0,w3],[3,1,2,4,8,6,9,94,49,11,350,97,96,0]),([w16,w11,w1,w0,w5,w3,w8],[3,1,11,2,4,8,7,12,22,16,9,5,36,25,13,20,47,28,100,0]),([w40,w2,w1,w4,w5,w3,w8],[1,3,6,2,10,7,9,22,11,15,43,5,18,35,12,52,24,98,103,96,95,0]),([w16,w126,w2,w1,w0,w5,w3],[6,7,2,1,11,9,37,22,10,20,101,3]),([w9,w11,w29,w4,w0,w5,w3],[6,2,11,4,7,1,33,3,22,14,5,94,27,23,9,36,18,15,16,28,291,0]),([w9,w7,w2,w1,w0,w38,w3],[4,2,1,3,11,7,8,24,5,13,16,31,28,40,243,102,94,0])]
noncomputable def stop_G6x22:=[([w39,w2,w1,w4,w5,w3,w8],[1,8,2,3,10,7,9,6,11,56,43,19,18,35,12,13,31,96,180,184,165,0]),([w11,w28,w4,w0,w5,w3,w8],[8,2,10,4,1,3,6,36,9,5,22,7,43,15,11,12,20,13,23,14,101,0]),([w124,w2,w1,w4,w5,w3,w8],[1,3,6,2,10,7,9,22,11,15,25,19,18,35,12,13,24,98,103,96,95,0]),([w7,w2,w1,w0,w52,w3,w8],[3,1,2,4,11,7,8,12,16,9,25,5,13,17,94,116,102,0]),([w191,w11,w2,w4,w23,w5,w3],[6,10,5,9,8,3,4,23,29,35,18,36,38,14,12,13,199,97,96,95]),([w7,w2,w62,w1,w0,w5,w3],[4,2,1,3,10,6,12,24,26,8,22,98,102,0])]
noncomputable def stop_G6x23:=[([w2,w1,w48,w4,w0,w12,w3],[5,6,4,2,1,7,3,8,11,95,16,21,0]),([w11,w32,w6,w2,w4,w0,w3],[8,2,3,1,9,6,11,5,21,94,18,23,16,13,45,15,12,95,136,97,167,0]),([w11,w6,w2,w1,w4,w23,w3],[4,8,1,2,3,6,9,11,23,16,13,5,45,18,12,99,95,167,0]),([w11,w32,w14,w2,w4,w0,w5],[8,2,10,3,6,1,31,9,5,23,11,24,25,38,21,18,14,13,15,104,94]),([w11,w14,w2,w1,w4,w23,w5],[4,6,10,8,1,2,3,38,65,70,14,13,9,5,23,18,11,99,103]),([w11,w24,w1,w4,w0,w3,w8],[4,8,2,11,1,3,6,9,5,7,94,16,13,23,18,15,12,20,229,0]),([w7,w11,w1,w0,w5,w3,w8],[3,1,11,2,4,7,22,126,8,16,9,36,25,13,12,5,0]),([w7,w68,w2,w1,w0,w5,w3],[3,1,2,10,6,12,24,8,98,5,4,49,41,95,102,0])]
noncomputable def stop_G6x24:=[([w39,w7,w2,w1,w5,w3],[176,10,7,19,8,30,24,1,2,44,12,11,141,9,184,277,0]),([w105,w1,w4,w0,w52,w3,w8],[4,6,2,1,3,7,11,22,9,36,80,18,15,16,12,5,20,23,94,114]),([w7,w11,w35,w1,w0,w5,w3],[4,1,11,2,7,3,5,8,57,12,16,9,24,23,28,13,100,94,0]),([w7,w217,w2,w1,w0,w5,w3],[3,1,2,10,26,8,12,24,5,98,4,22,41,102,0]),([w43,w2,w1,w4,w0,w96,w3],[19,3,6,1,2,7,10,95,31,4,33,27,258,0]),([w43,w2,w1,w4,w0,w12,w3],[19,3,6,1,2,7,95,10,21,4,33,27,11,163,251,0]),([w7,w2,w1,w0,w52,w3],[5,4,2,1,11,7,3,8,17,44,12,10,411,37,106,96,102]),([w7,w11,w32,w2,w0,w5,w3],[1,11,2,8,3,4,6,5,12,16,9,22,28,13,212,98,181,337,197,0])]
noncomputable def stop_G6x25:=[([w11,w6,w2,w28,w4,w0,w3],[8,2,3,1,6,9,11,5,17,23,94,16,13,45,15,12,97,95,193,0]),([w11,w14,w2,w28,w4,w0,w5],[8,2,10,6,1,3,24,9,5,23,11,43,31,70,17,14,13,15,101,94]),([w40,w7,w2,w1,w5,w3],[108,5,1,2,7,30,10,6,24,8,11,12,181,98,0]),([w22,w2,w1,w4,w0,w3,w42],[8,2,10,22,17,3,1,96,6,14,41,4,39,99,95,221,195,97,0]),([w50,w2,w35,w1,w0,w5,w3],[4,11,12,2,1,24,3,8,100,18,63,16,7,44,94,0])]
noncomputable def stop_G6x26:=[([w16,w2,w1,w33,w0,w5,w3],[8,11,12,1,2,6,3,7,20,10,9,56,22,4,35,13,101,160,120,0]),([w2,w1,w4,w0,w120,w3,w87],[3,19,6,2,1,4,7,11,95,27,16,34,37,264,0]),([w16,w49,w2,w1,w0,w5,w3],[8,12,2,1,11,10,37,7,20,4,101,9,22,3,75]),([w9,w6,w1,w57,w4,w0,w3],[1,6,5,21,3,7,17,2,26,95,27,9,10,14,15,94,146,0]),([w9,w6,w1,w29,w4,w0,w3],[7,1,26,2,17,10,21,19,6,142,27,9,14,15,95,94,238]),([w11,w1,w4,w23,w5,w3,w8],[4,6,10,2,1,3,36,8,9,5,57,7,65,18,11,12,20,13,23,14,103,0]),([w16,w2,w1,w0,w52,w3],[20,8,4,2,1,11,12,3,7,117,17,279,22,10,37,96]),([w9,w11,w1,w4,w0,w12,w3],[4,6,2,7,1,3,5,19,22,11,27,36,18,15,16,68,51,14,94,161,0])]
noncomputable def stop_G6x27:=[([w24,w2,w1,w141,w0,w3],[96,9,5,3,31,1,2,196,94,97,123,0]),([w49,w6,w1,w4,w0,w3,w8],[8,1,2,7,37,9,10,26,19,3,5,23,4,67,15,20,94]),([w11,w2,w1,w4,w0,w121,w3],[4,8,2,1,6,3,9,5,10,7,23,45,18,15,12,13,415,94,0]),([w6,w2,w62,w1,w4,w0,w3],[4,2,9,6,1,3,17,26,8,95,16,98]),([w9,w11,w1,w4,w0,w5,w8],[10,4,6,2,9,7,1,3,34,22,14,25,94,12,13,5,36,18,15,11,28]),([w11,w2,w1,w4,w274,w5,w3],[6,2,4,10,1,8,3,9,5,7,96,24,23,14,18,11,12,13,103,132,95])]
noncomputable def stop_G6x28:=[([w6,w1,w21,w0,w3,w8],[4,1,2,3,9,6,16,20,25,357,116,26,94,49,97,209,0]),([w9,w10,w2,w1,w4,w0],[4,6,2,10,14,94,9,11,34,28,1,29,26,166,200,13,5,12,15,0]),([w24,w2,w1,w4,w0,w3,w8],[10,3,1,8,2,4,9,94,7,11,18,15,12,123,105,0]),([w11,w2,w1,w30,w0,w5,w3],[4,6,2,10,1,3,27,12,99,7,5,49,18,15,11,9,204,109,100,124,0]),([w9,w7,w11,w2,w1,w0,w5],[4,10,1,8,2,3,24,12,42,28,9,5,13,11,7,17,51,94,185,0]),([w24,w2,w1,w4,w23,w3],[96,123,2,8,1,5,10,12,121,6,14,95,99,0]),([w7,w24,w2,w1,w0,w3],[5,4,2,1,10,3,8,24,23,12,224,123,37,94,102,96,98,196,129,113,0])]
noncomputable def stop_G6x29:=[([w43,w2,w1,w4,w0,w5,w8],[9,3,2,10,6,1,22,31,7,11,94,4,12,19,18,15,46,101,0]),([w43,w7,w2,w1,w0,w5],[108,7,19,3,1,2,10,37,6,24,8,11,185,9,182,249,0]),([w6,w2,w1,w19,w21,w0,w3],[4,1,2,3,5,16,21,20,22,6,9,39,94,135,107,110,0]),([w20,w6,w1,w4,w0,w3,w8],[3,1,6,2,4,25,147,7,9,13,23,18,15,20,94,0]),([w9,w10,w6,w1,w4,w0,w3],[4,6,2,5,1,3,94,27,9,7,166,18,15,96,115,142,146,0]),([w9,w6,w29,w4,w0,w3],[7,1,6,32,3,17,94,21,20,238,10,30,33,26,4,9,14,142,95,362,0]),([w22,w14,w1,w4,w0,w3],[99,8,1,3,19,10,32,21,17,30,7,22,26,4,14,111,427,0]),([w20,w14,w1,w4,w0,w3,w8],[3,1,8,2,4,106,16,13,18,15,25,20,94,0]),([w16,w2,w1,w0,w5,w3,w145],[1,10,2,8,22,3,20,9,11,98,47,35,4,13,230,160,120,0]),([w2,w29,w4,w0,w38,w3],[96,7,6,31,10,4,20,30,2,1,24,99,290,95,0]),([w11,w2,w1,w4,w31,w5,w3],[6,3,10,2,1,4,8,34,99,7,95,19,23,18,15,11,42,103])]
noncomputable def stop_G6x30:=[([w7,w2,w1,w93,w0,w3],[108,5,8,4,7,11,2,1,3,24,12,9,10,94,203,135,0]),([w2,w1,w116,w48,w4,w0,w3],[5,6,4,2,1,7,3,8,95,16,11,21,0]),([w7,w2,w1,w48,w0,w5],[108,5,6,4,7,2,1,3,10,24,8,12,11,109,0]),([w49,w10,w2,w1,w4,w0,w3],[8,1,10,34,2,96,94,5,3,11,67,12]),([w10,w2,w1,w4,w0,w3,w8],[4,6,2,1,3,10,11,8,9,7,29,94,5,18,15,12,114,113,0]),([w7,w10,w2,w1,w0,w3],[5,4,2,1,10,8,3,12,19,42,6,98,113,351,159,13,28,96,129,0]),([w126,w6,w1,w4,w0,w3,w8],[26,2,1,7,9,25,10,6,19,3,23,4,67,15,20,17,97]),([w11,w62,w1,w4,w0,w5,w3],[4,5,6,10,2,22,9,1,3,98,25,20,23,18,15,11,12,13,96,94]),([w43,w11,w2,w1,w4,w0,w5],[3,6,2,10,19,12,1,31,8,11,24,4,9,7,21,33,23,18,15,94,101]),([w7,w20,w6,w2,w1,w0,w3],[4,2,1,3,8,17,5,21,10,12,23,13,25,94,102,110,139,0]),([w7,w20,w14,w2,w1,w0,w3],[3,1,2,4,8,5,94,11,16,21,13,25,17,102,0]),([w24,w2,w28,w4,w0,w3],[96,9,5,8,10,3,24,2,1,6,328,155,94,0])]
noncomputable def stop_G6x31:=[([w2,w1,w4,w0,w120,w3],[95,5,6,21,94,30,7,1,32,17,20,4,264,100,0]),([w10,w2,w1,w21,w0,w3],[5,4,6,2,1,16,9,3,96,113,209,348,55,94,97,0]),([w10,w2,w1,w4,w0,w3,w53],[5,4,6,2,1,3,11,10,9,29,94,27,23,18,15,12,149,114,0]),([w10,w14,w2,w1,w4,w0],[94,10,3,8,1,11,390,9,5,26,248,2,38,14,19,15,97,0]),([w25,w2,w1,w4,w0,w5],[99,30,2,8,26,25,14,1,144,4,32,101,104,109,100,0]),([w9,w7,w2,w29,w0,w5,w3],[2,10,1,3,4,7,8,24,33,12,11,31,28,40,108,141,292,94,0]),([w11,w2,w28,w4,w23,w5,w3],[6,10,8,4,9,5,23,2,1,3,36,70,14,11,12,13,103,193,96,95])]
noncomputable def stop_G6x32:=[([w2,w1,w93,w4,w0,w3,w8],[3,10,8,1,2,4,7,9,94,5,18,11,15,12,105,254,203,0]),([w2,w1,w48,w4,w0,w5,w8],[4,8,1,2,3,11,7,25,9,31,6,5,18,24,15,16,46,94,0]),([w7,w49,w6,w2,w1,w0,w3],[2,1,8,12,11,10,37,19,4,94,9,5,3,7,67,17,95]),([w15,w10,w2,w1,w0,w3],[5,4,2,1,8,16,9,26,3,385,19,34,196,113,63,13,14,0]),([w46,w2,w1,w4,w0,w3,w8],[4,6,2,1,10,3,9,11,8,7,29,94,25,23,18,15,12,158,0]),([w25,w2,w1,w4,w0,w5,w8],[4,6,1,10,2,9,3,8,34,25,94,76,14,18,15,11,162,144,0]),([w9,w11,w32,w2,w4,w0,w5],[10,8,2,3,9,6,1,34,31,14,11,5,12,13,24,22,38,21,18,45,15,94,0]),([w7,w11,w24,w2,w1,w0,w3],[3,1,2,4,8,11,5,12,94,16,9,24,23,13,28,102,224,0]),([w2,w132,w1,w4,w0,w3],[118,99,22,10,6,12,2,97,95,20,1,202,0])]
noncomputable def stop_G6x33:=[([w7,w212,w2,w1,w0,w5,w3],[19,3,7,4,1,2,11,37,12,8,16,34,101,179,0]),([w64,w2,w1,w21,w0,w3],[96,34,5,6,1,2,21,20,94,97,22,3,29,16,425,0]),([w11,w25,w2,w1,w4,w0,w5],[4,8,2,10,6,9,1,3,99,34,25,45,14,18,15,11,144,0]),([w11,w32,w24,w2,w4,w0,w3],[8,2,3,1,10,6,9,5,11,31,18,13,14,15,12,187,94,96,97,121,0]),([w7,w2,w1,w0,w5,w3,w87],[4,19,7,3,2,1,10,8,34,13,42,12,95,249,179,0]),([w6,w2,w1,w4,w0,w3,w285],[3,1,6,2,10,5,34,95,94,27,42,98,122,105,97,135,110]),([w11,w32,w4,w0,w5,w3,w8],[8,2,10,4,1,3,57,22,9,5,7,25,18,15,11,12,20,13,23,14,104,0]),([w123,w2,w1,w4,w12,w3],[97,7,44,1,32,20,13,95,324,8,11,99,103,0])]
noncomputable def stop_G6x34:=[([w11,w2,w1,w93,w4,w0,w3],[4,10,8,2,1,3,6,9,5,94,7,23,18,11,15,12,101,131,335,298]),([w11,w2,w1,w48,w4,w0,w5],[4,6,10,9,2,31,5,1,8,3,7,101,21,23,18,15,11,94]),([w154,w2,w1,w0,w5,w3,w87],[4,19,7,3,2,1,10,8,37,34,108,109,0]),([w6,w2,w1,w115,w4,w0,w3],[4,6,2,10,5,34,11,1,8,95,37,3,94,105]),([w11,w2,w1,w257,w4,w0,w3],[6,10,3,2,1,4,8,9,5,94,7,95,23,18,11,15,12,97]),([w6,w2,w1,w4,w0,w3,w87],[3,1,6,2,4,11,19,34,37,95,94,16,27,115,105,135,110]),([w11,w24,w2,w28,w4,w0,w3],[8,2,10,3,1,6,9,5,23,11,24,13,14,15,12,95,97,96,329,94,0])]
noncomputable def stop_G6x35:=[([w7,w2,w1,w115,w0,w5,w3],[5,4,2,7,1,10,11,8,176,37,34,3,42,127]),([w11,w24,w2,w1,w4,w23,w3],[8,3,10,1,2,6,4,9,5,23,11,13,14,18,12,99,95,121,96,0]),([w22,w41,w2,w1,w4,w0,w3],[6,1,10,22,2,96,17,8,3,14,4,85,39,95,97]),([w39,w11,w2,w1,w4,w5,w3],[2,8,3,10,1,6,9,19,11,7,96,31,33,23,14,18,35,12,13,175,180,165]),([w10,w6,w2,w26,w4,w0,w3],[6,2,5,3,1,9,96,11,23,94,27,30,12,128,95,97,207,0]),([w11,w2,w1,w4,w0,w52,w3],[8,10,4,2,1,3,6,9,5,94,7,23,18,15,11,12,97,96,114]),([w7,w2,w170,w35,w1,w0,w3],[3,1,2,4,11,17,12,8,7,110,9,94,102]),([w7,w2,w1,w136,w0,w12,w3],[5,2,7,1,10,3,13,17,54,98,81,39,4,12,95,97])]
noncomputable def stop_G6x36:=[([w10,w37,w2,w4,w0,w3],[5,6,2,3,9,10,1,29,4,171,19,215,8,97,188,30,14,15,12,148,128,0]),([w2,w47,w30,w0,w5,w3],[99,3,1,32,26,41,7,64,46,11,4,10,24,141,100,225,294]),([w11,w24,w2,w1,w141,w0,w3],[3,1,2,4,8,6,16,9,5,94,23,11,97,96,164,0]),([w7,w41,w2,w1,w0,w12,w3],[5,2,1,8,22,10,4,95,6,39,3,98,13,33,17,69,12]),([w2,w1,w57,w21,w0,w3],[96,5,8,21,1,9,2,16,3,20,97,94,0]),([w11,w6,w1,w4,w0,w3,w8],[4,8,2,1,3,11,6,9,7,94,16,13,23,18,15,12,5,20,136,105,0]),([w11,w14,w1,w4,w0,w5,w8],[4,8,2,10,1,3,43,6,5,7,25,65,76,13,9,14,18,15,11,20,23,94]),([w2,w29,w4,w0,w12,w3],[99,95,7,20,6,30,10,21,17,272,2,1,97,0]),([w11,w32,w2,w4,w23,w5,w3],[8,10,4,2,1,6,3,9,5,57,216,38,18,14,12,13,101,97,121]),([w40,w11,w2,w1,w4,w5,w3],[1,3,6,10,2,8,9,5,23,11,15,7,96,24,14,18,35,12,52,103,175,95])]
noncomputable def stop_G6x37:=[([w10,w20,w2,w1,w4,w0,w3],[6,3,1,5,2,96,94,97,27,156,107,111,0]),([w40,w6,w2,w1,w4,w3],[118,17,3,1,32,9,6,10,5,8,96,167,95,0]),([w9,w7,w14,w1,w0,w5,w3],[4,1,11,2,3,5,8,19,7,106,16,31,28,17,40,94,0]),([w9,w7,w2,w1,w0,w5,w8],[4,10,1,2,3,12,8,42,7,9,25,13,11,31,28,17,40,109,94,0]),([w56,w2,w1,w0,w5,w3,w8],[8,3,2,11,1,59,12,22,15,16,9,7,25,5,13,24,100,98,96,95,0]),([w7,w2,w28,w0,w5,w3],[108,5,8,3,7,2,1,4,10,24,6,12,98,11,0]),([w7,w11,w2,w1,w23,w5,w3],[3,11,8,2,1,4,6,5,12,16,9,36,23,28,13,108,181,127,0])]
noncomputable def stop_G6x38:=[([w6,w2,w1,w21,w0,w3,w8],[3,1,2,4,8,9,94,22,11,209,135,110,0]),([w15,w6,w2,w1,w0,w3],[4,2,1,17,5,3,8,16,9,19,110,260,37,95,11,21,22,164,168,190,113,0]),([w10,w1,w4,w0,w3,w8],[4,6,2,1,10,34,12,20,7,3,149,29,372,26,111,13,15,97,107,114,0]),([w6,w1,w4,w0,w3,w8,w145],[1,6,2,3,10,9,7,19,13,23,18,35,33,4,15,12,20,17,116,105,97,0]),([w16,w6,w2,w1,w0,w3],[4,2,1,17,3,9,11,64,10,116,20,241,37,110,7,120,95,97,0]),([w6,w62,w1,w4,w0,w3],[118,17,4,10,9,26,2,30,1,20,95,6,96,105,94,0]),([w25,w14,w1,w4,w0,w5,w3],[4,6,1,10,2,5,3,8,23,25,144,14,18,15,94,162,0]),([w2,w1,w4,w23,w5,w3,w8],[4,6,1,10,2,3,8,9,36,65,5,18,11,12,13,98,96,95,99,0]),([w2,w1,w4,w0,w187,w3,w8],[3,8,1,10,2,4,7,9,94,5,18,15,11,12,105,98,130,0]),([w9,w7,w2,w1,w0,w12,w3],[4,2,1,3,7,8,11,117,5,16,21,17,51,40,177,138,94,0]),([w11,w2,w4,w23,w280,w5,w3],[6,10,8,9,33,29,5,35,36,38,23,14,12,4,3,13,237,193,96,95]),([w56,w11,w2,w1,w0,w5,w3],[6,3,2,11,1,19,12,5,10,98,4,15,9,7,24,23,14,35,13,100,141,244,95,96]),([w2,w1,w4,w86,w12,w3],[121,7,44,99,95,20,13,2,1,218,103,0])]
noncomputable def stop_G6x39:=[([w39,w6,w2,w1,w4,w3],[96,8,9,1,32,19,10,21,340,180,6,7,12,101,184,0]),([w7,w6,w2,w1,w33,w0,w3],[1,2,8,12,3,6,17,11,10,19,9,7,33,4,41,179,96,127,0]),([w77,w6,w2,w1,w0,w3],[8,4,2,1,17,3,9,11,5,10,19,374,110,37,120,102,168,95,0]),([w9,w6,w1,w4,w0,w3,w42],[6,10,1,5,3,2,17,7,95,27,9,14,18,50,4,15,39,21,99,119,0]),([w9,w16,w2,w1,w0,w5,w8],[4,10,1,2,3,9,8,34,7,12,25,13,11,31,28,17,40,94,100,0]),([w2,w1,w4,w31,w5,w3,w8],[3,8,1,10,2,4,7,34,94,19,18,15,11,42,98,95,0]),([w7,w2,w1,w0,w12,w3,w42],[5,2,7,1,3,8,10,39,41,17,4,12,95,316,98,138,306,0])]
noncomputable def stop_G6x40:=[([w10,w2,w1,w33,w4,w0,w3],[6,1,11,9,19,3,2,96,16,33,5,27,14,4,35,12,150,104,202,266,122,0]),([w6,w1,w33,w4,w0,w3,w8],[1,6,3,2,9,19,10,7,8,22,13,23,4,18,35,33,25,15,12,20,21,131,105,0]),([w6,w2,w1,w21,w0,w3,w53],[3,1,2,5,6,9,94,22,11,113,27,97,96,116,0]),([w10,w6,w2,w1,w4,w18,w3],[4,6,5,1,32,3,9,96,29,23,27,12,157,95,167,140,0]),([w46,w1,w4,w0,w3,w8],[4,6,2,10,9,1,25,87,7,356,3,158,26,23,29,15,47,14,149,107,111,0]),([w9,w41,w6,w1,w4,w0,w3],[6,10,1,2,5,7,26,17,4,95,27,3,21,14,85,15,39,136]),([w6,w2,w28,w4,w0,w3],[118,17,3,10,9,6,2,1,5,8,96,94,155,0]),([w106,w2,w1,w4,w0,w3],[118,17,5,6,9,2,1,148,8,96,130,100,0]),([w68,w6,w2,w1,w4,w0,w3],[6,9,3,2,1,17,8,95,10,5,35,94,98]),([w56,w6,w2,w1,w0,w3],[96,5,8,12,30,32,1,59,19,9,10,17,3,94,98,102,95,0]),([w2,w1,w30,w0,w5,w3,w8],[3,8,1,10,2,4,7,12,94,27,18,15,11,9,119,124,0]),([w16,w11,w2,w1,w0,w5,w3],[8,3,1,11,2,4,12,20,94,16,9,7,24,47,28,13,194,160,120,0]),([w155,w2,w1,w0,w5,w3,w8],[8,3,2,11,1,59,12,22,15,16,9,7,25,19,13,24,100,109,96,95,0]),([w9,w11,w2,w28,w4,w0,w5],[10,8,2,3,6,9,1,34,24,14,11,5,12,13,7,31,70,17,45,15,94,0]),([w68,w107,w2,w1,w4,w0,w3],[8,9,3,2,1,17,6,10,95,5,35,94,98])]
noncomputable def stop_G6x41:=[([w9,w6,w1,w4,w0,w8],[3,1,6,32,9,7,25,21,94,17,360,10,30,26,4,34,14,239,0]),([w7,w14,w2,w1,w0,w12,w3],[3,1,2,4,8,11,5,94,16,21,7,13,25,17,40,102,129,0]),([w11,w1,w4,w0,w52,w3,w8],[4,6,2,10,1,3,7,22,9,36,94,18,15,11,12,5,20,13,23,105]),([w2,w28,w4,w0,w5,w3,w8],[3,6,2,1,10,7,9,8,11,94,43,5,15,12,13,24,98,96,95,0]),([w2,w1,w30,w31,w5,w3],[99,3,2,46,27,7,24,1,6,11,30,10,4,98,22,100,302])]
noncomputable def stop_G6x42:=[([w6,w2,w1,w140,w0,w3],[118,94,1,12,4,2,16,20,6,97,95,110,0]),([w9,w20,w1,w4,w0,w3],[3,1,6,32,94,21,20,5,17,7,10,30,380,26,4,13,14,111,107,261,0]),([w6,w2,w1,w74,w0,w3],[96,12,5,6,3,21,1,2,16,94,110,22,109,97,190,0]),([w7,w6,w1,w0,w3,w8],[4,2,1,3,10,6,25,7,12,358,26,5,19,117,119,23,159,0]),([w7,w6,w2,w1,w0,w3,w8],[3,1,2,4,11,8,12,16,9,7,13,25,94,119,159,0]),([w6,w2,w1,w30,w0,w3],[99,3,12,1,2,21,110,11,27,4,6,7,10,64,102,95,0]),([w6,w2,w1,w4,w31,w3],[118,99,10,34,3,6,2,20,1,95,4,17,0]),([w7,w14,w2,w1,w0,w5,w8],[3,1,2,4,11,8,12,25,16,31,7,13,76,5,17,40,94,0]),([w9,w25,w1,w4,w0,w5,w3],[10,4,6,2,7,14,1,22,3,5,94,36,18,15,11,28,162,201,144,0]),([w7,w11,w2,w28,w0,w5,w3],[1,11,2,8,6,4,3,5,12,16,9,7,24,23,28,13,108,141,330,0]),([w7,w2,w1,w23,w5,w3],[108,5,8,4,36,1,2,3,10,12,98,11,13,99,0])]
noncomputable def stop_G6x43:=[([w2,w1,w33,w30,w0,w5,w3],[2,12,6,10,31,1,3,27,7,11,101,94,22,210,124,0]),([w9,w6,w1,w4,w0,w53],[94,3,1,32,9,6,21,17,7,376,10,30,12,26,4,97,14,96,263,0]),([w6,w2,w1,w139,w0,w3],[96,12,5,6,3,21,11,1,2,20,94,7,102,97,100,0]),([w6,w2,w1,w4,w119,w3],[118,94,1,34,6,2,10,20,4,95,5,17,97,0]),([w16,w6,w2,w1,w0,w3,w8],[3,1,2,4,8,12,11,16,9,7,13,25,20,17,94,102,0]),([w6,w2,w1,w4,w23,w3],[96,9,5,8,3,10,1,123,38,2,4,6,12,0]),([w16,w14,w2,w1,w0,w5,w8],[3,1,2,4,11,8,9,25,16,31,7,13,76,20,17,40,94,0]),([w7,w50,w14,w1,w0,w5,w3],[4,1,11,2,3,5,7,10,19,24,8,100,31,25,12,40,0]),([w9,w11,w2,w1,w4,w23,w5],[10,4,6,1,8,9,2,3,34,38,5,12,13,36,70,45,14,18,11,99,0]),([w107,w2,w1,w4,w0,w3],[118,99,10,5,6,12,2,95,97,27,1,122,0]),([w7,w50,w2,w1,w0,w12,w3],[4,1,2,3,11,7,10,13,17,30,54,8,48,21,5,12,94,0])]
noncomputable def stop_G6x44:=[([w7,w6,w2,w1,w0,w3,w53],[4,1,2,3,5,11,8,12,16,9,7,13,211,94,113,116,102,0]),([w77,w6,w2,w1,w0,w3,w53],[4,1,2,3,8,5,12,11,16,9,7,13,17,120,94,102,0]),([w16,w6,w1,w0,w3,w8],[4,2,1,3,6,10,12,7,25,241,116,26,64,20,47,17,0]),([w7,w11,w6,w2,w1,w0,w3],[3,1,2,4,8,11,12,5,94,16,9,17,23,13,51,117,173,127,0]),([w7,w11,w14,w2,w1,w0,w5],[8,3,1,11,2,4,24,12,5,94,16,25,17,28,13,23,197,0]),([w24,w1,w4,w0,w3,w8],[4,10,1,26,2,3,9,23,25,20,7,229,6,227,94,15,149,97,107,158,0]),([w68,w1,w4,w0,w5,w3,w8],[3,7,6,2,1,10,9,5,11,47,94,8,18,35,15,12,13,24,101,0]),([w7,w2,w1,w31,w5,w3],[108,19,7,4,3,1,2,10,8,24,42,98,11,94,0]),([w9,w11,w1,w4,w0,w38,w3],[4,6,2,11,7,1,5,3,19,22,14,94,27,23,13,36,18,15,16,28,0]),([w2,w132,w62,w1,w4,w0,w3],[4,6,2,1,3,9,22,26,96,8,25,16,12,95,98,97,94]),([w22,w2,w1,w4,w86,w3],[99,8,13,3,1,2,218,29,4,96,7,18,95,132,121,0])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BL stop_G6x4) (BL stop_G6x5))) (BN (BN (BL stop_G6x6) (BN (BL stop_G6x7) (BL stop_G6x8))) (BN (BL stop_G6x9) (BL stop_G6x10)))) (BN (BN (BN (BN (BL stop_G6x11) (BL stop_G6x12)) (BL stop_G6x13)) (BN (BN (BL stop_G6x14) (BL stop_G6x15)) (BL stop_G6x16))) (BN (BL stop_G6x17) (BN (BL stop_G6x18) (BL stop_G6x19))))) (BN (BN (BN (BN (BN (BL stop_G6x20) (BL stop_G6x21)) (BN (BL stop_G6x22) (BL stop_G6x23))) (BN (BL stop_G6x24) (BN (BL stop_G6x25) (BL stop_G6x26)))) (BN (BN (BL stop_G6x27) (BN (BL stop_G6x28) (BL stop_G6x29))) (BN (BL stop_G6x30) (BN (BL stop_G6x31) (BL stop_G6x32))))) (BN (BN (BN (BL stop_G6x33) (BL stop_G6x34)) (BN (BL stop_G6x35) (BL stop_G6x36))) (BN (BN (BN (BL stop_G6x37) (BL stop_G6x38)) (BN (BL stop_G6x39) (BL stop_G6x40))) (BN (BN (BL stop_G6x41) (BL stop_G6x42)) (BN (BL stop_G6x43) (BL stop_G6x44)))))))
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
set_option maxHeartbeats 0 in theorem stop_C6x33 : K true stop_T stop_t 5 stop_D5 stop_G6x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x34 : K true stop_T stop_t 5 stop_D5 stop_G6x34 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x35 : K true stop_T stop_t 5 stop_D5 stop_G6x35 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x36 : K true stop_T stop_t 5 stop_D5 stop_G6x36 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x37 : K true stop_T stop_t 5 stop_D5 stop_G6x37 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x38 : K true stop_T stop_t 5 stop_D5 stop_G6x38 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x39 : K true stop_T stop_t 5 stop_D5 stop_G6x39 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x40 : K true stop_T stop_t 5 stop_D5 stop_G6x40 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x41 : K true stop_T stop_t 5 stop_D5 stop_G6x41 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x42 : K true stop_T stop_t 5 stop_D5 stop_G6x42 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x43 : K true stop_T stop_t 5 stop_D5 stop_G6x43 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x44 : K true stop_T stop_t 5 stop_D5 stop_G6x44 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3))) (LN (LL stop_B stop_W stop_I5 stop_C6x4) (LL stop_B stop_W stop_I5 stop_C6x5))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x6) (LN (LL stop_B stop_W stop_I5 stop_C6x7) (LL stop_B stop_W stop_I5 stop_C6x8))) (LN (LL stop_B stop_W stop_I5 stop_C6x9) (LL stop_B stop_W stop_I5 stop_C6x10)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x11) (LL stop_B stop_W stop_I5 stop_C6x12)) (LL stop_B stop_W stop_I5 stop_C6x13)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x14) (LL stop_B stop_W stop_I5 stop_C6x15)) (LL stop_B stop_W stop_I5 stop_C6x16))) (LN (LL stop_B stop_W stop_I5 stop_C6x17) (LN (LL stop_B stop_W stop_I5 stop_C6x18) (LL stop_B stop_W stop_I5 stop_C6x19))))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x20) (LL stop_B stop_W stop_I5 stop_C6x21)) (LN (LL stop_B stop_W stop_I5 stop_C6x22) (LL stop_B stop_W stop_I5 stop_C6x23))) (LN (LL stop_B stop_W stop_I5 stop_C6x24) (LN (LL stop_B stop_W stop_I5 stop_C6x25) (LL stop_B stop_W stop_I5 stop_C6x26)))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x27) (LN (LL stop_B stop_W stop_I5 stop_C6x28) (LL stop_B stop_W stop_I5 stop_C6x29))) (LN (LL stop_B stop_W stop_I5 stop_C6x30) (LN (LL stop_B stop_W stop_I5 stop_C6x31) (LL stop_B stop_W stop_I5 stop_C6x32))))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x33) (LL stop_B stop_W stop_I5 stop_C6x34)) (LN (LL stop_B stop_W stop_I5 stop_C6x35) (LL stop_B stop_W stop_I5 stop_C6x36))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x37) (LL stop_B stop_W stop_I5 stop_C6x38)) (LN (LL stop_B stop_W stop_I5 stop_C6x39) (LL stop_B stop_W stop_I5 stop_C6x40))) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x41) (LL stop_B stop_W stop_I5 stop_C6x42)) (LN (LL stop_B stop_W stop_I5 stop_C6x43) (LL stop_B stop_W stop_I5 stop_C6x44)))))))
noncomputable def stop_G7x0:=[([w20,w2,w1,w4,w0,w3],[379,129,3,4,1,8,2,13,96,5,6,21,97,7,9,18,15,94,104,101,183,100,122,0]),([w41,w2,w1,w4,w0,w5,w3,w8],[26,2,1,11,7,4,22,6,9,10,3,37,137,43,5,73,15,12,52,98,96,95,0]),([w22,w2,w1,w4,w0,w3],[8,13,4,1,170,183,17,10,3,2,26,7,94,154,125,101,15,151,0]),([w2,w1,w4,w0,w12,w144,w3],[97,20,95,7,44,13,2,11,8,3,323,94,1,62,140,104,0]),([w2,w1,w4,w0,w12,w98,w3],[99,3,1,32,8,13,117,10,4,96,22,18,11,97,183,0]),([w43,w2,w1,w4,w0,w5,w3],[95,6,7,31,3,19,1,2,10,274,137,8,94,101,100,0]),([w2,w1,w4,w0,w38,w3],[240,20,13,10,242,3,4,1,2,96,44,151,5,97,8,7,18,15,46,101,94,125,0]),([w14,w2,w1,w33,w4,w0,w5,w3],[6,2,10,1,3,8,31,24,19,11,94,7,9,5,23,43,18,15,46,137,96,150,189,125,0]),([w9,w2,w1,w33,w4,w0,w5,w3],[8,1,10,3,31,7,2,24,6,11,19,94,96,9,22,14,18,15,46,174,192,178,150,146,124,0]),([w2,w1,w48,w4,w0,w5,w3],[95,5,6,31,4,2,7,8,1,30,10,276,94,104,0]),([w10,w6,w2,w1,w4,w0,w3],[4,6,2,5,1,9,3,113,122,96,115,148,8,114,72,18,15,12,94,131,0]),([w9,w11,w1,w4,w0,w5,w3],[126,4,2,6,20,10,280,22,36,1,28,5,26,3,14,94,9,8,11,15,45,191,0])]
noncomputable def stop_G7x1:=[([w6,w2,w1,w4,w0,w3,w42],[118,6,2,17,9,5,10,1,96,131,8,4,95,94,102,140,0]),([w14,w2,w1,w4,w0,w5,w3,w8],[3,8,1,10,2,4,94,106,7,9,5,18,15,11,0]),([w9,w2,w1,w4,w0,w5,w3,w8],[10,3,8,1,2,4,7,94,246,18,15,226,106,145,105,111,0]),([w7,w2,w1,w0,w5,w3,w42],[108,5,2,10,7,1,30,6,24,8,11,152,12,98,4,347,127,102,0]),([w2,w1,w4,w0,w12,w3,w8],[4,8,1,32,30,22,10,13,26,36,117,275,11,52,94,25,5,97,95,151,115,0]),([w11,w14,w2,w1,w4,w0,w5,w3],[4,6,2,10,1,3,8,228,99,5,18,15,106,174,111,431,0]),([w2,w1,w4,w0,w5,w3,w8,w42],[1,10,6,2,22,3,9,7,11,98,43,5,18,35,104,4,15,12,52,24,37,182,105,96,95,114,0]),([w2,w1,w4,w0,w97,w3],[98,10,5,12,95,8,3,1,7,2,4,6,94,130,0]),([w11,w2,w1,w4,w0,w12,w3],[4,8,2,10,5,1,30,26,13,20,343,11,346,115,94,52,7,143,45,15,95,114,125,0])]
noncomputable def stop_G7x2:=[([w105,w2,w1,w4,w0,w12,w3],[99,44,2,3,13,1,96,322,20,7,125,10,66,9,143,140,97,115,0]),([w64,w6,w2,w1,w4,w0,w3],[118,94,1,34,6,2,5,95,3,71,11,27,12,430,97,135,0]),([w9,w7,w2,w1,w0,w5,w3],[4,2,10,1,3,22,8,24,26,285,139,7,11,117,185,5,31,28,98,119,172,152,0]),([w6,w2,w1,w57,w4,w0,w3],[96,8,5,21,2,12,1,97,11,6,392,62,3,95,94,104,140,0]),([w9,w11,w2,w1,w4,w0,w5,w3],[10,4,8,2,1,3,6,126,99,5,9,7,18,15,134,133,137,111,0]),([w9,w2,w1,w30,w0,w5,w3],[99,10,3,1,8,32,24,31,7,26,22,30,4,124,27,119,12,14,204,210,139,0]),([w9,w2,w1,w4,w31,w5,w3],[99,10,3,1,26,7,46,2,24,304,22,6,4,19,95,34,14,11,15,103,132,269,0]),([w158,w2,w1,w4,w0,w12,w3],[97,22,1,44,2,5,95,13,94,326,3,325,71,0])]
noncomputable def stop_G7x3:=[([w7,w50,w2,w1,w0,w5,w3],[3,1,11,2,12,4,7,10,24,26,93,314,30,100,313,54,57,37,117,31,141,98,119,139,0]),([w2,w1,w33,w4,w0,w12,w3],[96,6,21,7,1,10,3,20,13,32,11,8,143,410,95,94,138,0]),([w49,w2,w1,w4,w0,w12,w3],[95,8,94,13,1,10,400,2,20,7,143,3,0]),([w9,w6,w1,w4,w0,w3],[7,4,6,1,119,146,20,3,2,17,142,94,26,151,5,9,16,14,15,105,0]),([w7,w2,w1,w0,w12,w3],[5,3,1,2,7,4,138,8,10,102,17,13,177,163,94,95,98,0]),([w41,w6,w2,w1,w4,w0,w3],[118,10,6,1,32,17,9,4,96,5,8,131,3,95,94,0]),([w20,w2,w1,w4,w0,w12,w3],[96,44,3,1,94,13,129,20,2,7,10,46,115,97,125,0]),([w22,w2,w1,w4,w0,w12,w3],[99,8,1,13,3,32,170,22,4,96,10,66,18,44,46,143,140,114,154,124,0]),([w14,w1,w4,w0,w5,w3,w8],[106,4,2,1,3,8,10,25,20,22,36,26,5,396,43,94,9,11,15,191,0]),([w7,w14,w2,w1,w0,w5,w3],[4,2,1,10,3,8,26,5,24,172,397,11,19,106,197,7,12,25,100,98,109,139,159,0])]
noncomputable def stop_G7x4:=[([w131,w2,w1,w4,w0,w5,w3],[99,98,10,12,3,5,8,2,1,4,95,104,133,0]),([w81,w2,w1,w4,w0,w5,w3],[98,94,12,10,4,22,6,2,11,1,137,95,105,100,0]),([w99,w6,w2,w1,w4,w0,w3],[96,3,1,5,21,6,10,211,2,94,9,7,72,27,25,17,125,131,140,114,97,0]),([w41,w11,w2,w1,w4,w0,w5,w3],[26,2,11,1,8,5,4,9,10,23,95,104,3,37,7,24,14,73,15,12,52,245,96,0]),([w6,w14,w2,w1,w4,w0,w3],[94,3,1,8,32,10,21,17,19,354,11,30,26,4,355,125,9,5,25,146,95,97,115,0]),([w9,w6,w2,w1,w4,w0,w3],[99,3,1,8,10,2,17,119,4,26,142,125,9,7,11,45,15,105,95,131,0]),([w7,w41,w2,w1,w0,w5,w3],[108,5,6,2,1,10,7,4,11,24,152,8,22,12,98,3,0]),([w9,w2,w47,w4,w0,w5,w3],[94,3,1,8,10,24,7,2,295,286,4,137,5,186,35,14,18,15,101,103,145,0]),([w7,w2,w1,w136,w0,w5,w3],[108,5,2,10,7,1,3,152,58,24,26,98,12,54,100,0]),([w11,w2,w1,w4,w0,w5,w3,w42],[6,2,10,5,3,23,9,8,1,11,7,96,24,14,18,35,4,15,12,52,37,174,123,175,95,133,0]),([w2,w29,w4,w0,w5,w3],[98,10,12,4,95,8,7,33,3,1,2,6,94,21,0])]
noncomputable def stop_G7x5:=[([w41,w14,w2,w1,w4,w0,w5,w3],[26,1,2,10,8,5,4,24,11,23,96,104,3,31,7,9,43,86,15,60,40,94,95,0]),([w2,w1,w4,w0,w52,w3,w8],[4,8,1,32,30,117,10,37,22,234,26,7,9,11,94,25,5,97,96,0]),([w11,w2,w1,w33,w4,w0,w5,w3],[8,2,10,3,9,6,1,19,11,96,7,104,33,5,23,14,18,35,15,12,13,94,178,150,133,115,0]),([w2,w1,w115,w4,w0,w5,w3],[95,5,8,37,1,10,7,6,2,11,134,406,94,105,262,0]),([w11,w6,w2,w1,w4,w0,w3],[4,8,2,1,9,10,26,3,5,37,416,11,417,19,94,114,115,131,45,15,95,0]),([w9,w14,w1,w4,w0,w5,w3],[99,3,1,10,32,26,46,19,24,7,5,22,6,20,30,11,4,106,14,111,232,205,0]),([w11,w14,w2,w1,w4,w0,w5],[99,3,2,8,26,1,31,24,228,37,19,9,30,32,25,38,14,5,20,0]),([w9,w2,w1,w4,w0,w38,w3],[94,3,1,26,46,7,2,24,10,240,242,22,6,4,5,13,14,11,15,124,96,97,0])]
noncomputable def stop_G7x6:=[([w7,w2,w1,w33,w0,w5,w3],[108,6,2,10,19,7,30,1,24,152,8,11,12,9,4,192,100,127,179,0]),([w7,w49,w2,w1,w0,w5,w3],[108,8,37,2,1,19,10,7,4,11,152,24,9,3,94,208,100,0]),([w9,w41,w2,w1,w4,w0,w5,w3],[6,2,10,1,22,4,7,26,24,11,145,5,98,3,31,14,86,15,60,40,245,96,95,0]),([w14,w2,w1,w258,w4,w0,w5,w3],[8,1,10,2,3,19,31,6,24,5,99,7,9,23,25,18,15,11,46,104,96,95,125,0]),([w9,w2,w1,w29,w4,w0,w5,w3],[8,1,10,2,7,24,26,46,11,137,19,98,9,14,15,94,235,96,95,0]),([w11,w2,w1,w28,w4,w0,w5,w3],[6,2,10,1,19,9,8,11,134,26,7,96,24,23,14,4,15,12,13,199,95]),([w40,w2,w1,w4,w5,w3],[98,10,24,95,3,8,7,5,1,2,6,9,103,0]),([w39,w2,w1,w4,w5,w3],[101,8,10,7,31,12,20,282,3,165,2,1,33,6,338,0]),([w2,w1,w4,w0,w52,w3],[117,234,20,3,4,8,1,2,10,97,12,94,7,96,18,15,44,101,0]),([w11,w1,w4,w0,w5,w3,w8],[4,8,2,10,30,1,22,37,5,36,9,26,20,161,404,11,32,25,14,191,106,111,0])]
noncomputable def stop_G7x7:=[([w11,w2,w1,w4,w0,w5,w3,w8],[4,8,2,10,1,3,6,9,161,18,15,12,13,94,145,105,123,0]),([w10,w2,w1,w4,w0,w3],[5,4,6,2,113,122,10,3,1,12,115,148,19,8,26,101,21,14,15,125,0]),([w24,w2,w1,w4,w0,w3],[214,10,219,23,12,3,4,97,1,2,8,94,115,96,21,6,14,18,15,101,125,0]),([w6,w2,w1,w33,w4,w0,w3],[96,6,21,2,12,1,10,19,341,131,8,7,4,150,101,320,122,0]),([w2,w1,w93,w4,w0,w3],[95,5,8,21,3,203,1,2,4,12,7,26,10,94,130,0]),([w11,w2,w28,w4,w0,w5,w3],[8,2,10,3,19,9,1,6,4,37,199,155,273,5,7,134,24,14,11,15,98,0]),([w49,w11,w2,w1,w4,w0,w5,w3],[8,1,11,26,2,37,9,10,19,145,94,95,5,3,67,23,15,262]),([w6,w1,w4,w0,w3,w8],[4,6,2,1,116,3,105,10,25,9,20,136,7,26,23,15,21,114,115,146,0]),([w11,w2,w1,w4,w23,w5,w3],[123,4,2,8,1,26,37,5,10,3,19,9,34,36,103,101,133,38,14,11,29,0]),([w207,w11,w2,w1,w4,w0,w5,w3],[8,2,10,4,6,1,3,9,19,7,95,24,23,14,18,15,11,12,13,155,134,133,332,96,0]),([w2,w1,w4,w0,w5,w3,w8,w145],[1,10,6,2,3,22,9,7,11,25,19,18,35,4,15,12,13,24,145,98,182,105,96,95,114,0])]
noncomputable def stop_G7x8:=[([w11,w24,w2,w1,w4,w0,w3],[4,8,2,10,5,9,1,26,3,37,219,11,214,115,19,94,14,15,97,96,0]),([w41,w2,w1,w4,w0,w12,w3],[96,22,6,1,32,5,10,4,17,310,143,52,95,3,8,94,0]),([w9,w2,w29,w4,w0,w5,w3],[94,3,1,8,46,10,7,2,24,288,235,26,4,33,137,9,14,11,15,95,293,0]),([w2,w1,w4,w0,w5,w3,w87],[95,8,19,37,4,7,1,30,32,10,208,94,20,105,133,100,0]),([w11,w32,w2,w4,w0,w5,w3],[8,2,10,3,19,9,1,4,333,188,237,6,134,22,31,18,14,15,12,13,155,145,103,174,0])]
noncomputable def stop_G7x9:=[([w7,w11,w2,w1,w0,w5,w3],[4,2,10,1,8,3,26,5,12,342,159,37,11,19,123,7,152,24,28,100,117,98,172,0]),([w2,w62,w1,w4,w0,w5,w3],[98,10,24,22,4,9,8,2,3,1,26,95,104,105,94,0]),([w7,w2,w35,w1,w0,w5,w3],[3,1,2,11,4,24,117,7,58,312,37,100,57,8,10,141,98,94,139,0]),([w2,w1,w33,w4,w0,w5,w3,w8],[8,1,10,2,3,9,7,6,11,96,56,22,43,19,18,35,104,15,12,13,94,105,114,192,150,0]),([w49,w2,w1,w4,w0,w5,w3,w8],[8,1,11,2,37,26,9,10,7,94,134,22,3,75,15,95,208,0]),([w6,w2,w1,w4,w0,w3,w53],[4,1,8,2,3,5,9,10,168,96,114,11,29,97,6,13,115,18,15,12,94,375,0]),([w7,w2,w1,w0,w5,w3,w8],[4,2,1,10,3,22,6,117,37,36,409,26,11,12,231,8,25,5,141,98,159,0])]
noncomputable def stop_G7x10:=[([w7,w6,w2,w1,w0,w3],[3,1,2,4,127,11,5,8,17,12,173,6,102,110,19,95,100,0]),([w16,w2,w1,w0,w5,w3,w8],[4,2,1,10,3,117,8,37,22,160,7,26,11,12,25,20,24,194,0]),([w2,w1,w4,w0,w12,w3,w42],[96,5,6,2,1,7,308,10,17,143,8,52,95,4,94,140,309,0]),([w6,w2,w1,w4,w0,w3,w8],[4,1,8,2,3,9,10,116,105,26,94,11,136,115,7,13,25,15,12,114,95,0]),([w14,w2,w1,w4,w0,w5,w8],[99,3,1,8,2,106,26,4,37,43,24,31,7,9,25,5,15,0]),([w14,w2,w1,w4,w0,w12,w3],[99,3,1,32,8,10,21,17,19,26,398,4,125,7,13,5,25,11,95,97,115,0]),([w9,w2,w1,w4,w0,w5,w8],[99,3,1,10,32,26,46,9,24,37,7,22,6,30,11,4,25,34,14,246,226,0]),([w9,w2,w1,w4,w0,w12,w3],[99,3,1,32,26,7,21,17,233,22,10,6,4,5,114,45,11,46,143,95,140,124,0]),([w2,w28,w4,w0,w5,w3],[98,10,5,24,95,8,3,2,1,7,4,6,9,155,0]),([w68,w2,w1,w4,w0,w5,w3],[98,10,24,3,9,6,1,2,5,95,8,134,94,0])]
noncomputable def stop_G7x11:=[([w126,w2,w1,w4,w0,w5,w3,w8],[26,2,1,11,7,9,37,22,6,10,3,25,19,4,15,24,145,98,96,95,0]),([w56,w2,w1,w0,w5,w3],[98,5,10,24,95,59,3,2,1,7,9,100,0]),([w6,w2,w1,w21,w0,w3],[4,1,2,21,3,9,96,5,6,16,97,250,135,368,94,110,0]),([w20,w6,w2,w1,w4,w0,w3],[96,3,1,94,259,6,2,5,10,9,23,13,27,25,17,97,151,122,0]),([w20,w14,w2,w1,w4,w0,w3],[99,3,1,8,2,21,17,428,19,10,26,4,11,13,5,25,15,130,96,97,0]),([w2,w1,w4,w23,w5,w3],[98,10,5,12,95,8,38,1,2,6,36,103,13,133,0])]
noncomputable def stop_G7x12:=[([w49,w6,w2,w1,w4,w0,w3],[95,8,37,94,1,10,401,2,131,3,9,20,0]),([w2,w1,w30,w0,w5,w3],[124,4,27,6,2,12,100,1,210,3,10,22,204,109,94,11,21,101,0]),([w9,w11,w2,w1,w4,w0,w5],[99,2,3,10,8,26,9,37,31,24,1,14,28,30,32,111,5,34,7,38,45,0]),([w14,w2,w1,w4,w0,w5,w3,w42],[8,2,10,1,5,3,23,24,6,11,7,9,43,18,74,4,15,60,40,31,96,134,106,99,95,0]),([w16,w2,w1,w0,w5,w3],[160,20,120,8,4,24,3,100,2,1,22,10,194,9,109,11,101,0]),([w2,w1,w4,w31,w5,w3],[98,10,24,95,8,34,2,1,19,103,6,7,94,0]),([w9,w2,w1,w4,w0,w5,w3,w42],[6,2,10,22,3,1,24,7,11,98,99,5,9,14,18,74,4,15,60,40,31,104,175,96,95,119,124,0])]
noncomputable def stop_D7:=(BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BN (BL stop_G7x2) (BL stop_G7x3)) (BL stop_G7x4))) (BN (BN (BN (BL stop_G7x5) (BL stop_G7x6)) (BL stop_G7x7)) (BN (BL stop_G7x8) (BN (BN (BL stop_G7x9) (BL stop_G7x10)) (BN (BL stop_G7x11) (BL stop_G7x12))))))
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
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3)) (LL stop_B stop_W stop_I6 stop_C7x4))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LL stop_B stop_W stop_I6 stop_C7x6)) (LL stop_B stop_W stop_I6 stop_C7x7)) (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LL stop_B stop_W stop_I6 stop_C7x10)) (LN (LL stop_B stop_W stop_I6 stop_C7x11) (LL stop_B stop_W stop_I6 stop_C7x12))))))
noncomputable def stop_G8x0:=[([w41,w2,w1,w4,w0,w5,w3],[95,6,22,10,98,1,2,5,24,104,9,3,8,0]),([w2,w1,w4,w0,w5,w3,w42],[98,5,10,8,95,2,24,1,7,104,6,9,4,109,132,130,0]),([w2,w1,w4,w0,w12,w3],[102,318,19,4,3,8,7,2,1,26,13,10,17,143,15,101,0]),([w6,w2,w1,w4,w0,w3],[4,6,2,21,1,12,135,3,387,10,19,131,8,26,130,15,101,0]),([w14,w2,w1,w4,w0,w5,w3],[3,8,1,10,99,2,426,19,4,125,189,24,26,174,7,9,25,11,15,101,151,133,0]),([w9,w2,w1,w4,w0,w5,w3],[4,151,6,2,231,270,3,10,1,24,137,7,8,26,94,5,9,14,11,15,101,189,104,114,0]),([w11,w2,w1,w4,w0,w5,w3],[4,115,8,2,339,133,19,3,10,26,1,12,134,7,31,14,11,15,13,101,114,104,189,0]),([w2,w1,w4,w0,w5,w3,w8],[117,4,2,1,3,6,399,10,22,12,145,26,7,8,25,5,11,15,13,31,101,133,151,0]),([w2,w1,w33,w4,w0,w5,w3],[101,6,31,10,7,150,192,2,19,1,12,104,8,4,132,0]),([w49,w2,w1,w4,w0,w5,w3],[95,8,37,1,2,403,10,20,7,104,94,101,3,0]),([w7,w2,w1,w0,w5,w3],[102,5,4,2,1,7,3,315,6,24,11,152,8,12,100,101,0])]
noncomputable def stop_D8:=(BL stop_G8x0)
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LL stop_B stop_W stop_I7 stop_C8x0)
noncomputable def stop_G9x0:=[([w2,w1,w4,w0,w5,w3],[5,130,4,8,2,31,109,1,132,12,3,7,26,10,104,11,15,0])]
noncomputable def stop_D9:=(BL stop_G9x0)
theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (371282054248049390 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 6848945033874913338748550633770363630
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨2, by omega⟩ ⟨10, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨10, by omega⟩ ⟨42, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨42, by omega⟩ ⟨46, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨2, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨10, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨42, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨46, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.not, [8]⟩, ⟨.not, [11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 12 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_128793__k12

theorem PEqualNP.Outside.V_meta_128793__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (371282054248049390 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (371282054248049390 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128793__k12.Main.upper, PEqualNP.Outside.V_meta_128793__k12.LB.lower⟩
