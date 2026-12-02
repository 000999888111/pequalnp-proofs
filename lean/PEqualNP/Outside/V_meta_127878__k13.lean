import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127878__k13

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
def w1:=0xffff0000ffff0000ffff0000ffff0000
def w2:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w3:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w4:=0xcccccccccccccccccccccccccccccccc
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xf000f000f000f000f000f000f000f000
def w7:=0xcccc0000cccc0000cccc0000cccc0000
def w8:=0xf0f00000f0f00000f0f00000f0f0
def w9:=0xff000000ff000000ff000000ff000000
def w10:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w11:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w12:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w13:=0xff330000ff330000ff330000ff330000
def w14:=0xf0f00000f0f00000f0f00000f0f00000
def w15:=0xff000000ff000000ff000000ff0000
def w16:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w17:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w18:=0xff000000ff000000ff000000ff00
def w19:=0xfff00000fff00000fff00000fff0000
def w20:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w21:=0xcccccccc00000000cccccccc
def w22:=0xf0f00000f0f00000f0f00000f0f0000
def w23:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w24:=0xf000f0f0f000f0f0f000f0f0f000f0f0
def w25:=0x30303030303030303030303030303030
def w26:=0xf500f500f500f500f500f500f500f500
def w27:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w28:=0xaaaa0000aaaa0000aaaa0000aaaa
def w29:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w30:=0x44444444444444444444444444444444
def w31:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w32:=0xcfcf0000cfcf0000cfcf0000cfcf0000
def w33:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w34:=0x3030f0f03030f0f03030f0f03030f0f0
def w35:=0x55550000555500005555000055550000
def w36:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w37:=0xfffff000fffff000fffff000fffff000
def w38:=0xffffffffcccc0000ffffffffcccc0000
def w39:=0xf000f000f000f000f000f000f000f0
def w40:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w41:=0xff550000ff550000ff550000ff550000
def w42:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w43:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w44:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w45:=0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w46:=0xffccff00ffccff00ffccff00ffccff00
def w47:=0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0
def w48:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w49:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w50:=0x55005500550055005500550055005500
def w51:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w52:=0xaaaaffaaaaaaffaaaaaaffaaaaaaffaa
def w53:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w54:=0xffffff00ffffff00ffffff00ffffff00
def w55:=0xcccc000000000000cccc0000
def w56:=0xffff000000000000ffff0000
def w57:=0xaaaa00aaaaaa00aaaaaa00aaaaaa00aa
def w58:=0xff000f00ff000f00ff000f00ff000f00
def w59:=0xffffccccffffccccffffccccffffcccc
def w60:=0xffccccccffccccccffccccccffcccccc
def w61:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w62:=0x3000300030003000300030003000300
def w63:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w64:=0xf000f000f000f000f000f000f000f00
def w65:=0x33330000333300003333000033330000
def w66:=0xaaee0000aaee0000aaee0000aaee0000
def w67:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w68:=0x5f5f00005f5f00005f5f00005f5f0000
def w69:=0xff005500ff005500ff005500ff005500
def w70:=0xff00f000ff00f000ff00f000ff00f000
def w71:=0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w72:=0xffffffffffff0000ffffffffffff0000
def w73:=0xcccc0000cccc0000cccc0000cccc
def w74:=0xf00ff000f00ff000f00ff000f00ff00
def w75:=0x33003300330033003300330033003300
def w76:=0x55ff000055ff000055ff000055ff0000
def w77:=0xf0f000f0f0f000f0f0f000f0f0f000f0
def w78:=0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w79:=0xf0000000f0000000f0000000f0000000
def w80:=0xf5f50000f5f50000f5f50000f5f50000
def w81:=0xccf0fc00ccf0fc00ccf0fc00ccf0fc
def w82:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w83:=0x50505050505050505050505050505050
def w84:=0xf000ff00f000ff00f000ff00f000ff00
def w85:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w86:=0xfafafafafafafafafafafafafafafafa
def w87:=0xfcccf000fcccf000fcccf000fcccf000
def w88:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w89:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w90:=0xaff00000aff00000aff00000aff0000
def w91:=0x2222aaaa2222aaaa2222aaaa2222aaaa
def w92:=0xa000f0f0a000f0f0a000f0f0a000f0f0
def w93:=0xaaff0000aaff0000aaff0000aaff0000
def w94:=0xbbbb0000bbbb0000bbbb0000bbbb0000
def w95:=0xc0c0ccccc0c0ccccc0c0ccccc0c0cccc
def w96:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w97:=0xff0f0000ff0f0000ff0f0000ff0f0000
def w98:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w99:=0x22222222222222222222222222222222
def w100:=0x5500ff005500ff005500ff005500ff00
def w101:=0x5f005f005f005f005f005f005f005f00
def w102:=0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
def w103:=0xeecceecceecceecceecceecceecceecc
def w104:=0xf5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0
def w105:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w106:=0xffddccccffddccccffddccccffddcccc
def w107:=0xffff0a0affff0a0affff0a0affff0a0a
def w108:=0xffffffffcfcf0000ffffffffcfcf0000
def w109:=0xf0000000f0000000f0000000f000
def w110:=0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0
def w111:=0x3f3f00003f3f00003f3f00003f3f0000
def w112:=0x55555050555550505555505055555050
def w113:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w114:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w115:=0xcccc00cccccc00cccccc00cccccc00cc
def w116:=0xcccccccccccc0000cccccccccccc0000
def w117:=0xcceecceecceecceecceecceecceeccee
def w118:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w119:=0xf0f0f0f0fcfcf0f0f0f0f0f0fcfcf0f0
def w120:=0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa
def w121:=0xf3330000f3330000f3330000f3330000
def w122:=0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w123:=0xfffc0000fffc0000fffc0000fffc0000
def w124:=0xffff00f0ffff00f0ffff00f0ffff00f0
def w125:=0xffffffffccccc0c0ffffffffccccc0c0
def w126:=0xcccccc00cccccc00cccccc00cccccc
def w127:=0x3030000030300000303000003030000
def w128:=0xf5f00000f5f00000f5f00000f5f0000
def w129:=0xffff0f00ffff0f00ffff0f00ffff0f0
def w130:=0x88880000888800008888000088880000
def w131:=0xa0a0f0a0a0a0f0a0a0a0f0a0a0a0f0a0
def w132:=0xaa00ff00aa00ff00aa00ff00aa00ff00
def w133:=0xc0c0c0c0ccccc0c0c0c0c0c0ccccc0c0
def w134:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w135:=0xcccc4444cccc4444cccc4444cccc4444
def w136:=0xeeeeaeaeeeeeaeaeeeeeaeaeeeeeaeae
def w137:=0xf0f0f0f0fffff0f0f0f0f0f0fffff0f0
def w138:=0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0
def w139:=0xfaaaf0a0faaaf0a0faaaf0a0faaaf0a0
def w140:=0xfafa0000fafa0000fafa0000fafa0000
def w141:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w142:=0xfdfd0000fdfd0000fdfd0000fdfd0000
def w143:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w144:=0xffccffccffccffccffccffccffccffcc
def w145:=0xffff0f00ffff0f00ffff0f00ffff0f00
def w146:=0xffff3030ffff3030ffff3030ffff3030
def w147:=0xffffaa00ffffaa00ffffaa00ffffaa00
def w148:=0xffffffff30303030ffffffff30303030
def w149:=0xffffffffc0c0c0c0ffffffffc0c0c0c0
def w150:=0xffffffffccccccccffffffffcccccccc
def w151:=0xcccc000000000000cccc
def w152:=0xccccc0c000000000ccccc0c0
def w153:=0xcfcf000000000000cfcf0000
def w154:=0xfafa0000fafa0000fafa0000fafa
def w155:=0xaaeeee00aaeeee00aaeeee00aaeeee
def w156:=0xc0f0f000c0f0f000c0f0f000c0f0f0
def w157:=0xf0000000f0000000f0000000f00000
def w158:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc
def w159:=0xfff0f000fff0f000fff0f000fff0f0
def w160:=0xffff0000ffff0000ffff0000ffff00
def w161:=0x2020202020202020202020202020202
def w162:=0x300ff000300ff000300ff000300ff00
def w163:=0x8cc08cc08cc08cc08cc08cc08cc08cc
def w164:=0xa0a0f0a0a0a0f0a0a0a0f0a0a0a0f0a
def w165:=0xace0ace0ace0ace0ace0ace0ace0ace
def w166:=0xaff0a0a0aff0a0a0aff0a0a0aff0a0a
def w167:=0xc0c00000c0c00000c0c00000c0c0000
def w168:=0xccc00000ccc00000ccc00000ccc0000
def w169:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w170:=0xf0f0f0f0f0f00000f0f0f0f0f0f0000
def w171:=0xfff00f00fff00f00fff00f00fff00f0
def w172:=0x2020aaaa2020aaaa2020aaaa2020aaaa
def w173:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w174:=0x30f030f030f030f030f030f030f030f0
def w175:=0x33000000330000003300000033000000
def w176:=0x33110000331100003311000033110000
def w177:=0x33333030333330303333303033333030
def w178:=0x3333cccc3333cccc3333cccc3333cccc
def w179:=0x4444ff444444ff444444ff444444ff44
def w180:=0x44cc000044cc000044cc000044cc0000
def w181:=0x5500f5f05500f5f05500f5f05500f5f0
def w182:=0x88888888888888888888888888888888
def w183:=0xa0eca0eca0eca0eca0eca0eca0eca0ec
def w184:=0xa0ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0
def w185:=0xaaa2a0a0aaa2a0a0aaa2a0a0aaa2a0a0
def w186:=0xaaaafafaaaaafafaaaaafafaaaaafafa
def w187:=0xaaee0a0eaaee0a0eaaee0a0eaaee0a0e
def w188:=0xaaeeeeeeaaeeeeeeaaeeeeeeaaeeeeee
def w189:=0xccccccccc0c0c0c0ccccccccc0c0c0c0
def w190:=0xccccccccccccc0c0ccccccccccccc0c0
def w191:=0xccff0000ccff0000ccff0000ccff0000
def w192:=0xccffccccccffccccccffccccccffcccc
def w193:=0xcece0a0acece0a0acece0a0acece0a0a
def w194:=0xddffccccddffccccddffccccddffcccc
def w195:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w196:=0xececa0a0ececa0a0ececa0a0ececa0a0
def w197:=0xeeeeaaeeeeeeaaeeeeeeaaeeeeeeaaee
def w198:=0xf0a00000f0a00000f0a00000f0a00000
def w199:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w200:=0xf0f0f0f03030f0f0f0f0f0f03030f0f0
def w201:=0xf444f444f444f444f444f444f444f444
def w202:=0xf555f000f555f000f555f000f555f000
def w203:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w204:=0xfa0afa0afa0afa0afa0afa0afa0afa0a
def w205:=0xfaaaaaaafaaaaaaafaaaaaaafaaaaaaa
def w206:=0xfc54fc54fc54fc54fc54fc54fc54fc54
def w207:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w208:=0xfcff0000fcff0000fcff0000fcff0000
def w209:=0xfdccf500fdccf500fdccf500fdccf500
def w210:=0xff00f0f0ff00f0f0ff00f0f0ff00f0f0
def w211:=0xff00ffaaff00ffaaff00ffaaff00ffaa
def w212:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w213:=0xff0a0a0aff0a0a0aff0a0a0aff0a0a0a
def w214:=0xff3b0a0aff3b0a0aff3b0a0aff3b0a0a
def w215:=0xffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0
def w216:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w217:=0xffaa0f0affaa0f0affaa0f0affaa0f0a
def w218:=0xffb3a0a0ffb3a0a0ffb3a0a0ffb3a0a0
def w219:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w220:=0xffccff0cffccff0cffccff0cffccff0c
def w221:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w222:=0xfff3f0f0fff3f0f0fff3f0f0fff3f0f0
def w223:=0xffff00aaffff00aaffff00aaffff00aa
def w224:=0xffff5500ffff5500ffff5500ffff5500
def w225:=0xfffff0a0fffff0a0fffff0a0fffff0a0
def w226:=0xfffff500fffff500fffff500fffff500
def w227:=0xffffffff0000ccccffffffff0000cccc
def w228:=0xffffffff0f0f0000ffffffff0f0f0000
def w229:=0xffffffff33330000ffffffff33330000
def w230:=0xffffffff3f3f0000ffffffff3f3f0000
def w231:=0xffffffffc0c0ccccffffffffc0c0cccc
def w232:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w233:=0xc0c0c0c000000000c0c0c0c
def w234:=0xf0f0000000000000f0f0000
def w235:=0x333300000000000033330000
def w236:=0x3f3f0000000000003f3f0000
def w237:=0xc0c0cccc00000000c0c0cccc
def w238:=0xf0f0f0f000000000f0f0f0f0
def w239:=0xfcfcfcfc00000000fcfcfcfc
def w240:=0xffffcccc00000000ffffcccc
def w241:=0xfffff0f000000000fffff0f0
def w242:=0xc0c00000c0c00000c0c00000c0c
def w243:=0xf0a00000f0a00000f0a00000f0a0
def w244:=0xfcfc0000fcfc0000fcfc0000fcfc
def w245:=0xffaa0000ffaa0000ffaa0000ffaa
def w246:=0xffcc0000ffcc0000ffcc0000ffcc
def w247:=0xfff00000fff00000fff00000fff0
def w248:=0xffff0000cccc0000ffff0000cccc
def w249:=0xffff0000f0f00000ffff0000f0f0
def w250:=0x50f0f00050f0f00050f0f00050f0f0
def w251:=0x88aaaa0088aaaa0088aaaa0088aaaa
def w252:=0xa000f000a000f000a000f000a000f0
def w253:=0xaaffaa00aaffaa00aaffaa00aaffaa
def w254:=0xcc0ccc00cc0ccc00cc0ccc00cc0ccc
def w255:=0xcc88cc00cc88cc00cc88cc00cc88cc
def w256:=0xccaaee00ccaaee00ccaaee00ccaaee
def w257:=0xccff0000ccff0000ccff0000ccff00
def w258:=0xeeaaaa00eeaaaa00eeaaaa00eeaaaa
def w259:=0xf050f000f050f000f050f000f050f0
def w260:=0xfafafa00fafafa00fafafa00fafafa
def w261:=0xff00aa00ff00aa00ff00aa00ff00aa
def w262:=0xff00f000ff00f000ff00f000ff00f0
def w263:=0xffaaaa00ffaaaa00ffaaaa00ffaaaa
def w264:=0x303cccc0303cccc0303cccc0303cccc
def w265:=0x3ff000003ff000003ff000003ff0000
def w266:=0x4440444044404440444044404440444
def w267:=0x5ff000005ff000005ff000005ff0000
def w268:=0xa0afafa0a0afafa0a0afafa0a0afafa
def w269:=0xa0aff0a0a0aff0a0a0aff0a0a0aff0a
def w270:=0xaaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a
def w271:=0xaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa
def w272:=0xaee0aaa0aee0aaa0aee0aaa0aee0aaa
def w273:=0xc000c000c000c000c000c000c000c00
def w274:=0xcccf0f00cccf0f00cccf0f00cccf0f0
def w275:=0xeee0aaa0eee0aaa0eee0aaa0eee0aaa
def w276:=0xf00fff00f00fff00f00fff00f00fff0
def w277:=0xf0300000f0300000f0300000f030000
def w278:=0xf0affaa0f0affaa0f0affaa0f0affaa
def w279:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w280:=0xf0fff000f0fff000f0fff000f0fff00
def w281:=0xff0ff000ff0ff000ff0ff000ff0ff00
def w282:=0xfff0aaa0fff0aaa0fff0aaa0fff0aaa
def w283:=0x11330000113300001133000011330000
def w284:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w285:=0x3030baba3030baba3030baba3030baba
def w286:=0x333300003f3f0000333300003f3f0000
def w287:=0x33333333333300003333333333330000
def w288:=0x3b3b00003b3b00003b3b00003b3b0000
def w289:=0x3f003f003f003f003f003f003f003f00
def w290:=0x3f3f3f3f3f3f00003f3f3f3f3f3f0000
def w291:=0x44440044444400444444004444440044
def w292:=0x4444cc444444cc444444cc444444cc44
def w293:=0x4444cccc4444cccc4444cccc4444cccc
def w294:=0x4444f4f44444f4f44444f4f44444f4f4
def w295:=0x4c4c00004c4c00004c4c00004c4c0000
def w296:=0x4ccc0c0c4ccc0c0c4ccc0c0c4ccc0c0c
def w297:=0x50005050500050505000505050005050
def w298:=0x5000f0f05000f0f05000f0f05000f0f0
def w299:=0x50500000505000005050000050500000
def w300:=0x50f000f050f000f050f000f050f000f0
def w301:=0x54fc54fc54fc54fc54fc54fc54fc54fc
def w302:=0x5544ff005544ff005544ff005544ff00
def w303:=0x5555aaaa5555aaaa5555aaaa5555aaaa
def w304:=0x5555ff005555ff005555ff005555ff00
def w305:=0x55f500f055f500f055f500f055f500f0
def w306:=0x57570000575700005757000057570000
def w307:=0x5f000f005f000f005f000f005f000f00
def w308:=0x5f0f00005f0f00005f0f00005f0f0000
def w309:=0x5f1300005f1300005f1300005f130000
def w310:=0x5f4c5f005f4c5f005f4c5f005f4c5f00
def w311:=0x5f5f5f005f5f5f005f5f5f005f5f5f00
def w312:=0x77770000777700007777000077770000
def w313:=0x8080aaaa8080aaaa8080aaaa8080aaaa
def w314:=0x8a8a00008a8a00008a8a00008a8a0000
def w315:=0xa000a0a0a000a0a0a000a0a0a000a0a0
def w316:=0xa000f000a000f000a000f000a000f000
def w317:=0xa0a0ffa0a0a0ffa0a0a0ffa0a0a0ffa0
def w318:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w319:=0xa0ec0000a0ec0000a0ec0000a0ec0000
def w320:=0xa0f00000a0f00000a0f00000a0f00000
def w321:=0xa0ff0000a0ff0000a0ff0000a0ff0000
def w322:=0xa0fff0f0a0fff0f0a0fff0f0a0fff0f0
def w323:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w324:=0xa8a8aaaaa8a8aaaaa8a8aaaaa8a8aaaa
def w325:=0xaa220000aa220000aa220000aa220000
def w326:=0xaaaaff00aaaaff00aaaaff00aaaaff00
def w327:=0xaaee00ccaaee00ccaaee00ccaaee00cc
def w328:=0xaeeeaeeeaeeeaeeeaeeeaeeeaeeeaeee
def w329:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w330:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w331:=0xc000c000c000c000c000c000c000c000
def w332:=0xc0c0c0c0c0c0ccccc0c0c0c0c0c0cccc
def w333:=0xc0c0c8c8c0c0c8c8c0c0c8c8c0c0c8c8
def w334:=0xc0c0eaeac0c0eaeac0c0eaeac0c0eaea
def w335:=0xc0cc0000c0cc0000c0cc0000c0cc0000
def w336:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w337:=0xc4c40000c4c40000c4c40000c4c40000
def w338:=0xc8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c0
def w339:=0xcccc0000ccccc0c0cccc0000ccccc0c0
def w340:=0xcccccccc0000cccccccccccc0000cccc
def w341:=0xccccccccc0c0ccccccccccccc0c0cccc
def w342:=0xcececececececececececececececece
def w343:=0xcfcc0f00cfcc0f00cfcc0f00cfcc0f00
def w344:=0xcfcfc0c0cfcfc0c0cfcfc0c0cfcfc0c0
def w345:=0xcfcfcfcfcfcf0000cfcfcfcfcfcf0000
def w346:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w347:=0xdddd0000dddd0000dddd0000dddd0000
def w348:=0xdfcc5f00dfcc5f00dfcc5f00dfcc5f00
def w349:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w350:=0xeaeeaaaaeaeeaaaaeaeeaaaaeaeeaaaa
def w351:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w352:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w353:=0xeecc0000eecc0000eecc0000eecc0000
def w354:=0xeeccaa00eeccaa00eeccaa00eeccaa00
def w355:=0xf0300000f0300000f0300000f0300000
def w356:=0xf0f00050f0f00050f0f00050f0f00050
def w357:=0xf0f05000f0f05000f0f05000f0f05000
def w358:=0xf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfc
def w359:=0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w360:=0xf0f0ff00f0f0ff00f0f0ff00f0f0ff00
def w361:=0xf0fff000f0fff000f0fff000f0fff000
def w362:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w363:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w364:=0xf300f300f300f300f300f300f300f300
def w365:=0xf500f0f0f500f0f0f500f0f0f500f0f0
def w366:=0xf5310000f5310000f5310000f5310000
def w367:=0xf5c4f500f5c4f500f5c4f500f5c4f500
def w368:=0xf5f05500f5f05500f5f05500f5f05500
def w369:=0xf5f5f500f5f5f500f5f5f500f5f5f500
def w370:=0xf7330000f7330000f7330000f7330000
def w371:=0xf8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0
def w372:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w373:=0xfa00fafafa00fafafa00fafafa00fafa
def w374:=0xfaaafafafaaafafafaaafafafaaafafa
def w375:=0xfafa00fafafa00fafafa00fafafa00fa
def w376:=0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w377:=0xfafafa00fafafa00fafafa00fafafa00
def w378:=0xfbbbf000fbbbf000fbbbf000fbbbf000
def w379:=0xfc000000fc000000fc000000fc000000
def w380:=0xfc00fcfcfc00fcfcfc00fcfcfc00fcfc
def w381:=0xfc00ff00fc00ff00fc00ff00fc00ff00
def w382:=0xfdfdccccfdfdccccfdfdccccfdfdcccc
def w383:=0xff00aaaaff00aaaaff00aaaaff00aaaa
def w384:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w385:=0xff030000ff030000ff030000ff030000
def w386:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w387:=0xff0faa0aff0faa0aff0faa0aff0faa0a
def w388:=0xff330a02ff330a02ff330a02ff330a02
def w389:=0xff33a020ff33a020ff33a020ff33a020
def w390:=0xff33f030ff33f030ff33f030ff33f030
def w391:=0xff440000ff440000ff440000ff440000
def w392:=0xff440f04ff440f04ff440f04ff440f04
def w393:=0xff444444ff444444ff444444ff444444
def w394:=0xffa0fff0ffa0fff0ffa0fff0ffa0fff0
def w395:=0xffcc5500ffcc5500ffcc5500ffcc5500
def w396:=0xffccf000ffccf000ffccf000ffccf000
def w397:=0xfff00000fff00000fff00000fff00000
def w398:=0xfff000f0fff000f0fff000f0fff000f0
def w399:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w400:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w401:=0xfffcccccfffcccccfffcccccfffccccc
def w402:=0xffff00000f0f0000ffff00000f0f0000
def w403:=0xffff000033330000ffff000033330000
def w404:=0xffff0000cccc0000ffff0000cccc0000
def w405:=0xffff0000f0f00000ffff0000f0f00000
def w406:=0xffff0000ffffccccffff0000ffffcccc
def w407:=0xffff0000fffff0f0ffff0000fffff0f0
def w408:=0xffff2222ffff2222ffff2222ffff2222
def w409:=0xffff8888ffff8888ffff8888ffff8888
def w410:=0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w411:=0xffffffff0000f0f0ffffffff0000f0f0
def w412:=0xfffffffff0f00000fffffffff0f00000
def w413:=0xfffffffffffff0f0fffffffffffff0f0
def s1_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,8,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w346,w3],[1,2]),([w4,w349],[1,6])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w17,w4,w3],[1,4,3]),([w83,w4,w3],[1,4,2,7,0]),([w4,w40,w3],[3,5,1,6,2,0]),([w99,w4,w3],[7,3,1])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w0,w4,w3],[2,5,4,8,3,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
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
noncomputable def s2_G1x0:=[([w0,w134],[1,2]),([w323,w4],[1,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w82,w0,w4],[1,2,5,3,0]),([w0,w23,w4],[1,2,4]),([w17,w0,w4],[3,4,2]),([w16,w0,w4],[3,4,1,5,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w0,w4,w3],[1,2,3,4,5,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,7,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0:=[([w342,w3],[1,3]),([w4,w363],[1,3,2])]
noncomputable def s3_D1:=(BL s3_G1x0)
theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := rfl
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0:=[([w16,w4,w3],[2,3,1,5,0]),([w4,w3,w86],[2,3,4]),([w4,w40,w3],[4,5,2]),([w99,w4,w3],[4,5,3,1,0])]
noncomputable def s3_D2:=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0:=[([w0,w4,w3],[1,2,6,4,7,0])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x2cf82cf82cf82cf82cf82cf82cf82cf8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=1) s4_B s2_B s2_L rfl,mkSlice (w:=2) s4_B s3_B s3_L rfl,mkSlice (w:=8) s4_B s1_B s1_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,1)]))) (RN (RL (0,[])) (RL (0,[(0,0,2)])))) (RN (RN (RL (3,[])) (RL (1,[(0,1,2)]))) (RN (RL (1,[])) (RL (1,[(0,0,2)])))))
def s4_t : Tabs := (8,21,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RL (13,12)) (RL (7,14))) (RL (4,12))) (RN (RN (RL (10,2)) (RL (4,8))) (RL (10,14)))) (RN (RN (RN (RL (3,1)) (RL (13,14))) (RL (4,2))) (RN (RL (13,15)) (RL (11,14))))) (RN (RN (RN (RN (RL (3,2)) (RL (6,12))) (RL (13,9))) (RN (RL (10,8)) (RL (5,1)))) (RN (RN (RN (RL (4,0)) (RL (13,1))) (RL (6,2))) (RN (RL (7,15)) (RL (10,9)))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w82,w174,w0,w2],[1,2,5,11,6,3,8,22]),([w0,w4,w6,w207],[1,2,3,7,10])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
noncomputable def s4_G4x0:=[([w0,w4,w3,w207,w2],[1,2,3,7,8,4,13,22,23,0]),([w174,w0,w4,w3,w2],[6,1,2,5,9,4,13,23,22,0])]
noncomputable def s4_G4x1:=[([w0,w331,w4,w3,w2],[1,2,6,4,3,7,13,8,11,21,5,24,25]),([w96,w4,w352,w3,w2],[4,15,9,3,16,17,18,23,22,24]),([w63,w0,w4,w3,w2],[5,1,2,9,4,12,6]),([w64,w329,w4,w3,w2],[3,1,2,16,4,10,11,8,20,24,27]),([w23,w4,w195,w3,w2],[5,17,1,6,4,3,19,15,11,24,22]),([w273,w0,w4,w3,w2],[1,2,3,7,4,10,6,13,5,24,25]),([w284,w96,w4,w3,w2],[4,15,2,1,6,5,18,9,3,25]),([w0,w336,w4,w3,w2],[1,2,8,12,10,9,3]),([w64,w318,w4,w3,w2],[3,16,2,4,8,15,5,11,20,23,25]),([w82,w0,w23,w3,w2],[1,5,8,2,22,19,26]),([w289,w0,w4,w3,w2],[3,2,1,4,6,10,5,11])]
noncomputable def s4_G4x2:=[([w64,w0,w4,w6,w3],[1,3,2,7,5,6,23,27]),([w0,w4,w3,w364,w2],[1,2,3,7,4,10,8]),([w0,w96,w4,w6,w3],[1,2,5,3,4,9,11,23,22,27,0]),([w82,w0,w96,w3,w2],[1,2,7,3,4,10,23,22,26,0]),([w173,w23,w4,w3,w2],[5,1,2,17,6,12,11,4,3,25,26])]
noncomputable def s4_D4:=(BN (BL s4_G4x0) (BN (BL s4_G4x1) (BL s4_G4x2)))
theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x1 : K true s4_T s4_t 3 s4_D3 s4_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x2 : K true s4_T s4_t 3 s4_D3 s4_G4x2 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LN (LL s4_B s4_W s4_I3 s4_C4x0) (LN (LL s4_B s4_W s4_I3 s4_C4x1) (LL s4_B s4_W s4_I3 s4_C4x2)))
noncomputable def s4_G5x0:=[([w0,w23,w4,w3,w2],[1,5,2,8,6,4,3,10,22,24,25,7,23,0]),([w0,w4,w6,w3,w2],[1,2,6,7,5,4,23,14,12,3,27,8,24,22,0]),([w82,w0,w4,w3,w2],[1,2,8,5,7,14,22,10,26,6,18,25,23,0]),([w0,w96,w4,w3,w2],[1,14,13,2,3,9,22,23,24,25,28,29,0]),([w64,w0,w4,w3,w2],[1,3,6,2,4,9,8,7,23,14,12,24,25,5,22,0])]
noncomputable def s4_D5:=(BL s4_G5x0)
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
noncomputable def s4_G6x0:=[([w0,w4,w3,w2],[1,2,6,4,9,5,7,25,22,3,23,24,0])]
noncomputable def s4_D6:=(BL s4_G6x0)
theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LL s4_B s4_W s4_I5 s4_C6x0)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearchT s4_B s4_I6 5 (rfl)
def s5_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,4,s5_C.map (mkCut true s5_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0:=[([w0,w4,w3],[1,2,4,3])]
noncomputable def s5_D2:=(BL s5_G2x0)
theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearchT s5_B s5_I2 63 (rfl)
def s6_T : Nat := 0x2ac82ac82ac82ac82ac82ac82ac82ac8
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s6_B s2_B s2_L rfl,mkSlice (w:=4) s6_B s1_B s1_L rfl,mkSlice (w:=2) s6_B s5_B s5_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (1,[]))) (RN (RL (0,[])) (RL (0,[(0,0,2)]))))
def s6_t : Tabs := (4,12,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RL (9,8)) (RL (9,5))) (RL (6,4))) (RN (RN (RL (6,2)) (RL (7,14))) (RL (9,1)))) (RN (RN (RN (RL (3,2)) (RL (6,14))) (RL (3,1))) (RN (RN (RL (11,15)) (RL (11,10))) (RL (13,15))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0:=[([w173,w23,w4,w2],[9,11,1,2,5,14]),([w11,w0,w23,w2],[1,4,3,2,13])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
noncomputable def s6_G4x0:=[([w0,w96,w4,w3,w2],[1,3,4,12,2,6,8,5,7,13]),([w11,w0,w4,w3,w2],[1,4,2,3,8,5,7,13,0]),([w0,w23,w4,w2],[1,9,10,2,3,4,6,16,5,15,13,0])]
noncomputable def s6_D4:=(BL s6_G4x0)
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
noncomputable def s6_G5x0:=[([w0,w4,w3,w2],[1,15,6,7,2,10,14,3,8,4,13,0])]
noncomputable def s6_D5:=(BL s6_G5x0)
theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_C5x0)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 5 (rfl)
def s7_T : Nat := 0xac00ac00ac00ac00ac00ac00ac00ac0
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,3,2])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s7_B s1_B s1_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s7_t : Tabs := (1,0,s7_C.map (mkCut true s7_Z),RE,RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w0,w4,w3,w2],[1])]
noncomputable def s7_D4:=(BL s7_G4x0)
theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 5 (rfl)
def s8_T : Nat := 0xeac8eac8eac8eac8eac8eac8eac8eac8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,9,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RL (3,2)) (RL (9,5))) (RL (9,8))) (RN (RL (9,12)) (RL (6,12)))) (RN (RN (RL (3,1)) (RL (6,4))) (RN (RL (6,2)) (RL (9,1))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w0,w4,w3,w2],[1,2,4,5,8,3,6,7,9])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 5 (rfl)
def s9_T : Nat := 0xaee0aee0aee0aee0aee0aee0aee0aee
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  intro s hs; cases hs
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,7,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RL (1,0)) (RL (6,4))) (RN (RL (2,0)) (RL (2,10)))) (RN (RN (RL (9,10)) (RL (5,13))) (RL (5,4)))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0:=[([w0,w4,w3,w2],[1,3,6,7,4,5,2])]
noncomputable def s9_D3:=(BL s9_G3x0)
theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearchT s9_B s9_I3 5 (rfl)
def s10_T : Nat := 0xaeef0a00aeef0a00aeef0a00aeef0a0
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,4,12),(4,1,17)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,7,[0,2,4,3]),(0x33333333333333333333333333333333,6,[0,2,3,4]),(0x50505050505050505050505050505050,4,[1,3,4]),(0x33003300330033003300330033003300,4,[0,2,4]),(0x22222222222222222222222222222222,4,[2,4,3]),(0x44444444444444444444444444444444,4,[2,4,3]),(0x55555555555555555555555555555555,5,[1,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,4,1,2]),(0xffff0000ffff0000ffff0000ffff0000,4,[0,1,2,3]),(0x30303030303030303030303030303030,3,[0,3,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,4,[0,3,4])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s10_B s4_B s4_L rfl,mkSlice (w:=0) s10_B s6_B s6_L rfl,mkSlice (w:=4) s10_B s1_B s1_L rfl,mkSlice (w:=8) s10_B s1_B s1_L rfl,mkSlice (w:=1) s10_B s2_B s2_L rfl,mkSlice (w:=2) s10_B s1_B s1_L rfl,mkSlice (w:=0) s10_B s7_B s7_L rfl,mkSlice (w:=0) s10_B s8_B s8_L rfl,mkSlice (w:=16) s10_B s9_B s9_L rfl,mkSlice (w:=4) s10_B s5_B s5_L rfl,mkSlice (w:=6) s10_B s3_B s3_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(3,2,3),(1,4,0),(0,1,5)]))) (RN (RL (3,[(3,0,2)])) (RL (0,[(1,0,3),(0,2,3)])))) (RN (RN (RL (0,[(0,2,3)])) (RL (0,[(2,1,2),(1,4,3)]))) (RL (0,[(3,2,3),(1,4,0)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(2,1,3),(1,4,2)]))) (RN (RL (1,[(0,1,2),(3,4,0)])) (RL (0,[(1,0,2),(0,4,1)])))) (RN (RN (RL (0,[(3,2,3)])) (RL (3,[(1,0,1),(0,3,2)]))) (RL (4,[(2,1,2),(3,3,0)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,1,3),(0,2,3)]))) (RN (RL (0,[(0,2,3),(3,4,1)])) (RL (0,[(3,0,3),(0,1,3)])))) (RN (RN (RL (1,[(2,1,3)])) (RL (0,[(1,2,3),(0,4,1)]))) (RL (0,[(3,0,3),(2,1,3)])))) (RN (RN (RN (RL (2,[(2,0,1)])) (RL (0,[(0,1,2),(1,0,4)]))) (RN (RL (0,[(2,1,2),(3,4,3)])) (RL (0,[(0,1,3),(1,4,0),(0,1,5)])))) (RN (RN (RL (4,[(2,1,2)])) (RL (0,[(1,0,3)]))) (RL (0,[(3,0,2),(3,4,1)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,2,3),(2,4,0)]))) (RN (RL (1,[(2,2,3),(3,4,0)])) (RL (0,[(3,0,3),(3,4,1)])))) (RN (RN (RL (5,[(2,0,1)])) (RL (0,[(0,2,3),(3,2,3)]))) (RL (0,[(1,0,2),(0,4,3)])))) (RN (RN (RN (RL (4,[(0,0,2)])) (RL (0,[(2,1,3)]))) (RN (RL (2,[(1,0,1)])) (RL (0,[(3,0,2)])))) (RN (RN (RL (0,[(0,1,2)])) (RL (0,[(3,0,1)]))) (RL (1,[(1,1,3),(0,4,0)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (0,[(3,2,3),(2,2,3)]))) (RN (RL (0,[(3,2,3),(3,4,1)])) (RL (0,[(3,0,3),(2,2,3),(3,5,1)])))) (RN (RN (RL (1,[(0,1,2),(2,1,3)])) (RL (0,[(3,0,3),(3,4,2)]))) (RL (0,[(3,0,3),(1,4,2)])))) (RN (RN (RN (RL (0,[(2,2,3),(3,4,1)])) (RL (0,[(0,1,2),(3,4,3)]))) (RN (RL (0,[(0,1,3),(1,4,2)])) (RL (1,[(1,1,3)])))) (RN (RN (RL (0,[(2,1,2),(0,1,3),(3,5,2)])) (RL (0,[(1,0,3),(2,4,1)]))) (RL (0,[(0,2,3),(1,2,3),(3,4,5)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(3,0,3)]))) (RN (RL (0,[(2,2,3),(0,1,3),(1,5,0)])) (RL (0,[(1,0,3),(0,4,2)])))) (RN (RN (RL (5,[(0,0,2)])) (RL (0,[(0,2,3),(1,4,0)]))) (RL (0,[(1,0,3),(0,1,3)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(2,1,3),(3,4,2)]))) (RN (RL (2,[(3,0,2)])) (RL (0,[(3,0,2),(3,4,3)])))) (RN (RN (RL (1,[(0,1,2)])) (RL (0,[(1,0,1),(0,4,2)]))) (RL (0,[(1,0,2)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (0,[(3,2,3),(0,4,1)]))) (RN (RL (0,[(2,1,2),(0,1,3)])) (RL (0,[(3,0,3),(0,2,3)])))) (RN (RN (RL (3,[(1,0,1)])) (RL (0,[(3,2,3),(1,4,0),(3,1,5)]))) (RL (0,[(0,1,3),(1,4,0)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(0,1,2),(2,1,2)]))) (RN (RL (1,[(0,1,2),(1,0,4)])) (RL (0,[(0,1,3),(2,0,4)])))) (RN (RN (RL (3,[(0,0,2)])) (RL (0,[(1,0,3),(0,4,1),(0,2,3)]))) (RL (1,[(0,1,2),(1,1,3),(0,5,0)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(0,1,3),(2,2,3)]))) (RN (RL (0,[(0,1,3),(3,4,2)])) (RL (2,[(1,0,1),(0,3,2)])))) (RN (RN (RL (1,[(0,1,3)])) (RL (0,[(0,2,3),(1,2,3)]))) (RL (0,[(0,2,3),(0,4,1)])))) (RN (RN (RN (RL (4,[(0,1,2)])) (RL (0,[(2,1,3),(0,2,3)]))) (RN (RL (0,[(3,0,2),(1,4,1)])) (RL (0,[(0,1,3),(1,4,0),(0,2,3)])))) (RN (RN (RL (4,[(2,0,2)])) (RL (0,[(1,0,1),(0,4,3)]))) (RL (2,[(3,0,2),(1,3,1)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (0,[(2,2,3)]))) (RN (RL (0,[(2,1,2)])) (RL (0,[(3,0,3),(2,2,3)])))) (RN (RN (RL (3,[(2,0,1)])) (RL (0,[(1,0,1),(2,4,2)]))) (RL (0,[(3,2,3),(3,4,0)])))) (RN (RN (RN (RL (2,[(0,0,2)])) (RL (0,[(2,1,2),(1,4,0)]))) (RL (0,[(0,1,3)]))) (RN (RN (RL (0,[(1,2,3)])) (RL (0,[(1,0,1)]))) (RL (0,[(1,0,3),(0,4,1)]))))))))
def s10_t : Tabs := (111,75,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RN (RN (RN (RL (18,16)) (RL (21,24))) (RL (12,24))) (RN (RL (27,29)) (RL (17,24)))) (RN (RN (RN (RL (5,3)) (RL (13,6))) (RL (18,3))) (RN (RL (23,29)) (RL (25,3))))) (RN (RN (RN (RN (RL (18,26)) (RL (14,6))) (RL (27,26))) (RN (RL (7,3)) (RL (7,6)))) (RN (RN (RL (17,3)) (RL (5,9))) (RN (RL (19,3)) (RL (12,0)))))) (RN (RN (RN (RN (RN (RL (17,16)) (RL (18,20))) (RL (22,2))) (RN (RL (14,28)) (RL (5,8)))) (RN (RN (RN (RL (21,29)) (RL (5,16))) (RL (7,9))) (RN (RL (25,11)) (RL (13,9))))) (RN (RN (RN (RN (RL (25,24)) (RL (13,3))) (RL (27,31))) (RN (RL (25,26)) (RL (25,16)))) (RN (RN (RL (12,10)) (RL (22,30))) (RN (RL (25,1)) (RL (5,29))))))) (RN (RN (RN (RN (RN (RN (RL (5,4)) (RL (22,16))) (RL (22,28))) (RN (RL (14,30)) (RL (18,10)))) (RN (RN (RN (RL (18,2)) (RL (7,11))) (RL (15,31))) (RN (RL (18,24)) (RL (14,10))))) (RN (RN (RN (RN (RL (22,6)) (RL (17,20))) (RL (12,9))) (RN (RL (25,9)) (RL (27,11)))) (RN (RN (RL (12,6)) (RL (21,1))) (RN (RL (12,20)) (RL (17,0)))))) (RN (RN (RN (RN (RN (RL (12,4)) (RL (12,11))) (RL (17,9))) (RN (RL (22,20)) (RL (25,8)))) (RN (RN (RL (12,8)) (RL (5,0))) (RN (RL (13,29)) (RL (23,3))))) (RN (RN (RN (RN (RL (5,6)) (RL (22,29))) (RL (21,3))) (RN (RL (21,20)) (RL (7,20)))) (RN (RN (RL (25,29)) (RL (5,1))) (RN (RL (18,6)) (RL (13,28)))))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0:=[([w0,w6,w13,w71],[15,17,3,28,6,2,13,78]),([w11,w6,w139,w1],[19,6,1,25,76,82,80]),([w8,w17,w66,w2],[25,14,17,2,6]),([w48,w6,w1,w71],[1,15,17,56,28,2,13,137]),([w272,w3,w26,w1],[9,19,13,15,76]),([w0,w6,w218,w1],[15,17,9,6,28,3,78])]
noncomputable def s10_G3x1:=[([w42,w7,w6,w9],[1,2,16,15,7,23,17,82,83]),([w8,w0,w66,w6],[2,17,14,19,9,6,83,78]),([w8,w45,w26,w1],[2,14,17,78,19]),([w8,w11,w19,w27],[1,3,2,9,19,6,13,10,14]),([w274,w19,w0,w2],[1,2,7,15,5,14])]
noncomputable def s10_G3x2:=[([w185,w6,w13,w1],[2,17,15,3,83]),([w42,w6,w13,w1],[2,17,15,3,83]),([w0,w6,w214,w1],[2,17,15,3,9,78]),([w17,w66,w6,w1],[2,15,25,56,19,13,78,137]),([w8,w90,w4,w31],[1,3,2,6,9,19,7,17,14]),([w19,w3,w27,w13],[9,10,3,2,20,17,1,77]),([w8,w136,w26,w1],[2,14,17,78,19]),([w0,w187,w6,w1],[2,17,15,13,9,10,78]),([w29,w3,w13,w37],[3,2,9,1,20,14,15,13]),([w8,w11,w29,w37],[1,19,2,3,10,9,8,14,79])]
noncomputable def s10_D3:=(BN (BL s10_G3x0) (BN (BL s10_G3x1) (BL s10_G3x2)))
set_option maxHeartbeats 0 in theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C3x1 : K true s10_T s10_t 2 s10_D2 s10_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C3x2 : K true s10_T s10_t 2 s10_D2 s10_G3x2 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LN (LL s10_B s10_W s10_I2 s10_C3x0) (LN (LL s10_B s10_W s10_I2 s10_C3x1) (LL s10_B s10_W s10_I2 s10_C3x2)))
noncomputable def s10_G4x0:=[([w0,w187,w3,w2,w1],[15,2,25,17,14,13,10,77,81,0]),([w63,w42,w6,w2,w1],[6,3,19,1,5,9,82,16,12,2,76]),([w67,w188,w3,w2,w1],[17,4,13,9,1,8,2,19,30,77,78,80]),([w159,w0,w4,w6,w1],[2,1,16,4,7,6,8,14,27,76,82]),([w11,w0,w6,w204,w1],[6,2,19,1,93,8,71,43,17,24,79]),([w11,w42,w6,w2,w1],[6,3,19,9,82,1,17,2,15,76]),([w179,w52,w3,w2,w1],[1,15,3,13,25,9,2,77,17,57,76]),([w129,w0,w4,w2,w1],[2,1,4,33,7,6,8,14,77,79,81,84,85]),([w57,w197,w3,w2,w1],[15,4,25,17,2,9,76,77,80,81])]
noncomputable def s10_G4x1:=[([w17,w4,w202,w2,w1],[2,1,5,28,3,18,9,51,86,30,80]),([w8,w17,w48,w2,w1],[25,4,1,17,15,13,6,2,40,77,0]),([w16,w45,w6,w2,w1],[13,19,2,9,99,3,17,83,77]),([w0,w4,w6,w213,w1],[2,1,16,4,7,6,8,15,26,13,76,78]),([w8,w16,w136,w2,w1],[25,14,2,17,13,9,3,78,83,0]),([w3,w201,w27,w2,w1],[1,9,5,6,13,2,43,77,19,76]),([w17,w48,w6,w1],[28,15,25,19,9,1,13,86,93,2,0]),([w81,w17,w0,w2,w1],[1,14,6,27,9,17,7,2,3,77,80]),([w81,w16,w0,w2,w1],[1,11,14,9,17,2,24,3,77]),([w322,w0,w4,w2,w1],[2,1,7,4,6,8,14,27,30,79,81,77,85])]
noncomputable def s10_G4x2:=[([w309,w0,w3,w2,w1],[15,2,7,25,6,13,9,10,14,77,78,79,85]),([w17,w66,w3,w2,w1],[25,14,15,2,19,1,56,77,134,78,0]),([w0,w4,w6,w215,w1],[1,3,11,4,6,28,23,15,9,79,78,76]),([w184,w0,w4,w6,w1],[1,3,11,4,18,22,26,23,15,78,76,79]),([w28,w66,w3,w2,w1],[15,14,17,25,9,2,77,105])]
noncomputable def s10_G4x3:=[([w17,w0,w87,w2,w1],[19,13,9,17,3,7,2,77,78]),([w16,w0,w87,w2,w1],[25,13,19,1,17,9,2,3,34,77]),([w29,w3,w87,w2,w1],[2,1,9,34,19,13,3,5,14,76,77,78]),([w0,w3,w87,w9,w1],[3,1,9,17,2,7,14,23,11,76,83]),([w0,w3,w9,w46,w12],[3,1,7,2,50,13,26,20,9,11,27,83]),([w42,w7,w6,w2,w1],[2,16,5,1,15,3,23,17,19,83,76,82,0]),([w42,w7,w3,w9,w2],[1,15,2,7,14,16,23,20,50,82,83,81,0]),([w8,w183,w0,w2,w1],[17,3,25,4,15,9,10,6,13,40,78]),([w8,w165,w0,w2,w1],[4,17,11,2,24,9,15,13,83,78])]
noncomputable def s10_G4x4:=[([w68,w0,w3,w2,w13],[2,7,9,14,6,1,15,77,76,78,80]),([w0,w3,w26,w209,w1],[15,2,19,13,9,25,26,86,84]),([w45,w3,w26,w2,w1],[1,15,19,13,9,55,86,116,80]),([w8,w0,w6,w13,w1],[3,17,14,2,83]),([w0,w3,w69,w395,w1],[15,2,7,13,19,9,89]),([w0,w3,w69,w46,w1],[15,2,7,9,17,14,76,77,80,79]),([w0,w3,w70,w46,w1],[3,9,13,7,2,1,26,83,76,82]),([w0,w3,w58,w46,w1],[3,9,17,7,2,26,20,14,11,76]),([w0,w3,w70,w396,w1],[3,9,13,19,7,83,26,1])]
noncomputable def s10_G4x5:=[([w0,w3,w209,w2,w1],[15,2,25,13,19,9,26,76,84]),([w0,w3,w26,w46,w1],[15,2,19,13,9,26,14,86,84]),([w0,w3,w367,w2,w1],[15,2,25,13,19,9,26,83,84,76]),([w185,w3,w2,w13,w1],[2,15,14,3,11,17,83,0]),([w42,w3,w2,w13,w1],[2,15,14,3,11,17,83,0])]
noncomputable def s10_G4x6:=[([w47,w0,w4,w2,w124],[3,1,6,10,11,2,8,7,26,76,77,78]),([w42,w4,w6,w9,w1],[1,16,4,7,2,9,15,6,18,82,83,0]),([w131,w57,w4,w2,w1],[1,12,3,11,6,23,26,13,31,79,77,80,81]),([w39,w0,w66,w3,w1],[2,14,25,15,17,9,56,19,13,78,76]),([w11,w171,w0,w6,w1],[6,2,19,1,21,82,8,38,15,3,93]),([w275,w0,w3,w2,w1],[19,13,15,9,14,23,73,76,84,82]),([w11,w0,w6,w1,w71],[3,28,1,17,15,14,43,75,2,93,76,0]),([w17,w48,w6,w2,w1],[28,13,7,9,76,2,19,4,78,80,77]),([w11,w42,w6,w1],[6,3,19,93,17,1,2,15,9,83,82,0]),([w258,w0,w3,w2,w1],[1,15,14,7,19,13,9,55,76])]
noncomputable def s10_G4x7:=[([w310,w0,w3,w2,w1],[15,2,7,19,13,9,84,76]),([w16,w4,w58,w31,w1],[1,6,22,7,23,3,14,2,5,79,80,77]),([w8,w16,w45,w2,w1],[25,14,13,2,17,9,15,3,83,78,0]),([w0,w4,w36,w58,w1],[1,3,6,4,22,5,23,9,77,79,78,81]),([w42,w4,w24,w2,w1],[1,2,4,10,3,18,8,14,19,82,76,83,81])]
noncomputable def s10_G4x8:=[([w0,w3,w2,w392,w1],[3,9,14,26,1,2,17,7,76]),([w0,w348,w3,w2,w1],[15,2,7,19,13,9,84,76]),([w0,w3,w2,w388,w1],[15,2,7,1,14,17,27,6,9,85]),([w302,w0,w3,w2,w1],[1,15,2,25,17,26,13,19,76]),([w11,w6,w27,w1,w12],[19,6,1,21,25,9,4,38,10,82,83,0]),([w4,w6,w139,w2,w1],[1,6,18,78,17,16,26,19,82,76,0]),([w0,w3,w58,w220,w1],[3,10,17,7,2,26,1,14,35,11,76]),([w0,w196,w6,w2,w1],[3,19,9,13,7,76,14,78,80,77]),([w0,w4,w36,w9,w225],[1,3,16,11,5,6,36,23,24,17,4,22]),([w0,w66,w3,w9,w2],[15,2,20,17,14,19,87,9,25,76]),([w81,w0,w6,w3,w1],[2,1,10,3,11,14,9,17,83])]
noncomputable def s10_G4x9:=[([w45,w3,w26,w1],[1,15,14,13,19,9,25,91,86,0]),([w18,w0,w66,w3,w2],[2,9,15,20,25,19,27,14,72,1,76,77]),([w257,w0,w3,w9,w1],[2,15,17,7,1,87,76]),([w3,w27,w87,w2,w1],[1,9,2,17,13,25,3,19,77,76]),([w0,w3,w2,w214,w1],[15,3,1,13,2,7,27,83,76,0]),([w0,w193,w6,w2,w1],[2,9,19,13,23,15,17,76,77,83]),([w156,w0,w6,w13,w1],[3,17,14,2,9,83,10]),([w19,w129,w0,w4,w2],[2,1,4,33,18,6,28,7,8,14,81,79]),([w8,w0,w66,w3,w2],[25,2,14,17,1,19,6,9,83,77,0]),([w100,w45,w3,w2,w1],[9,13,19,15,25,79,55,76,110,80])]
noncomputable def s10_G4x10:=[([w0,w3,w2,w218,w1],[15,24,6,28,14,17,7,84,77,76,79,0]),([w180,w92,w0,w2,w1],[2,14,5,7,9,117,23,83]),([w92,w0,w7,w2,w1],[9,2,14,5,7,1,17,23,10,81]),([w128,w0,w4,w36,w9],[3,1,11,5,6,36,21,4,23,81]),([w19,w0,w3,w2,w13],[2,7,9,20,19,15,76,83,1]),([w11,w29,w3,w1,w37],[2,1,3,21,19,4,8,20,15,135,79,0]),([w8,w29,w7,w2,w1],[2,14,5,7,117,19,23]),([w49,w22,w0,w7,w2],[2,20,14,5,7,1,33,23]),([w8,w0,w7,w26,w1],[2,14,3,1,81,19,7,26,117,0]),([w76,w0,w3,w2,w13],[9,10,2,14,3,1,15,49,76,83,78,80]),([w281,w0,w4,w3,w1],[5,2,4,1,3,10,30,20,8,77]),([w22,w0,w3,w9,w46],[2,7,26,20,1,83,17,11])]
noncomputable def s10_G4x11:=[([w49,w68,w0,w4,w2],[6,2,1,5,4,7,20,13,8,76,78]),([w8,w19,w0,w4,w31],[1,7,5,4,28,18,11,6,17,23,2,78]),([w8,w168,w19,w0,w2],[2,14,5,7,33,23,1,82,0]),([w8,w19,w30,w0,w2],[4,5,3,1,2,6,15,9,13,10,8,7]),([w17,w0,w6,w13,w1],[15,11,9,3,6,2,86,78,0]),([w16,w0,w6,w13,w1],[2,15,11,9,24,3,17,60,83,0]),([w8,w19,w50,w0,w4],[1,4,5,3,2,6,9,19,13,17,7,8]),([w6,w3,w27,w13,w1],[6,1,9,3,2,11,17,14,25,10,13,78,0]),([w8,w19,w4,w27,w2],[1,3,5,2,18,16,6,19,17,8,7,79,78,0]),([w76,w45,w3,w2,w1],[9,1,14,5,23,17,80,15,83]),([w8,w19,w0,w78,w2],[3,5,14,2,1,33,9,23,7,83,82])]
noncomputable def s10_G4x12:=[([w0,w3,w2,w13,w71],[15,24,14,28,6,1,7,13,77,76,0]),([w0,w3,w2,w389,w1],[15,24,6,28,14,17,7,43,84,77,85,79]),([w8,w90,w0,w4,w26],[3,1,2,4,18,6,19,13,10,8,14,79,81,0]),([w166,w0,w4,w6,w1],[1,2,18,22,4,3,9,11,8,15,76,132]),([w11,w19,w3,w27,w1],[1,2,3,21,19,11,25,20,14,97,79,0]),([w0,w7,w6,w9,w12],[2,1,16,14,7,23,9,17,10,15,27,82,83,0]),([w8,w129,w0,w4,w2],[3,1,4,6,16,10,33,2,8,7,14,79]),([w0,w3,w26,w370,w1],[15,2,14,3,11,9,1,6,10,13,78]),([w0,w3,w26,w13,w1],[15,2,14,3,11,9,1,6,10,13,78]),([w42,w3,w2,w46,w1],[2,15,19,26,1,3,83,17,50,76,82]),([w112,w4,w24,w2,w1],[1,2,4,18,5,3,8,13,6,82,76,77])]
noncomputable def s10_G4x13:=[([w8,w90,w0,w4,w2],[3,1,4,2,18,6,19,13,17,8,14,79,81,78,0]),([w0,w3,w2,w13,w147],[15,2,7,17,9,1,13,80,77,76]),([w0,w3,w69,w13,w1],[15,2,14,3,17,77,9,13]),([w29,w3,w2,w13,w1],[3,9,14,2,1,6,15,10,50,13,76,78,80]),([w0,w3,w2,w13,w37],[3,9,17,2,7,19,13,79,83,76]),([w0,w3,w2,w13,w145],[3,9,17,2,14,7,6,83,79,82,76]),([w0,w3,w70,w13,w1],[3,14,2,9,17,11,83]),([w57,w3,w2,w13,w1],[15,2,14,17,11,76,9,13]),([w4,w36,w139,w2,w1],[1,11,6,18,16,78,17,23,26,19,76])]
noncomputable def s10_G4x14:=[([w45,w3,w80,w2,w1],[1,14,9,25,15,13,91,17,80]),([w8,w19,w0,w7,w2],[2,14,7,1,33,15,9,18,23,26,83,82,81]),([w29,w3,w121,w2,w1],[3,9,5,2,14,1,6,10,13,80,76]),([w0,w3,w121,w2,w37],[3,9,5,2,1,19,7,43,13,83,76]),([w0,w66,w14,w3,w2],[2,25,1,14,15,19,9,83,17,77]),([w0,w3,w366,w2,w1],[15,2,11,14,24,9,13,1,6,19,77]),([w29,w6,w3,w13,w1],[3,2,14,9,6,1,15,10,13,135,77,0]),([w0,w6,w3,w13,w37],[2,3,1,11,20,17,34,14,13,76,83,0]),([w0,w84,w3,w13,w1],[2,14,15,3,1,10,9,83,76,77])]
noncomputable def s10_G4x15:=[([w350,w3,w85,w2,w1],[1,9,14,25,7,15,27,17,83,82]),([w0,w6,w13,w222,w1],[2,17,14,3,9,15,1,10,83,0]),([w0,w6,w13,w1,w12],[2,17,14,3,9,15,98,83,0]),([w0,w3,w85,w2,w13],[15,2,1,14,3,6,9,7,17,83,76,82]),([w19,w0,w3,w121,w2],[2,7,1,19,9,15,76,83])]
noncomputable def s10_G4x16:=[([w0,w4,w6,w9,w71],[1,3,16,4,7,6,23,2,15,26,28,18,76]),([w8,w29,w19,w4,w2],[3,1,4,5,2,6,9,19,8,7,13,10]),([w8,w63,w19,w0,w2],[1,2,4,5,7,9,19,6,8,83,82])]
noncomputable def s10_G4x17:=[([w11,w0,w6,w1,w107],[2,1,17,15,3,8,14,13,60,9,6,76]),([w4,w36,w80,w2,w1],[2,1,11,24,29,3,22,23,26,80,76,78]),([w8,w0,w93,w4,w6],[3,1,4,11,2,6,9,19,8,26,14,83]),([w0,w4,w365,w2,w1],[2,1,4,10,3,18,8,132,14,85,79,81]),([w8,w0,w48,w6,w1],[4,17,9,10,1,13,93,83,0]),([w8,w11,w6,w27,w1],[1,3,2,17,10,9,43,6,25,13,4,79,97,82,0]),([w8,w11,w29,w6,w1],[1,2,3,4,10,9,43,15,6,14,13,17,79,82,0]),([w8,w11,w0,w6,w37],[19,2,1,3,17,9,79,8,34,4,83,82,0]),([w8,w11,w19,w0,w2],[2,7,1,15,17,9,6,82,8,14,79]),([w8,w11,w0,w84,w1],[2,1,17,4,3,83,9,8,10,82])]
noncomputable def s10_G4x18:=[([w319,w0,w3,w2,w1],[15,2,7,1,19,13,9,76,6]),([w90,w4,w3,w31,w1],[1,2,3,12,18,9,14,19,76,80,78,79,0]),([w0,w4,w6,w217,w1],[2,1,11,4,7,6,8,14,26,13,76,78]),([w0,w3,w378,w2,w1],[3,9,17,2,25,1,6,19,7,76]),([w8,w4,w26,w31,w1],[1,12,10,3,7,2,17,8,13,78,80,79,0]),([w19,w0,w6,w3,w13],[2,19,1,3,11,14,15,76,83,0]),([w11,w110,w0,w2,w1],[32,2,1,11,4,20,8,83,7,82,80,77])]
noncomputable def s10_G4x19:=[([w101,w0,w4,w24,w1],[2,1,7,5,4,12,10,8,13,80,78]),([w0,w4,w24,w69,w1],[2,1,7,10,5,8,43,13,76,79,81,80]),([w8,w81,w0,w6,w1],[3,14,17,2,10,83,82]),([w8,w29,w63,w2,w1],[2,1,7,4,5,9,12,6,13,10,82]),([w8,w29,w4,w2,w37],[2,1,18,7,10,5,19,8,13,4,79,0]),([w15,w42,w4,w6,w1],[3,1,16,2,4,11,6,9,15,19,18,83,82]),([w74,w0,w4,w24,w1],[2,1,7,5,4,12,10,8,9,13,6]),([w0,w4,w24,w70,w1],[2,1,7,10,5,8,82,13,76,83,81,79]),([w271,w4,w24,w2,w1],[1,3,12,4,10,5,2,8,13,76,80,78])]
noncomputable def s10_G4x20:=[([w181,w0,w4,w6,w1],[1,4,11,2,3,10,9,8,15,13,78,76,79]),([w0,w66,w6,w3,w1],[2,14,9,25,19,1,56,13,15,78,76,0]),([w8,w11,w29,w2,w1],[2,7,1,15,10,27,9,6,14,79,82]),([w81,w39,w0,w3,w1],[20,2,3,6,1,10,9,76]),([w8,w29,w78,w2,w1],[2,5,14,7,13,19,23,10,78,80])]
noncomputable def s10_G4x21:=[([w48,w3,w2,w1,w71],[1,15,4,17,25,56,28,80,134,77,0]),([w8,w163,w0,w26,w1],[2,1,4,11,3,9,15,6,8,14,13,10]),([w8,w0,w78,w26,w1],[3,14,2,1,10,81,19,7,26,13,80,0]),([w8,w11,w0,w26,w1],[2,1,4,17,3,9,15,6,8,14,13,10]),([w296,w92,w0,w2,w1],[2,14,10,5,7,1,23,13,12,85,83]),([w11,w92,w0,w2,w1],[2,10,7,1,27,9,8,14,79,76,83]),([w8,w11,w19,w0,w6],[2,1,19,3,4,9,6,8,14,17,79,83,82,0])]
noncomputable def s10_G4x22:=[([w8,w0,w4,w26,w226],[3,1,18,2,5,11,10,19,8,13,4,79]),([w0,w4,w24,w26,w1],[2,1,4,10,5,3,8,43,13,76,80,78,79]),([w16,w4,w36,w9,w1],[1,7,2,6,5,36,23,3,15,24,18,79,78,77]),([w49,w16,w4,w31,w1],[6,22,1,5,2,21,23,7,3,77,80]),([w20,w4,w36,w9,w1],[1,2,16,87,23,9,26,6,18,76]),([w100,w0,w4,w24,w1],[2,4,1,5,3,12,10,8,13,76,80,78]),([w0,w4,w6,w210,w1],[2,1,10,16,3,4,8,14,13,12,82,76]),([w4,w24,w205,w2,w1],[1,4,10,3,5,2,9,8,13,6,77,76,79])]
noncomputable def s10_D4:=(BN (BN (BN (BN (BL s10_G4x0) (BN (BL s10_G4x1) (BL s10_G4x2))) (BN (BL s10_G4x3) (BN (BL s10_G4x4) (BL s10_G4x5)))) (BN (BN (BL s10_G4x6) (BN (BL s10_G4x7) (BL s10_G4x8))) (BL s10_G4x9))) (BN (BN (BL s10_G4x10) (BN (BL s10_G4x11) (BN (BL s10_G4x12) (BL s10_G4x13)))) (BN (BN (BL s10_G4x14) (BL s10_G4x15)) (BN (BN (BN (BL s10_G4x16) (BL s10_G4x17)) (BL s10_G4x18)) (BN (BN (BL s10_G4x19) (BL s10_G4x20)) (BN (BL s10_G4x21) (BL s10_G4x22)))))))
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x1 : K true s10_T s10_t 3 s10_D3 s10_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x2 : K true s10_T s10_t 3 s10_D3 s10_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x3 : K true s10_T s10_t 3 s10_D3 s10_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x4 : K true s10_T s10_t 3 s10_D3 s10_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x5 : K true s10_T s10_t 3 s10_D3 s10_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x6 : K true s10_T s10_t 3 s10_D3 s10_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x7 : K true s10_T s10_t 3 s10_D3 s10_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x8 : K true s10_T s10_t 3 s10_D3 s10_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x9 : K true s10_T s10_t 3 s10_D3 s10_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x10 : K true s10_T s10_t 3 s10_D3 s10_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x11 : K true s10_T s10_t 3 s10_D3 s10_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x12 : K true s10_T s10_t 3 s10_D3 s10_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x13 : K true s10_T s10_t 3 s10_D3 s10_G4x13 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x14 : K true s10_T s10_t 3 s10_D3 s10_G4x14 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x15 : K true s10_T s10_t 3 s10_D3 s10_G4x15 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x16 : K true s10_T s10_t 3 s10_D3 s10_G4x16 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x17 : K true s10_T s10_t 3 s10_D3 s10_G4x17 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x18 : K true s10_T s10_t 3 s10_D3 s10_G4x18 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x19 : K true s10_T s10_t 3 s10_D3 s10_G4x19 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x20 : K true s10_T s10_t 3 s10_D3 s10_G4x20 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x21 : K true s10_T s10_t 3 s10_D3 s10_G4x21 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C4x22 : K true s10_T s10_t 3 s10_D3 s10_G4x22 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LN (LN (LN (LN (LL s10_B s10_W s10_I3 s10_C4x0) (LN (LL s10_B s10_W s10_I3 s10_C4x1) (LL s10_B s10_W s10_I3 s10_C4x2))) (LN (LL s10_B s10_W s10_I3 s10_C4x3) (LN (LL s10_B s10_W s10_I3 s10_C4x4) (LL s10_B s10_W s10_I3 s10_C4x5)))) (LN (LN (LL s10_B s10_W s10_I3 s10_C4x6) (LN (LL s10_B s10_W s10_I3 s10_C4x7) (LL s10_B s10_W s10_I3 s10_C4x8))) (LL s10_B s10_W s10_I3 s10_C4x9))) (LN (LN (LL s10_B s10_W s10_I3 s10_C4x10) (LN (LL s10_B s10_W s10_I3 s10_C4x11) (LN (LL s10_B s10_W s10_I3 s10_C4x12) (LL s10_B s10_W s10_I3 s10_C4x13)))) (LN (LN (LL s10_B s10_W s10_I3 s10_C4x14) (LL s10_B s10_W s10_I3 s10_C4x15)) (LN (LN (LN (LL s10_B s10_W s10_I3 s10_C4x16) (LL s10_B s10_W s10_I3 s10_C4x17)) (LL s10_B s10_W s10_I3 s10_C4x18)) (LN (LN (LL s10_B s10_W s10_I3 s10_C4x19) (LL s10_B s10_W s10_I3 s10_C4x20)) (LN (LL s10_B s10_W s10_I3 s10_C4x21) (LL s10_B s10_W s10_I3 s10_C4x22)))))))
noncomputable def s10_G5x0:=[([w0,w94,w14,w3,w2,w1],[3,25,14,2,1,9,78,13,17,6,15,32,10,77,80]),([w8,w294,w0,w3,w2,w1],[2,25,3,14,1,17,13,15,6,10,5,40,89,78]),([w17,w0,w4,w58,w2,w1],[1,6,22,16,21,3,7,2,23,14,4,5,77,80]),([w17,w0,w4,w24,w2,w1],[4,10,28,1,3,5,76,2,77,23,7,80,90,0]),([w0,w7,w3,w26,w2,w1],[2,9,1,19,13,15,80,86,78,0]),([w16,w0,w4,w58,w2,w1],[1,6,22,39,2,4,3,9,79,8,14,5,77,80,0]),([w16,w0,w4,w24,w2,w1],[4,10,1,22,2,5,18,3,16,8,65,76,77,80,90,0]),([w0,w4,w79,w3,w31,w1],[1,7,21,6,22,12,4,5,23,16,47,18,77,80,79]),([w253,w0,w4,w3,w9,w1],[1,16,12,7,4,6,36,79,76,14,23,9,26]),([w8,w113,w0,w4,w2,w1],[1,2,7,11,12,10,20,22,79,15,78,35,8,26,81]),([w181,w0,w4,w3,w2,w1],[16,2,1,11,10,12,4,3,8,15,14,13,76,85,79,81,0]),([w20,w0,w4,w24,w2,w1],[16,4,1,2,10,18,105,80,3,22,8,41,14,90,78,0]),([w28,w0,w4,w24,w2,w1],[21,4,1,3,10,5,2,84,22,23,7,52,19,76,90,77,81,0]),([w8,w11,w0,w14,w2,w1],[2,11,4,1,24,20,82,9,15,8,13,10]),([w8,w19,w0,w4,w2,w1],[3,1,4,5,2,106,12,18,16,10,7,0])]
noncomputable def s10_G5x1:=[([w0,w3,w2,w391,w1],[15,3,14,26,17,7,13,1,2,76,175,87]),([w8,w30,w0,w14,w2,w1],[4,25,1,24,2,20,15,9,78,8,14,13,10]),([w163,w0,w3,w26,w1],[86,6,53,15,1,19,88,11,4,2,10,80,0]),([w11,w0,w3,w26,w1],[86,6,53,15,1,19,88,11,4,2,10,80,0]),([w47,w0,w4,w6,w2,w1],[2,1,10,28,7,86,76,9,8,26,78,79,94]),([w8,w81,w0,w3,w2,w1],[3,11,2,14,1,17,10,9,83,35,82,0]),([w8,w15,w0,w4,w6,w1],[3,1,2,16,4,9,18,11,10,8,14,27,54,76,98,82,0]),([w8,w0,w4,w85,w2,w1],[2,1,4,11,3,82,12,17,27]),([w0,w4,w24,w14,w2,w1],[2,1,12,4,24,5,20,10,82,8,7,13,18,76,0]),([w15,w42,w4,w3,w2,w1],[3,12,1,2,4,18,81,6,8,15,14,19,83,76,82,0]),([w67,w126,w0,w3,w2,w1],[17,6,4,21,7,29,80,79,13,12,30,76,92,0])]
noncomputable def s10_G5x2:=[([w255,w0,w3,w69,w1],[87,88,15,1,21,17,8,2,6,80,76,79,0]),([w11,w0,w3,w69,w1],[87,88,15,1,21,17,8,2,6,80,76,79,0]),([w0,w7,w3,w69,w2,w1],[2,9,7,1,19,15,87,23,81,80,78,130,0]),([w0,w48,w6,w3,w2,w1],[13,19,8,1,9,76,80,77,78,83,0]),([w18,w0,w48,w3,w2,w1],[9,15,8,13,76,6,79,4,80,77,81,0]),([w0,w3,w2,w13,w222,w1],[3,11,2,10,14,17,83,66,9,1,77,76,0]),([w0,w3,w2,w13,w1,w12],[3,14,2,11,17,83,1,32,9,96,77,76,0]),([w11,w29,w3,w2,w1],[99,6,21,2,88,3,1,4,10,82,80,79,0]),([w11,w0,w3,w70,w1],[88,6,3,19,21,17,2,11,1,83,8,79,82,76,0]),([w11,w57,w3,w2,w1],[88,53,6,19,15,21,3,11,1,4,17,80,110,76,0]),([w0,w7,w3,w70,w2,w1],[3,9,1,16,13,19,7,83,23,82,122,0]),([w0,w7,w3,w58,w2,w1],[2,9,7,1,16,14,81,23,20,6,76,82,0]),([w254,w0,w3,w70,w1],[88,6,3,19,21,17,2,11,1,83,8,79,85,76,0])]
noncomputable def s10_G5x3:=[([w30,w0,w79,w3,w2,w1],[1,3,9,4,13,6,5,8,15,2,7,17,25,18,80,77]),([w109,w30,w0,w3,w2,w1],[1,3,25,13,6,9,12,4,18,8,20,26,2,7,17,27,80,77]),([w30,w0,w6,w3,w9,w1],[1,2,6,5,4,7,9,13,8,76,14,20,30,78,87]),([w18,w30,w0,w3,w9,w1],[9,1,2,7,17,4,76,14,12,8,15,26,6,87]),([w18,w179,w0,w3,w2,w1],[2,9,15,1,13,76,14,8,3,17,80,0]),([w18,w30,w52,w3,w2,w1],[1,9,3,12,13,25,6,27,8,15,26,2,57,87,84,76,0]),([w18,w30,w57,w3,w2,w1],[9,1,12,6,13,25,4,18,8,15,26,2,57,80,110,77,76]),([w8,w0,w93,w4,w3,w2],[3,1,11,2,4,16,10,6,18,12,8,20,14,83,77,0]),([w4,w6,w36,w27,w2,w1],[1,6,18,3,78,86,184,45]),([w29,w63,w3,w2,w1],[88,10,3,5,1,2,12,4,116,79,82,76,0]),([w0,w328,w6,w3,w2,w1],[19,13,8,1,23,88,76,77]),([w112,w4,w3,w9,w2,w1],[1,3,21,16,2,4,6,8,14,13,18,77,81,76,78,82]),([w52,w4,w3,w9,w1],[87,1,37,2,6,5,11,10,20,79,81,22]),([w57,w52,w4,w3,w2,w1],[12,1,11,6,16,79,77,80,9,26,13,31,81,124,110,78,0]),([w18,w291,w52,w3,w2,w1],[9,25,13,6,15,20,3,27,8,1,26,2,57,110,87,76,0]),([w57,w115,w3,w2,w1],[37,15,11,6,1,5,16,29,110,4,79,81,83,78,131]),([w18,w292,w57,w3,w2,w1],[9,1,12,6,13,25,4,18,8,15,26,2,57,80,110,77,76]),([w57,w0,w115,w3,w2,w1],[15,11,6,1,16,4,29,110,79,100,78,80,0]),([w18,w0,w197,w3,w2,w1],[9,15,8,13,76,6,79,100,4,77,81,0])]
noncomputable def s10_G5x4:=[([w74,w30,w0,w3,w2,w1],[9,13,12,1,2,7,27,6,4,8,15,34,25,89,80]),([w0,w3,w9,w2,w393,w1],[3,9,17,7,1,2,76,26,13]),([w0,w4,w3,w375,w2,w1],[2,1,12,11,6,5,16,8,77,24,9,13,31,81,85]),([w308,w0,w4,w3,w2,w1],[2,1,7,4,5,12,20,28,10,8,6,35,77,81]),([w298,w0,w4,w3,w2,w1],[2,1,7,4,5,10,18,20,12,8,13,77,85]),([w0,w4,w6,w199,w2,w1],[3,22,1,12,32,86,78,23,15,9,26,76,81,79]),([w18,w0,w4,w104,w2,w1],[12,2,1,11,6,5,81,4,18,8,24,58,13,31,77,78,119,79]),([w47,w0,w4,w9,w2,w1],[3,1,16,12,7,4,10,2,9,8,14,13,5,22,36,79,77,94]),([w0,w4,w3,w202,w2,w1],[2,1,21,5,18,22,86,8,45,30,84,85,76,0]),([w280,w0,w4,w3,w2,w1],[2,1,7,11,6,22,5,20,12,8,81]),([w22,w52,w4,w3,w2,w1],[3,1,5,11,20,28,6,12,82,10,81])]
noncomputable def s10_G5x5:=[([w11,w17,w0,w6,w1],[86,6,28,15,1,93,21,11,3,14,2,118,0]),([w17,w4,w6,w27,w2,w1],[28,6,1,48,3,78,9,2,45,68,23,26,86]),([w17,w0,w4,w6,w9,w1],[1,4,6,5,21,3,36,2,23,38,7,15,30,18,76,78,86,0]),([w11,w16,w0,w6,w1],[6,86,93,19,21,15,11,8,14,1,3,17,27,83,118,0]),([w16,w4,w6,w27,w2,w1],[22,1,6,21,2,93,18,97,86,78]),([w16,w63,w0,w6,w2,w1],[22,6,1,2,5,21,12,3,16,8,51,19,76,83,80,77]),([w16,w0,w4,w6,w9,w1],[1,6,5,2,4,21,3,16,46,8,65,24,15,13,30,18,83,76,87,0]),([w8,w0,w48,w3,w2,w1],[25,4,17,8,1,13,9,10,40,77,83,80,78,0]),([w0,w355,w3,w2,w13,w1],[2,14,7,11,15,24,9,17,83,66,1,6,10]),([w11,w6,w3,w27,w1],[6,86,1,19,21,2,10,3,11,79,25,17,78,82,97,80,0]),([w0,w7,w3,w9,w2,w12],[2,1,7,14,16,13,23,20,10,33,9,27,82,83,81,76,0]),([w8,w0,w136,w3,w2,w1],[25,14,23,1,17,13,91,9,5,77,83,0])]
noncomputable def s10_G5x6:=[([w8,w11,w17,w0,w2,w1],[1,11,4,15,10,17,3,27,6,14,2,46,77,0]),([w8,w11,w16,w0,w2,w1],[1,11,4,10,27,15,17,21,8,14,3,77,83,0]),([w0,w7,w6,w2,w1,w12],[2,5,16,7,1,9,19,23,17,33,15,83,113,91,82,76,0]),([w8,w0,w4,w80,w2,w1],[2,1,5,4,24,12,78,8,11,17,39,13,29,80]),([w50,w0,w4,w3,w97,w1],[1,12,5,4,3,2,6,76,8,9,35,80,79,78]),([w81,w0,w3,w2,w1],[3,1,17,11,27,6,2,9,14,77,7,85,0]),([w110,w0,w4,w14,w2,w1],[2,1,11,4,24,20,82,33])]
noncomputable def s10_G5x7:=[([w0,w3,w87,w2,w1],[3,9,34,19,13,17,37,2,76,25,5,79,84,77,85,101,0]),([w0,w6,w3,w87,w2,w1],[2,13,19,76,3,23,78,9,83,0]),([w68,w47,w0,w4,w2,w1],[1,4,2,5,7,94,28,12,8,81,77]),([w8,w0,w3,w2,w46,w1],[3,26,1,2,17,13,7,27,9,82,34,40,83,76,0]),([w22,w0,w3,w2,w46,w1],[3,26,1,2,83,7,19,17,13,9,40,82,0]),([w15,w0,w4,w77,w3,w1],[2,1,3,11,5,54,20,8,27,4,81,12,79]),([w68,w0,w7,w3,w2,w1],[14,2,5,9,7,1,80,23,28,40,81,77,78]),([w7,w6,w3,w27,w2,w1],[1,13,19,2,5,9,3,23,6,16,11,43,121,78,76,80,0]),([w128,w0,w4,w36,w2,w1],[1,3,11,21,18,12,28,6,23,7,26,46,78,77,93,81,76,0])]
noncomputable def s10_G5x8:=[([w15,w113,w0,w4,w3,w1],[3,20,2,5,18,1,22,4,78,8,79,77,81]),([w39,w0,w3,w13,w1],[2,3,14,11,15,17,20,6,1,10,103,9,76,101]),([w0,w45,w3,w9,w2,w1],[15,17,14,23,13,87,76,9,41,25,92,80,81,0]),([w295,w68,w0,w3,w2,w1],[2,14,9,5,7,1,23,80,16,28,40,78,77]),([w35,w17,w4,w6,w2,w1],[1,2,28,3,12,5,22,24,23,7,9,51,42,36,78,86,80,0]),([w8,w17,w0,w7,w2,w1],[5,16,3,14,94,11,19,2,17,13,40,23,77,117]),([w8,w16,w0,w7,w2,w1],[5,2,14,39,24,117,9,3,17,13,11,83,0]),([w0,w3,w9,w46,w1],[15,3,17,1,50,7,14,2,26,76,87,11,83,0])]
noncomputable def s10_G5x9:=[([w8,w16,w4,w2,w31,w1],[1,11,22,10,12,24,7,21,2,23,3,25,8,78,80,0]),([w8,w268,w0,w4,w2,w1],[2,1,4,5,24,39,10,78,9,48,17,8,11,13]),([w50,w0,w4,w24,w3,w1],[1,10,4,5,3,2,18,20,76,8,80]),([w4,w6,w27,w2,w1,w12],[1,6,18,21,78,17,16,26,19,9,38,10,82,83,97,0]),([w63,w0,w6,w2,w1,w12],[2,1,6,19,21,7,82,8,16,12,10,76,88,0]),([w0,w4,w79,w2,w1,w12],[2,1,4,7,12,21,16,33,6,8,14,11,18,10,78,82,0]),([w42,w4,w6,w2,w1],[3,1,6,16,5,12,82,18,2,78,19,76,0]),([w0,w4,w6,w9,w1,w12],[2,1,16,4,7,21,8,14,6,12,18,10,82,83,76,0]),([w8,w0,w3,w2,w220,w1],[3,26,1,2,17,10,7,82,15,34,35,27,83,76,0]),([w49,w22,w0,w4,w2,w1],[2,20,5,4,7,1,6,18,10,8,78,0])]
noncomputable def s10_G5x10:=[([w8,w0,w3,w2,w143,w1],[3,26,1,2,14,7,13,17,9,6,40,4,10,76,78,0]),([w39,w0,w93,w4,w3,w1],[3,20,2,4,12,11,16,1,8,26,19,18,79,76]),([w0,w7,w3,w69,w1],[87,39,37,2,9,5,19,1,13,80,83,78,81,0]),([w0,w48,w6,w3,w1],[88,13,19,25,9,8,1,86,4,76,0]),([w11,w29,w6,w3,w1],[6,88,19,3,21,1,2,4,79,116,14,15,10,82,77,0]),([w11,w0,w6,w2,w1,w12],[2,6,19,21,7,1,82,8,17,15,10,76,88,0]),([w11,w0,w84,w3,w1],[88,10,3,15,1,2,4,83,79,8,76,82,77,0]),([w0,w45,w6,w3,w2,w1],[19,13,23,1,9,5,76,86,80,82,83,0]),([w29,w7,w3,w2,w1],[99,91,13,5,2,14,37,1,9,80,0]),([w0,w7,w3,w70,w1],[91,3,9,13,1,19,83,16,7,81,23,26,82,0]),([w57,w7,w3,w2,w1],[105,9,2,1,13,37,39,14,5,80,19,78])]
noncomputable def s10_G5x11:=[([w0,w6,w3,w201,w2,w1],[2,13,19,76,3,8,78,14,9,80,0]),([w30,w6,w3,w27,w2,w1],[1,6,18,9,5,78,13,8,121,17,76,0]),([w63,w17,w0,w6,w2,w1],[6,28,3,1,93,76,9,23,2,7,4,79,77]),([w109,w17,w0,w4,w2,w1],[1,16,3,6,21,22,7,77,80,4,18,2,23,26,11]),([w8,w47,w0,w4,w2,w1],[5,1,2,4,7,94,16,8,13,78,77]),([w0,w7,w3,w26,w1],[86,19,13,2,1,15,14,91,26,80,81,0]),([w109,w16,w0,w4,w2,w1],[1,6,22,2,11,39,5,59,4,18,3,9,8,77,80,79]),([w8,w0,w4,w36,w2,w1],[5,3,16,1,22,11,10,78,77,12,23,17,46,93,76,0]),([w0,w4,w104,w9,w2,w1],[2,1,58,16,4,6,87,8,14,5,18,30,78,119,79]),([w307,w47,w0,w4,w2,w1],[10,3,1,22,48,7,4,5,2,9,61,6,8,14,76,77,94]),([w11,w39,w0,w14,w3,w1],[20,3,1,2,10,11,4,24,83,8,21,17]),([w4,w3,w27,w9,w1],[87,39,2,21,1,6,5,10,79,20,14,18,76,183,78,81,109]),([w266,w6,w3,w27,w2,w1],[6,19,9,5,1,17,88,43,13,76,78,82,121,83,0]),([w171,w0,w4,w6,w2,w1],[2,1,18,6,21,7,82,12,38,19,78,76,0]),([w0,w4,w3,w210,w2,w1],[2,1,4,10,16,3,18,8,7,20,14,13,76,79,85,0]),([w18,w131,w52,w4,w2,w1],[1,12,3,6,11,140,79,22,2,7,29,13,31,87,81,0]),([w18,w164,w52,w4,w2,w1],[1,12,2,11,6,5,79,161,22,3,24,13,31,87,78,81]),([w18,w131,w0,w4,w2,w1],[12,3,1,6,11,140,79,22,7,29,13,31,87,81,0]),([w18,w164,w0,w4,w2,w1],[12,2,1,11,6,5,79,4,18,58,8,24,13,31,77,78,82,81])]
noncomputable def s10_G5x12:=[([w11,w17,w0,w6,w2,w1],[6,28,3,1,7,76,79,9,2,4,118,77,80,0]),([w8,w17,w186,w4,w2,w1],[1,5,4,2,10,3,78,68,24,17,11,23,13,81,77]),([w11,w16,w0,w6,w2,w1],[6,27,2,21,1,19,93,8,3,17,51,76,83,118,77]),([w76,w92,w0,w4,w2,w1],[3,1,4,5,2,12,94,8,49,27,78,0]),([w0,w354,w3,w2,w1],[1,9,5,13,19,17,77,80,14,78]),([w18,w20,w0,w7,w3,w2],[15,2,1,16,11,5,27,18,14,13,41,20,81,77,80,100]),([w19,w0,w4,w24,w2,w1],[2,1,4,5,7,12,18,10,8,9,19,76,90,81,106])]
noncomputable def s10_G5x13:=[([w0,w4,w3,w9,w2,w71],[1,3,12,6,7,16,4,23,2,15,28,14,18,76,80,81,0]),([w11,w0,w3,w2,w1,w107],[2,15,7,1,4,17,29,27,8,80,76,78,79,0]),([w0,w4,w3,w58,w31,w1],[1,16,6,22,7,4,79,23,9,14,5,80,76,0]),([w325,w0,w3,w2,w13,w1],[9,14,11,17,2,77,3,15,6,84]),([w251,w0,w3,w2,w13,w1],[15,14,6,9,11,17,77,2,1,76,0]),([w8,w11,w0,w6,w3,w1],[3,1,2,11,4,82,10,21,8,17,83,0])]
noncomputable def s10_G5x14:=[([w0,w4,w6,w2,w1,w71],[3,1,16,5,12,28,21,78,23,7,42,76,80,0]),([w11,w68,w0,w3,w2,w1],[2,15,7,1,4,28,21,8,17,46,11,80,77,79,76,0]),([w0,w4,w6,w204,w2,w1],[2,1,6,18,21,78,16,8,51,24,17,26,13,76,0]),([w0,w4,w36,w9,w1],[87,4,1,16,3,6,5,169,76,7,78,0]),([w100,w0,w7,w3,w2,w1],[9,2,11,1,19,13,15,80,25,76,107,78,0]),([w8,w4,w3,w27,w2,w1],[2,1,11,3,5,10,22,78,21,97,109,79,82]),([w0,w4,w14,w3,w2,w97],[2,1,4,10,20,7,5,6,8,24,35,32,76,82]),([w74,w0,w4,w2,w1,w12],[7,1,2,12,21,33,6,4,8,34,11,10,83,82]),([w0,w4,w24,w2,w1,w12],[2,1,4,7,5,18,8,19,6,10,82,76,83,90,79,0])]
noncomputable def s10_G5x15:=[([w30,w0,w3,w58,w2,w1],[13,9,1,3,17,7,4,6,8,20,14,2,25,30,76,80,78]),([w8,w17,w0,w78,w2,w1],[5,16,3,14,10,22,12,11,19,2,17,46,23,77,78,80]),([w8,w16,w0,w78,w2,w1],[5,24,14,39,2,22,10,48,3,17,11,78,80,83,0]),([w0,w4,w3,w2,w217,w1],[2,1,7,4,6,16,76,8,20,14,13,12,32,30,81,85,0]),([w11,w0,w6,w1,w12],[2,88,6,19,17,21,1,3,4,83,8,15,10,82,98,0]),([w0,w343,w3,w2,w1],[91,26,3,14,9,39,76,2,83,85,77])]
noncomputable def s10_G5x16:=[([w101,w0,w7,w3,w2,w1],[2,9,7,1,13,19,15,23,25,11,80,76,78,0]),([w4,w3,w26,w31,w1],[86,10,18,1,2,12,3,7,80,78,79,0]),([w243,w0,w4,w36,w2,w1],[5,1,3,16,6,22,11,93,12,18,23,24,17,46,77,0]),([w316,w47,w0,w4,w2,w1],[28,10,3,1,48,5,86,4,2,9,45,8,94,76]),([w18,w47,w0,w4,w2,w1],[12,1,2,7,11,10,79,4,22,9,8,26,13,31,77,94,81]),([w0,w48,w3,w9,w2,w1],[15,17,4,8,13,76,9,80,77,6,25,79,81,0]),([w74,w0,w7,w3,w2,w1],[2,15,7,1,13,9,27,14,23,20,34,11,6,33,77,107]),([w0,w78,w3,w58,w2,w1],[2,1,7,16,48,14,81,23,9,13,6,76,82,0]),([w0,w188,w3,w9,w2,w1],[12,17,8,13,76,9,79,6,92,25,77,0])]
noncomputable def s10_G5x17:=[([w8,w35,w17,w4,w2,w1],[5,1,4,2,29,78,24,3,23,17,11,13,77,80,81]),([w166,w0,w4,w3,w2,w1],[2,1,4,18,12,22,3,99,8,15,14,29,78,85,0]),([w263,w0,w4,w3,w2,w1],[12,1,3,18,21,29,7,4,23,14,13,76,84,85]),([w35,w0,w4,w3,w2,w124],[1,12,11,5,2,16,6,10,8,15,4,77,80,81,76,78,0]),([w18,w0,w45,w3,w2,w1],[9,15,23,13,5,76,80,77,14,25,41,17,79,100,81])]
noncomputable def s10_G5x18:=[([w51,w45,w3,w2,w1],[17,27,9,1,19,5,14,23,77,76,80,78,83,0]),([w17,w0,w3,w2,w13,w1],[14,11,6,1,15,77,2,10,78,0]),([w16,w0,w3,w2,w13,w1],[14,29,1,15,2,11,24,83,3,77,76,0]),([w20,w0,w3,w2,w13,w1],[9,14,11,17,77,15,3,6,84]),([w28,w0,w3,w2,w13,w1],[15,14,17,11,9,77,1,2,6,76,0]),([w29,w7,w6,w3,w2,w1],[2,1,13,19,5,9,23,3,6,15,14,43,116,76,78,77,0]),([w0,w7,w79,w3,w2,w1],[2,1,15,7,14,5,23,20,6,16,11,19,33,13,77,80]),([w0,w7,w6,w3,w9,w1],[2,1,14,7,9,5,13,76,23,20,6,82,87,81,0]),([w0,w7,w84,w3,w2,w1],[15,2,1,13,19,9,7,23,83,26,82,80,77,107])]
noncomputable def s10_G5x19:=[([w8,w19,w0,w4,w3,w2],[3,1,4,5,2,10,20,6,18,19,12,83,8,7]),([w311,w0,w4,w3,w2,w1],[2,1,7,11,18,5,12,22,8,9,30,81,77,84,85]),([w260,w0,w4,w3,w2,w1],[2,1,7,4,5,6,20,10,8,13,84,79]),([w128,w0,w4,w3,w2,w1],[2,1,7,4,5,12,18,6,8,9,19,46,77,85,81]),([w250,w0,w4,w3,w2,w1],[2,1,7,4,5,6,20,10,12,8,13]),([w20,w0,w7,w3,w9,w2],[9,1,16,2,13,14,87,80,41,15,20,50,81,76,92]),([w28,w0,w7,w3,w9,w2],[9,1,3,16,7,14,2,29,27,13,23,15,20,50,19,81,76,80])]
noncomputable def s10_G5x20:=[([w17,w0,w7,w6,w2,w1],[9,3,28,1,13,7,76,2,23,19,26,86,6,14,80,0]),([w16,w0,w7,w6,w2,w1],[13,1,19,2,5,9,3,16,83,51,6,76,80,77,0]),([w304,w0,w4,w3,w2,w1],[16,2,1,11,18,5,12,81,8,9,13,30,84,89,85]),([w282,w0,w4,w3,w2,w1],[1,3,18,4,22,5,24,20,77,23,7,76,84,85]),([w0,w14,w3,w2,w13,w1],[2,14,7,11,15,1,24,9,17,82,32,10,83]),([w8,w0,w45,w3,w2,w1],[25,14,23,1,17,13,82,9,41,5,40,83,80,77,0])]
noncomputable def s10_G5x21:=[([w183,w0,w3,w2,w1],[88,10,19,9,15,25,77,4,81,80,0]),([w165,w0,w3,w2,w1],[83,13,80,21,11,15,19,4,77,81,0]),([w256,w0,w3,w2,w1],[88,77,15,9,6,19,17,4,11,80]),([w0,w14,w3,w2,w143,w1],[2,7,14,1,34,20,24,15,13,9,17,6,32,4,10]),([w0,w193,w3,w2,w1],[83,5,13,19,77,15,80,14,39,79,76,0]),([w11,w0,w6,w14,w3,w1],[2,20,10,1,11,4,24,3,83,8,15,82,98])]
noncomputable def s10_G5x22:=[([w83,w0,w4,w24,w2,w1],[20,5,10,4,3,18,1,22,77,80,2,23,7]),([w0,w4,w36,w2,w1,w225],[1,3,11,16,18,5,28,23,24,17,33,12,6,78,77,93,76,0]),([w47,w0,w4,w2,w1,w54],[3,1,12,21,2,11,42,8,7,26,27,36,4,10,81,77,94]),([w35,w0,w4,w24,w2,w1],[1,4,5,2,22,42,77,3,78,10,8,52,108,90,80]),([w39,w0,w48,w3,w1],[88,13,25,1,15,17,4,19,76,9,103,0]),([w11,w19,w0,w6,w3,w1],[2,1,3,21,19,4,8,14,20,11,15,76,82,79,0]),([w0,w4,w6,w3,w361,w1],[1,3,18,22,2,76,47,8,11,9,82]),([w8,w64,w0,w7,w2,w1],[3,14,39,2,1,7,27,13,15,82,9,17,5,23,34,76])]
noncomputable def s10_G5x23:=[([w17,w0,w4,w2,w1,w37],[1,11,16,21,3,18,28,2,23,7,26,30,4,6,77,80,78]),([w16,w4,w3,w9,w31,w1],[1,6,36,12,7,2,23,16,3,15,14,5,18,79,80,77,78,0]),([w16,w0,w4,w2,w1,w37],[1,11,39,2,21,24,18,5,3,9,8,19,30,4,6,77,80,78]),([w20,w4,w3,w9,w31,w1],[1,16,12,2,7,87,6,23,3,9,14,5,18,80,0]),([w0,w93,w4,w6,w3,w1],[2,1,4,3,11,21,5,18,8,14,20,19,12,78,76,79,0]),([w4,w3,w27,w2,w1,w37],[1,2,11,21,16,3,18,5,8,19,79,109,77]),([w42,w4,w3,w9,w2,w1],[1,3,12,16,7,4,6,8,2,15,14,18,81,82,83,0]),([w68,w0,w4,w3,w9,w2],[2,1,6,7,12,28,4,21,76,10,8,14,5,80,0]),([w0,w4,w3,w2,w213,w1],[2,1,7,4,6,12,8,15,14,13,78,10,30,79,76,85,0]),([w0,w4,w3,w2,w387,w1],[2,1,7,4,5,6,20,12,8,13,35,81,79,76])]
noncomputable def s10_G5x24:=[([w0,w4,w3,w2,w215,w1],[1,3,16,6,28,4,12,7,23,15,14,85,89,84,79,0]),([w35,w4,w3,w211,w1],[104,12,5,78,3,80,2,108,81]),([w35,w0,w4,w3,w2,w97],[1,12,4,5,2,6,16,108,3,35,8,9,80,77]),([w11,w0,w6,w3,w1,w37],[2,1,3,21,19,11,8,34,20,17,4,76,82,79,0]),([w4,w3,w80,w2,w31,w1],[1,21,11,2,7,22,80,12,24,36,78,79,0]),([w4,w14,w3,w27,w2,w1],[20,11,2,5,1,10,24,3,22,16,78,82]),([w4,w14,w3,w205,w2,w1],[20,4,2,11,1,3,5,10,13,16,6,32,12,77,82,84]),([w0,w4,w79,w3,w221,w1],[2,1,7,10,30,20,11,47,5,8,16,18,79,0]),([w160,w0,w4,w3,w1],[2,1,5,16,30,3,12,76,36,138,77,82]),([w15,w52,w4,w3,w1],[108,1,12,5,11,2,42,3,22,20,104,81,14,79])]
noncomputable def s10_G5x25:=[([w30,w0,w77,w3,w2,w1],[25,13,6,5,1,20,3,2,8,9,27]),([w321,w0,w4,w3,w2,w1],[12,2,1,4,3,18,22,79,76,16,8,7,9,14,85]),([w0,w4,w24,w86,w2,w1],[1,4,10,5,2,18,24,20,8,3,97,12,80]),([w320,w0,w4,w3,w2,w1],[2,1,4,7,5,20,10,18,16,6,8,13,84,76]),([w0,w326,w4,w3,w2,w1],[2,1,12,11,6,22,5,21,8,81,85,89]),([w15,w0,w4,w3,w69,w1],[3,12,1,2,18,7,79,8,9,14,19,87,80,78,76,81,0]),([w64,w0,w3,w2,w13,w1],[7,2,1,10,9,76,83,101,120,127,0]),([w277,w0,w3,w2,w13,w1],[3,11,2,14,9,83,17,1,15,67,10,76,95,0]),([w8,w0,w3,w2,w13,w1],[3,11,2,14,17,9,83,1,10,35,82,0]),([w22,w0,w3,w2,w13,w1],[3,14,2,1,11,9,83,17,10,15,35,76,0]),([w15,w0,w4,w3,w70,w1],[3,16,1,2,21,7,18,79,8,14,19,83,82,81,76,0]),([w0,w4,w77,w3,w9,w1],[2,1,7,11,6,5,20,10,8,13,22,79]),([w160,w0,w4,w3,w9,w1],[2,1,16,12,3,76,7,138]),([w52,w4,w3,w138,w2,w1],[3,1,11,6,5,20,10,28,82,79]),([w52,w4,w77,w3,w2,w1],[2,1,7,11,6,22,5,20,8,79]),([w57,w4,w77,w3,w2,w1],[2,1,7,11,6,5,20,10,8,13,31,79]),([w0,w115,w77,w3,w2,w1],[2,1,7,11,6,27,20,8,26,79,15,76])]
noncomputable def s10_G5x26:=[([w8,w68,w0,w4,w2,w1],[2,1,5,4,7,78,12,16,17,8,40,60,80]),([w17,w48,w3,w2,w1],[88,28,25,15,1,13,19,8,4,77,2,76,0]),([w90,w0,w4,w3,w26,w1],[3,12,1,2,4,18,79,8,9,14,19,86,80,78,81,0]),([w28,w48,w3,w2,w1],[88,9,19,6,15,25,77,8,17,4,2,1,76,0]),([w11,w0,w77,w3,w2,w1],[2,6,27,7,1,20,15,79,8,26,82]),([w49,w0,w4,w14,w2,w1],[2,1,12,4,24,5,20,7,10,16,32,8,13,6,79])]
noncomputable def s10_G5x27:=[([w184,w0,w4,w3,w2,w1],[1,3,18,4,12,11,22,7,23,24,15,14,76,84,85,77,79,0]),([w90,w0,w4,w3,w2,w1],[2,1,4,12,3,18,79,76,8,9,14,19,85,78,0]),([w0,w4,w3,w369,w2,w1],[2,1,12,11,18,21,22,5,24,8,30,76,84,85]),([w0,w4,w3,w368,w2,w1],[2,1,11,10,21,12,18,20,8,3,55,34,13,76,84]),([w305,w0,w4,w3,w2,w1],[2,1,12,5,6,22,103,8,15,47,84,85,79]),([w8,w19,w0,w4,w2],[3,1,5,4,18,16,2,28,106,7,78,6,79,0]),([w0,w4,w14,w3,w2,w124],[2,1,11,5,22,20,24,3,8,78,18,4,82,81]),([w154,w15,w0,w4,w3,w2],[2,1,21,18,3,4,16,10,6,8,7,14,81,76,77,78]),([w15,w0,w4,w3,w26,w1],[3,12,1,2,4,18,22,5,8,9,14,79,86,80,78,76,0]),([w11,w0,w3,w80,w2,w1],[2,21,1,11,4,29,15,88,8,13,17,77,80,0]),([w0,w4,w356,w3,w2,w1],[1,3,6,22,11,5,24,20,23,81]),([w0,w3,w2,w390,w1],[88,3,6,19,21,17,2,11,4,83,7,82,77,81])]
noncomputable def s10_G5x28:=[([w267,w0,w4,w3,w2,w1],[2,1,4,5,3,12,18,8,49,9,19,16,76,85,78,79]),([w51,w0,w3,w2,w13,w1],[9,17,6,76,77,15,84,79,126,142,0]),([w19,w0,w4,w3,w31,w1],[1,21,7,4,5,18,12,28,23,77,80,79,76,78,0]),([w49,w0,w4,w3,w31,w1],[1,6,22,5,4,7,20,23,16,79,84,77,0]),([w0,w93,w4,w14,w3,w2],[3,1,11,10,24,4,20,21,83,2,8,14,16,12]),([w0,w48,w14,w3,w2,w1],[4,25,15,9,10,1,13,20,17,32,83,80,77,0]),([w168,w19,w0,w3,w2,w1],[2,14,9,5,7,1,23,20,13,19,85,76,83,0])]
noncomputable def s10_G5x29:=[([w0,w4,w3,w140,w2,w54],[2,1,12,11,5,24,16,20,10,8,6,4,77,78]),([w0,w4,w3,w377,w2,w1],[2,1,16,11,10,5,18,24,8,38,9,19,77,84,85,81]),([w0,w4,w14,w3,w2,w224],[2,1,11,5,10,20,24,3,8,83,6,4,81]),([w0,w4,w357,w3,w2,w1],[2,1,11,10,5,18,20,3,8,13,77,84,81]),([w15,w0,w4,w104,w2,w1],[1,2,58,4,24,18,104,5,6,8,14,31,78,119,81,79,0]),([w15,w4,w6,w3,w27,w1],[1,3,18,2,22,5,97,11,109,4,121,78,79]),([w0,w4,w14,w3,w2,w37],[2,1,11,5,24,20,3,32,8,83,6,4,81,82]),([w52,w4,w14,w3,w2,w1],[24,20,11,5,3,1,10,22,6,12,81,82]),([w0,w4,w118,w3,w9,w1],[1,2,7,10,11,5,30,20,24,8,76])]
noncomputable def s10_G5x30:=[([w19,w30,w0,w3,w2,w1],[9,4,5,3,1,2,18,13,8,15,19,7,76,80,78,0]),([w49,w30,w0,w3,w2,w1],[4,13,6,5,3,1,20,2,9,8,7]),([w0,w196,w3,w2,w1],[91,25,14,15,17,13,77,19,80,5,79,76,0]),([w0,w4,w198,w36,w2,w1],[1,3,11,5,6,21,22,12,23,18,33,77,93,81]),([w113,w0,w4,w3,w9,w1],[3,20,2,11,5,6,1,10,8,13,18,79]),([w39,w0,w4,w3,w105,w1],[3,20,6,2,5,1,10,11,8,7,13,79,76,78]),([w259,w0,w4,w3,w2,w1],[2,1,7,4,5,6,20,10,8,13,79]),([w252,w47,w0,w4,w2,w1],[10,3,1,2,5,12,22,4,15,61,18,8,7,94,103,79,0]),([w300,w0,w4,w3,w2,w1],[2,1,7,6,22,5,20,79,8,12,76,103]),([w0,w6,w3,w2,w13,w1],[2,6,1,3,76,9,82,10,77,83,0]),([w18,w0,w3,w2,w13,w1],[2,9,17,3,76,15,14,20,6,77,0]),([w11,w0,w3,w85,w2,w1],[15,3,1,2,27,79,7,82,8,17,76,127,0]),([w8,w0,w7,w6,w2,w1],[3,16,5,2,1,9,13,82,23,7,17,27,76,98,0]),([w39,w0,w4,w3,w58,w1],[3,1,6,2,5,20,10,76,11,8,7,13,79]),([w159,w0,w4,w3,w2,w1],[2,1,7,4,6,16,82,79,8,20,14,27,32,77,81,0])]
noncomputable def s10_G5x31:=[([w0,w94,w6,w3,w2,w1],[3,1,6,2,18,9,76,14,10,80,78,77,0]),([w15,w0,w4,w3,w203,w1],[1,2,3,4,18,5,22,20,11,79,8,78,109,77,76]),([w180,w76,w0,w3,w2,w1],[2,14,9,5,3,1,17,80,49,78,83,0]),([w0,w66,w3,w2,w1],[2,15,14,17,25,19,1,77,9,105,78,0]),([w22,w0,w7,w3,w9,w2],[2,1,7,13,9,14,20,76,23,15,81,82,83,0]),([w0,w4,w3,w360,w2,w1],[2,1,11,10,5,18,20,3,81,8,13,77,84])]
noncomputable def s10_G5x32:=[([w0,w3,w2,w46,w1,w12],[3,26,1,2,17,19,7,83,33,9,13,76,77,82,122,0]),([w0,w6,w3,w121,w2,w1],[2,6,1,3,76,9,82,10,77,83,0]),([w42,w7,w3,w2,w1],[83,5,2,15,19,80,14,1,81,23,76,77,82,0]),([w17,w0,w3,w2,w46,w1],[13,28,26,25,1,77,15,19,2,76,78,0]),([w16,w0,w3,w2,w46,w1],[13,19,26,1,15,2,77,3,83,76,0]),([w20,w0,w3,w2,w46,w1],[9,17,26,25,19,77,15,80,3,50,76,81,0]),([w28,w0,w3,w2,w46,w1],[15,9,26,19,77,80,2,17,50,76,130,81,0]),([w0,w6,w3,w13,w1],[2,3,14,11,9,6,1,10,86,82,76,0]),([w19,w0,w4,w14,w3,w2],[3,10,4,1,24,20,5,18,83,2,8,7,79,106])]
noncomputable def s10_G5x33:=[([w15,w0,w4,w3,w140,w2],[1,2,12,10,4,16,24,20,78,5,8,14,21,164,77,79]),([w0,w327,w3,w2,w1],[88,13,19,15,21,25,77,4,17,80]),([w18,w68,w0,w4,w3,w2],[21,2,1,12,6,7,28,11,18,4,10,8,26,80,76]),([w76,w0,w7,w3,w2,w1],[9,2,14,5,3,1,16,80,49,83,78,0]),([w19,w0,w7,w3,w2,w1],[2,15,14,5,7,1,13,23,20,18,19,76,82,0]),([w49,w0,w7,w3,w2,w1],[2,14,5,7,1,20,13,9,23,6,16,82,76,0]),([w0,w45,w14,w3,w2,w1],[14,25,15,9,13,23,80,41,17,33,83,82,78,77]),([w0,w14,w3,w2,w46,w1],[2,7,26,20,34,13,24,15,27,9,17,33,82,83])]
noncomputable def s10_G5x34:=[([w17,w0,w4,w118,w2,w1],[1,5,32,28,11,3,77,80,2,9,23,76]),([w16,w0,w4,w118,w2,w1],[1,11,32,2,5,21,24,18,3,16,8,13,76,81,77,80]),([w0,w4,w198,w3,w2,w1],[2,1,4,7,5,6,20,10,8,13,16,18,79,84,85,89]),([w0,w4,w24,w2,w1,w61],[1,4,12,5,3,22,42,23,77,7,41,2,10,80,76,90]),([w8,w64,w0,w78,w2,w1],[3,11,22,1,14,2,39,82,12,7,17,5,23,34]),([w15,w112,w4,w3,w2,w1],[16,1,2,3,21,4,18,6,8,14,19,82,81,76,77,0])]
noncomputable def s10_G5x35:=[([w8,w0,w94,w3,w2,w1],[25,3,2,14,17,9,1,13,5,10,35,186,78]),([w8,w101,w0,w4,w2,w1],[2,1,7,12,10,22,39,11,17,8,25,79,78,80]),([w0,w4,w3,w373,w2,w1],[2,1,4,10,5,3,18,20,8,49,19,76,84,85]),([w19,w50,w0,w4,w3,w1],[1,12,5,4,2,3,18,7,8,9,19,76,79,80,78,0]),([w49,w50,w0,w4,w3,w1],[1,6,4,5,2,3,20,10,7,8,13,79]),([w0,w4,w3,w383,w2,w1],[1,3,6,22,4,12,21,7,23,14,79,84,85,89]),([w0,w4,w104,w2,w1,w54],[2,1,58,21,24,11,18,5,8,19,30,4,6,81,76,77,119]),([w8,w11,w0,w6,w1],[3,1,17,4,21,10,2,27,98,82,8,76,93,0]),([w11,w42,w3,w2,w1],[83,6,3,15,4,11,1,17,80,19,8,77,82,76,0]),([w15,w29,w4,w6,w3,w1],[1,3,2,18,22,5,20,47,8,14,4,12,78,116,79,109]),([w8,w0,w4,w24,w2,w1],[3,5,4,1,2,16,10,18,8,7,13,106,76,90,79]),([w0,w4,w3,w9,w398,w1],[1,3,16,2,6,20,11,10,76,8,7,34,79]),([w8,w74,w0,w4,w2,w1],[3,1,12,10,22,7,11,79,2,9,6,17,4,8,34,82]),([w15,w0,w4,w84,w3,w1],[3,1,12,2,4,18,31,5,11,8,14,9,83,79,104]),([w22,w0,w4,w24,w2,w1],[2,1,4,5,7,18,20,16,10,8,40,6,82,83])]
noncomputable def s10_G5x36:=[([w0,w94,w3,w9,w2,w1],[2,9,17,3,76,1,25,6,77,80]),([w8,w0,w4,w26,w2,w1],[2,1,12,10,16,22,94,3,79,8,78,0]),([w0,w4,w36,w3,w9,w1],[1,3,6,5,36,4,20,76,23,70,78,14,79,77,81,0]),([w278,w0,w4,w3,w2,w1],[1,7,6,22,24,11,21,12,76,23,34,79,85,81]),([w39,w47,w0,w4,w2,w1],[20,10,2,7,5,103,78,1,35,15,8,22,79,76,0]),([w15,w132,w0,w4,w3,w1],[2,1,12,3,4,42,5,11,47,79,14,8,9,27,16,77,81]),([w18,w22,w0,w7,w3,w2],[2,15,1,7,11,20,9,27,28,19,18,14,13,23,26,81,76]),([w8,w0,w4,w6,w212,w1],[3,1,2,16,4,10,22,74,18,8,14,11,76,79,82,98]),([w39,w74,w0,w4,w3,w1],[3,1,10,2,5,20,6,4,7,82,8,13,79,76]),([w0,w335,w3,w85,w2,w1],[15,2,14,3,11,1,82,9,34,17,27,0]),([w110,w0,w4,w2,w1],[2,20,11,32,4,82,24,33,78,1,7,79,76,81,0]),([w0,w4,w24,w374,w2,w1],[1,22,4,10,5,2,18,8,38,3,97,9,77,90,84]),([w297,w0,w4,w24,w2,w1],[5,10,1,4,18,3,22,2,23,44,7,9,77,76,90,84])]
noncomputable def s10_G5x37:=[([w156,w0,w3,w2,w13,w1],[3,11,2,14,10,6,17,9,1,67,83,0]),([w8,w11,w64,w0,w2,w1],[3,10,27,7,1,2,76,9,15,8,79,82,113]),([w8,w11,w22,w0,w2,w1],[2,11,1,3,4,17,9,83,8,35,10,82,0]),([w0,w7,w3,w85,w2,w1],[15,2,14,1,11,7,82,23,9,34,27,80,77,81])]
noncomputable def s10_G5x38:=[([w11,w0,w3,w2,w1,w147],[2,15,7,1,27,17,79,8,76,78,80,126,0]),([w92,w0,w4,w2,w1],[94,4,2,5,1,7,22,10,81,8,79,78,89,0]),([w11,w76,w0,w3,w2,w1],[2,15,1,27,3,79,8,76,49,17,80,142,78,83,0]),([w8,w0,w4,w6,w31,w1],[1,21,22,7,11,10,5,78,23,2,17,76,98,0]),([w0,w4,w36,w14,w2,w1],[3,21,1,11,5,22,32,12,20,23,81,78,77]),([w15,w100,w0,w4,w3,w1],[3,12,1,2,4,18,11,16,5,14,8,9,19,79,80,76,0]),([w0,w4,w3,w2,w97,w61],[1,4,12,5,16,3,20,24,23,7,2,6,10,76]),([w11,w0,w3,w2,w1,w37],[2,17,21,7,1,19,79,8,26,76,82,0]),([w11,w0,w3,w2,w1,w145],[3,17,1,2,27,79,7,82,8,15,76,120,0]),([w11,w0,w14,w2,w1,w12],[2,20,4,11,24,21,15,1,8,32,10,83,82,0]),([w8,w29,w4,w2,w1],[94,4,2,5,1,7,12,22,10,78,79,82,0]),([w8,w0,w4,w3,w2,w97],[3,1,4,5,2,20,10,6,12,18,8,7,81,76]),([w0,w4,w79,w24,w2,w1],[2,1,7,4,5,12,10,8,9,13,18,6,90,76,81,0])]
noncomputable def s10_G5x39:=[([w30,w0,w3,w2,w1,w37],[25,9,1,3,2,17,18,8,20,26,19,7,30,13,76,80,78]),([w0,w7,w77,w3,w2,w1],[2,11,7,1,5,13,20,23,15,6,81,27,82]),([w19,w4,w3,w27,w2,w1],[1,2,38,7,18,79,97,16,9,8,26,19,109,0]),([w29,w4,w3,w2,w1,w37],[2,1,7,5,21,18,8,20,19,79,45,12,4,116,80,78,0]),([w63,w0,w3,w2,w1,w37],[2,1,11,7,21,16,19,8,26,79,76,82,0]),([w8,w15,w22,w0,w4,w2],[2,20,4,3,16,6,33,81,9,19,10,1,31,8,7,14,82,106,83])]
noncomputable def s10_G5x40:=[([w11,w0,w3,w2,w1,w71],[3,15,1,4,17,11,28,80,77,78,0]),([w317,w0,w4,w3,w2,w1],[1,3,12,6,28,11,5,77,23,38,15,10,84,79,85]),([w0,w337,w3,w80,w2,w1],[2,9,11,14,1,80,13,26,17,15,91,77,0]),([w0,w7,w3,w80,w2,w1],[2,9,11,1,14,80,13,26,15,91,81,0]),([w269,w0,w4,w3,w2,w1],[2,1,12,11,6,22,5,79,78,8,59,15,89,85]),([w303,w4,w3,w2,w1],[3,12,4,5,41,21,52,80,77,78,76,81]),([w8,w11,w0,w6,w2,w1],[3,10,27,17,1,2,7,76,82,9,79,8,0]),([w8,w11,w39,w0,w3,w1],[1,3,2,4,11,82,10,15,8,83,98,0]),([w29,w19,w4,w3,w2,w1],[3,1,12,4,2,18,79,8,7,99,9,14,19,80,78,0]),([w63,w19,w0,w3,w2,w1],[2,1,4,7,5,12,19,8,9,82,76,79,0]),([w15,w0,w4,w6,w1,w12],[3,1,2,16,4,21,11,6,8,14,19,18,12,22,83,82,76,0]),([w8,w0,w78,w6,w2,w1],[3,5,16,1,2,10,48,22,82,23,7,17,76,98,0]),([w315,w0,w4,w24,w2,w1],[4,10,28,1,3,12,2,23,38,7,14,76,90,77,80,78,0]),([w270,w0,w4,w24,w2,w1],[4,10,1,22,2,18,99,3,8,44,14,80,90,77,78,0])]
noncomputable def s10_G5x41:=[([w18,w0,w94,w3,w2,w1],[9,2,17,3,76,15,20,14,6,80,77]),([w8,w30,w0,w6,w2,w1],[2,1,9,10,17,7,5,27,78,8,76,93,94,98,0]),([w15,w101,w0,w4,w3,w1],[3,12,1,2,4,18,11,22,5,79,7,14,8,9,80,0]),([w15,w17,w0,w4,w6,w1],[1,3,18,4,28,7,76,26,11,6,2,9,23,38,15,22,78,86,79,0]),([w49,w17,w0,w4,w2,w1],[5,6,1,22,16,3,4,79,2,17,23,7,77,80,0]),([w8,w0,w4,w26,w1],[94,4,2,1,3,12,10,81,78,8,7,13,79,0]),([w0,w4,w3,w26,w1,w226],[2,1,12,21,3,5,18,11,8,19,4,79,86,80,0]),([w0,w4,w3,w26,w1,w54],[2,1,12,21,18,22,3,5,8,4,76,86,80,79]),([w0,w4,w6,w2,w1,w107],[2,1,16,7,12,5,60,22,8,9,78,76,80,79,0]),([w16,w4,w36,w2,w1],[93,22,2,3,6,77,24,18,5,23,99,78,0]),([w16,w45,w3,w2,w1],[13,14,5,83,1,23,15,77,3,99,80,0]),([w15,w16,w0,w4,w6,w1],[1,24,18,22,2,4,76,26,11,6,3,43,16,8,15,83,104,0]),([w49,w16,w0,w4,w2,w1],[5,6,22,1,2,4,39,21,3,17,8,77,80,79,0]),([w20,w4,w36,w2,w1],[93,16,105,2,6,3,18,77,23,5,78,0]),([w0,w4,w6,w3,w216,w1],[1,2,4,7,6,5,10,76,8,14,9,78,30,77]),([w8,w50,w0,w4,w6,w1],[1,11,5,2,3,10,78,9,7,8,17,13,79,76,98,0]),([w50,w0,w4,w24,w1],[132,18,1,4,5,3,10,2,178,79,78,76]),([w20,w45,w3,w2,w1],[17,25,14,9,1,41,19,23,77,5,80,3,78,83,105,0]),([w18,w15,w20,w0,w4,w3],[12,1,2,11,10,16,4,30,22,14,57,8,9,81,104,76]),([w47,w0,w4,w2,w394,w1],[3,1,10,22,2,4,12,15,45,18,8,7,14,5,79,94,77]),([w15,w47,w0,w4,w2,w1],[1,3,12,2,4,42,5,10,9,8,7,14,27,31,94,77,81,79,0]),([w47,w0,w4,w14,w2,w1],[1,12,5,2,11,10,7,20,78,9,4,8,13,77]),([w11,w19,w0,w3,w2,w1],[2,15,7,1,19,79,76,8,9,14,82,0]),([w11,w49,w0,w3,w2,w1],[2,6,7,20,4,1,10,8,14,13,79,17,30,82]),([w15,w4,w3,w27,w1],[97,18,1,5,2,22,21,104,16,20,14,78,79,81,109]),([w8,w4,w6,w27,w2,w1],[1,48,10,3,5,16,22,9,2,78,17,7,97,82,0]),([w8,w29,w4,w6,w2,w1],[1,2,48,10,7,5,22,9,99,16,78,82,94,0]),([w8,w63,w0,w6,w2,w1],[3,1,10,5,16,2,22,76,9,82,8,7,79,98,0]),([w8,w0,w4,w79,w2,w1],[3,1,4,5,2,16,9,12,6,8,7,13,10,11,106,76,78]),([w8,w0,w4,w6,w2,w37],[3,1,18,5,22,16,2,19,79,8,7,17,11,82,106,0]),([w19,w0,w4,w2,w1,w12],[3,1,4,5,2,12,21,6,8,7,19,18,83,82,76,106]),([w8,w19,w0,w4,w6,w2],[3,1,18,5,2,22,6,19,79,8,7,4,82,81,106,0]),([w8,w0,w4,w6,w58,w1],[3,1,4,16,2,10,22,7,9,48,6,8,14,76,82,98]),([w8,w0,w4,w6,w9,w1],[3,1,16,4,2,7,9,6,8,14,13,10,22,76,82,98,0]),([w8,w276,w0,w4,w2,w1],[2,1,11,4,3,82,12,17,13]),([w157,w74,w0,w4,w3,w1],[2,1,7,5,4,20,10,24,6,8,13,32,12,0]),([w15,w74,w0,w4,w3,w1],[2,1,12,3,4,54,11,5,34,79,7,14,8,9,27,33,0]),([w8,w0,w4,w84,w2,w1],[2,1,12,10,16,7,5,82,13,31,79,78,106,0]),([w126,w49,w0,w3,w2,w1],[20,2,4,6,7,1,10,8,14,13,79,17,30,76])]
noncomputable def s10_D5:=(BN (BN (BN (BN (BN (BN (BL s10_G5x0) (BL s10_G5x1)) (BN (BL s10_G5x2) (BL s10_G5x3))) (BN (BN (BL s10_G5x4) (BL s10_G5x5)) (BL s10_G5x6))) (BN (BL s10_G5x7) (BL s10_G5x8))) (BN (BN (BN (BN (BL s10_G5x9) (BL s10_G5x10)) (BN (BL s10_G5x11) (BL s10_G5x12))) (BN (BN (BL s10_G5x13) (BL s10_G5x14)) (BN (BL s10_G5x15) (BL s10_G5x16)))) (BN (BN (BL s10_G5x17) (BL s10_G5x18)) (BN (BL s10_G5x19) (BL s10_G5x20))))) (BN (BN (BN (BN (BL s10_G5x21) (BL s10_G5x22)) (BN (BL s10_G5x23) (BL s10_G5x24))) (BN (BN (BN (BL s10_G5x25) (BL s10_G5x26)) (BL s10_G5x27)) (BN (BN (BL s10_G5x28) (BL s10_G5x29)) (BN (BL s10_G5x30) (BL s10_G5x31))))) (BN (BN (BL s10_G5x32) (BL s10_G5x33)) (BN (BN (BN (BL s10_G5x34) (BL s10_G5x35)) (BN (BL s10_G5x36) (BL s10_G5x37))) (BN (BN (BL s10_G5x38) (BL s10_G5x39)) (BN (BL s10_G5x40) (BL s10_G5x41)))))))
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x1 : K true s10_T s10_t 4 s10_D4 s10_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x2 : K true s10_T s10_t 4 s10_D4 s10_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x3 : K true s10_T s10_t 4 s10_D4 s10_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x4 : K true s10_T s10_t 4 s10_D4 s10_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x5 : K true s10_T s10_t 4 s10_D4 s10_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x6 : K true s10_T s10_t 4 s10_D4 s10_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x7 : K true s10_T s10_t 4 s10_D4 s10_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x8 : K true s10_T s10_t 4 s10_D4 s10_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x9 : K true s10_T s10_t 4 s10_D4 s10_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x10 : K true s10_T s10_t 4 s10_D4 s10_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x11 : K true s10_T s10_t 4 s10_D4 s10_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x12 : K true s10_T s10_t 4 s10_D4 s10_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x13 : K true s10_T s10_t 4 s10_D4 s10_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x14 : K true s10_T s10_t 4 s10_D4 s10_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x15 : K true s10_T s10_t 4 s10_D4 s10_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x16 : K true s10_T s10_t 4 s10_D4 s10_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x17 : K true s10_T s10_t 4 s10_D4 s10_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x18 : K true s10_T s10_t 4 s10_D4 s10_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x19 : K true s10_T s10_t 4 s10_D4 s10_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x20 : K true s10_T s10_t 4 s10_D4 s10_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x21 : K true s10_T s10_t 4 s10_D4 s10_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x22 : K true s10_T s10_t 4 s10_D4 s10_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x23 : K true s10_T s10_t 4 s10_D4 s10_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x24 : K true s10_T s10_t 4 s10_D4 s10_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x25 : K true s10_T s10_t 4 s10_D4 s10_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x26 : K true s10_T s10_t 4 s10_D4 s10_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x27 : K true s10_T s10_t 4 s10_D4 s10_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x28 : K true s10_T s10_t 4 s10_D4 s10_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x29 : K true s10_T s10_t 4 s10_D4 s10_G5x29 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x30 : K true s10_T s10_t 4 s10_D4 s10_G5x30 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x31 : K true s10_T s10_t 4 s10_D4 s10_G5x31 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x32 : K true s10_T s10_t 4 s10_D4 s10_G5x32 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x33 : K true s10_T s10_t 4 s10_D4 s10_G5x33 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x34 : K true s10_T s10_t 4 s10_D4 s10_G5x34 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x35 : K true s10_T s10_t 4 s10_D4 s10_G5x35 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x36 : K true s10_T s10_t 4 s10_D4 s10_G5x36 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x37 : K true s10_T s10_t 4 s10_D4 s10_G5x37 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x38 : K true s10_T s10_t 4 s10_D4 s10_G5x38 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x39 : K true s10_T s10_t 4 s10_D4 s10_G5x39 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x40 : K true s10_T s10_t 4 s10_D4 s10_G5x40 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C5x41 : K true s10_T s10_t 4 s10_D4 s10_G5x41 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LN (LN (LN (LN (LN (LN (LL s10_B s10_W s10_I4 s10_C5x0) (LL s10_B s10_W s10_I4 s10_C5x1)) (LN (LL s10_B s10_W s10_I4 s10_C5x2) (LL s10_B s10_W s10_I4 s10_C5x3))) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x4) (LL s10_B s10_W s10_I4 s10_C5x5)) (LL s10_B s10_W s10_I4 s10_C5x6))) (LN (LL s10_B s10_W s10_I4 s10_C5x7) (LL s10_B s10_W s10_I4 s10_C5x8))) (LN (LN (LN (LN (LL s10_B s10_W s10_I4 s10_C5x9) (LL s10_B s10_W s10_I4 s10_C5x10)) (LN (LL s10_B s10_W s10_I4 s10_C5x11) (LL s10_B s10_W s10_I4 s10_C5x12))) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x13) (LL s10_B s10_W s10_I4 s10_C5x14)) (LN (LL s10_B s10_W s10_I4 s10_C5x15) (LL s10_B s10_W s10_I4 s10_C5x16)))) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x17) (LL s10_B s10_W s10_I4 s10_C5x18)) (LN (LL s10_B s10_W s10_I4 s10_C5x19) (LL s10_B s10_W s10_I4 s10_C5x20))))) (LN (LN (LN (LN (LL s10_B s10_W s10_I4 s10_C5x21) (LL s10_B s10_W s10_I4 s10_C5x22)) (LN (LL s10_B s10_W s10_I4 s10_C5x23) (LL s10_B s10_W s10_I4 s10_C5x24))) (LN (LN (LN (LL s10_B s10_W s10_I4 s10_C5x25) (LL s10_B s10_W s10_I4 s10_C5x26)) (LL s10_B s10_W s10_I4 s10_C5x27)) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x28) (LL s10_B s10_W s10_I4 s10_C5x29)) (LN (LL s10_B s10_W s10_I4 s10_C5x30) (LL s10_B s10_W s10_I4 s10_C5x31))))) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x32) (LL s10_B s10_W s10_I4 s10_C5x33)) (LN (LN (LN (LL s10_B s10_W s10_I4 s10_C5x34) (LL s10_B s10_W s10_I4 s10_C5x35)) (LN (LL s10_B s10_W s10_I4 s10_C5x36) (LL s10_B s10_W s10_I4 s10_C5x37))) (LN (LN (LL s10_B s10_W s10_I4 s10_C5x38) (LL s10_B s10_W s10_I4 s10_C5x39)) (LN (LL s10_B s10_W s10_I4 s10_C5x40) (LL s10_B s10_W s10_I4 s10_C5x41)))))))
noncomputable def s10_G6x0:=[([w0,w4,w3,w26,w1],[80,78,2,5,4,1,10,3,12,18,8,13,79,76,0]),([w11,w51,w0,w3,w2,w1],[88,27,17,6,76,15,1,79,8,77,141,80,0]),([w0,w4,w6,w3,w31,w1],[86,6,1,78,18,5,7,11,21,125,51,10,76,79,101,0]),([w132,w0,w4,w3,w2,w1],[77,6,12,22,79,1,5,2,3,20,16,78,8,47,181,76,0]),([w0,w4,w3,w2,w41,w1],[76,78,2,1,7,5,4,12,16,80,8]),([w8,w0,w4,w14,w2,w1],[2,11,1,4,24,153,12,16,22,21,10,78,7,20,81,0]),([w8,w0,w186,w4,w3,w2,w1],[4,1,5,2,16,10,78,81,155,21,11,13,77,96,0])]
noncomputable def s10_G6x1:=[([w0,w48,w3,w2,w1],[77,15,4,19,13,8,1,9,76,17,25,88,0]),([w11,w0,w6,w3,w2,w1],[6,3,27,76,21,79,2,1,19,82,8,77,80,0]),([w18,w11,w0,w3,w2,w1],[15,3,76,17,6,79,1,2,29,20,8,26,92,77,80,82,0]),([w0,w7,w3,w9,w2,w1],[76,3,9,1,16,2,13,7,14,15,20,92,23,87,81,80,82,0])]
noncomputable def s10_G6x2:=[([w30,w0,w6,w3,w2,w1],[78,13,1,18,76,2,3,5,8,9,80,101,77,0]),([w18,w30,w0,w3,w2,w1],[76,2,9,6,1,12,13,3,25,5,20,17,78,77,4,8,80,100,0]),([w15,w17,w0,w4,w3,w2,w1],[1,12,3,4,18,28,7,76,5,6,2,16,23,38,15,14,22,31,80,77,78,90,0]),([w15,w16,w0,w4,w3,w2,w1],[1,12,2,4,18,22,99,80,5,6,3,16,8,44,15,14,31,77,78,90,0]),([w8,w50,w0,w4,w3,w2,w1],[1,16,10,2,11,3,78,22,79,12,7,8,25,81,76,80,115,96,0]),([w15,w20,w0,w4,w3,w2,w1],[12,1,4,16,2,18,105,21,77,80,6,22,8,64,14,81,78,90,0]),([w0,w4,w3,w69,w1],[80,78,2,5,4,7,1,10,12,18,8,13,79,81,0]),([w29,w4,w3,w2,w1],[80,78,3,4,5,1,10,2,12,18,13,79,99,85,76,0]),([w29,w4,w6,w3,w2,w1],[78,1,10,3,18,185,2,79,5,21,13,12,76,77,0]),([w63,w0,w6,w3,w2,w1],[76,6,3,21,1,2,79,22,19,82,8,77,101,88,0]),([w0,w4,w79,w3,w2,w1],[2,1,37,12,4,6,22,21,5,79,127,77,20,16,11,18,84,112,111,0]),([w109,w0,w4,w3,w2,w1],[2,1,37,16,11,6,22,5,81,145,79,77,12,4,18,20,84,114,0]),([w0,w4,w6,w3,w9,w1],[2,1,37,4,21,6,5,36,79,20,144,76,78,30,87,86,101,81,0]),([w0,w4,w3,w70,w1],[78,82,3,1,5,4,16,21,2,7,6,18,13,79,81,0]),([w0,w4,w84,w3,w2,w1],[78,79,18,12,7,82,1,2,13,5,10,77,76,111,0]),([w18,w0,w4,w3,w9,w1],[12,2,1,16,37,158,4,11,81,5,6,29,76,20,13,79,87,0]),([w52,w4,w3,w2,w1],[77,5,10,3,12,20,11,6,22,1,79,108,81,82,124,84,0]),([w18,w52,w4,w3,w2,w1],[12,1,3,79,6,11,2,124,29,5,81,22,20,13,31,84,77,0]),([w18,w0,w52,w4,w3,w2,w1],[12,1,11,6,5,16,29,124,79,22,13,31,87,84,76,0]),([w57,w4,w3,w2,w1],[80,78,3,4,5,1,10,12,18,77,13,79,82,81,105,0]),([w18,w57,w4,w3,w2,w1],[12,1,37,2,79,6,11,16,131,29,5,4,18,81,20,13,31,77,78,0]),([w18,w57,w0,w4,w3,w2,w1],[12,1,16,11,6,5,29,131,79,4,18,13,31,77,76,0]),([w18,w0,w115,w3,w2,w1],[76,3,15,16,1,6,79,2,29,20,4,8,26,11,77,85,83,81,0]),([w0,w4,w362,w2,w1],[76,78,2,1,4,12,3,6,82,5,10,11,77,85,81])]
noncomputable def s10_G6x3:=[([w8,w30,w0,w3,w2,w1],[78,1,25,27,4,2,7,96,10,5,9,8,17,76,80,0]),([w101,w0,w4,w3,w2,w1],[80,79,12,7,18,2,1,11,10,78,8,13,76,81,0]),([w18,w0,w4,w3,w86,w2,w1],[1,16,2,11,6,5,59,20,10,77,4,18,8,38,3,24,13,12,31,80,79,0]),([w28,w15,w0,w4,w3,w2,w1],[21,1,3,4,12,18,7,2,81,22,6,23,52,14,19,76,90,77,80,78,0]),([w0,w4,w104,w2,w1],[78,77,6,21,5,4,2,18,119,10,76,84,81,0]),([w247,w0,w4,w3,w2,w1],[82,3,76,2,4,12,5,78,81,1]),([w74,w0,w4,w3,w2,w1],[79,12,37,22,2,6,1,21,11,47,154,4,76,20,84,77,82,114,0]),([w15,w0,w4,w3,w2,w1,w12],[3,1,16,4,2,18,6,8,7,20,14,19,33,12,22,83,81,76,82,90,0]),([w18,w22,w0,w4,w3,w2,w1],[2,1,7,12,11,5,20,6,81,4,18,10,8,63,78,82,83,0]),([w0,w4,w24,w3,w2,w1],[76,10,3,2,4,18,5,90,22,84,77,82,79,111,0])]
noncomputable def s10_G6x4:=[([w17,w0,w4,w6,w2,w1],[93,28,1,6,21,37,3,12,5,76,2,78,77,0]),([w16,w0,w4,w6,w2,w1],[93,22,1,53,21,12,6,18,24,5,3,78,76,16,51,77,99,0]),([w8,w11,w0,w3,w2,w1],[3,11,1,2,4,17,10,27,96,82,7,15,8,35,80,77,79,76,102,78,0]),([w8,w0,w78,w3,w2,w1],[2,37,14,5,1,16,22,10,81,82,11,96,12,35,77,91,95,76,78,0])]
noncomputable def s10_G6x5:=[([w11,w64,w0,w3,w2,w1],[88,27,7,6,2,76,21,8,1,123,79,82,0]),([w11,w22,w0,w3,w2,w1],[88,3,1,6,19,2,21,15,11,4,83,8,17,10,7,35,82,76,79,102,0]),([w0,w4,w3,w9,w2,w88,w1],[1,16,12,4,6,7,29,79,157,13,11,22,30,76,77,84]),([w50,w0,w4,w3,w9,w1],[87,12,1,16,69,2,6,79,3,20,10,76,4,30,8,80,81,177,78,0]),([w100,w0,w4,w3,w2,w1],[78,79,12,18,2,80,3,11,1,16,76,8,13,77,0]),([w8,w0,w4,w6,w3,w2,w1],[2,1,7,10,5,78,22,76,82,79,21,16,96,81,0]),([w0,w4,w14,w3,w2,w221,w1],[2,1,7,20,11,10,21,22,12,24,8,34,16,18,32,4,76,79,0]),([w0,w4,w14,w3,w2,w1,w54],[2,1,7,11,5,20,54,12,24,21,8,27,18,36,4,10,81,95,82,0])]
noncomputable def s10_G6x6:=[([w0,w4,w3,w9,w2,w1,w61],[1,12,16,4,3,7,29,21,81,23,41,2,14,13,22,6,77,80,76,92,0]),([w0,w3,w2,w46,w1],[76,3,9,13,2,19,26,1,77,15,17,34,82,85,0]),([w83,w0,w4,w3,w9,w2,w1],[20,10,4,3,16,21,7,1,6,2,12,79,23,44,29,14,13,5,18,30,77,76,78,80]),([w35,w0,w4,w3,w9,w2,w1],[1,12,2,4,16,29,87,21,80,6,8,62,14,22,36,81,76,92,79,0])]
noncomputable def s10_G6x7:=[([w0,w4,w3,w203,w2,w1],[78,79,77,18,16,21,2,5,167,3,81,0]),([w0,w4,w6,w2,w1,w12],[78,1,6,2,18,82,16,7,21,5,19,76,12,10,113,0]),([w112,w4,w3,w2,w1],[78,77,5,6,21,16,4,82,18,81,89,84,0]),([w17,w0,w4,w3,w2,w1,w54],[1,5,18,11,28,12,3,80,2,16,23,38,15,22,30,4,6,76,77,107,78,0]),([w16,w0,w4,w3,w2,w1,w54],[1,5,18,22,2,12,11,76,3,16,8,44,15,80,30,4,6,77,107,78,0]),([w8,w0,w4,w3,w2,w31,w1],[1,11,7,16,22,10,78,77,12,23,2,25,80,76,81,115,96,0]),([w20,w0,w4,w3,w2,w1,w54],[12,1,5,16,11,2,18,21,81,22,8,19,30,4,6,76,107,77,80,0]),([w11,w0,w6,w3,w1],[53,6,101,21,4,3,11,88,10,1,86,19,76,82,79,0]),([w18,w0,w7,w3,w2,w1],[15,3,76,9,13,1,81,2,5,11,20,14,23,6,77,80,107,82,0])]
noncomputable def s10_G6x8:=[([w0,w4,w3,w86,w9,w2,w1],[1,2,16,21,4,6,87,20,10,8,38,3,14,12,5,18,30,80,79,76,0]),([w4,w3,w27,w2,w1],[77,5,10,21,16,2,18,1,78,129,97,76,79,81,0]),([w4,w6,w3,w27,w2,w1],[1,18,10,2,21,5,79,3,129,20,78,13,16,45,77,76,97,86,0]),([w0,w4,w6,w3,w27,w2,w1],[18,21,5,10,86,78,129,76,16,79,0]),([w8,w0,w4,w3,w58,w2,w1],[2,1,7,4,16,10,22,120,81,21,6,35,76,96,82,0]),([w8,w0,w4,w3,w9,w2,w1],[2,1,7,4,16,10,81,12,6,8,20,14,13,35,22,82,92,76,96,0]),([w22,w0,w4,w3,w9,w2,w1],[2,1,7,4,12,20,6,82,10,8,14,21,35,18,30,76,81,79,83,0]),([w51,w0,w7,w3,w2,w1],[91,76,9,27,14,5,16,80,77,1,81,0])]
noncomputable def s10_G6x9:=[([w0,w4,w3,w9,w31,w1],[87,1,12,6,16,7,4,172,10,76,78,5,79,81,0]),([w35,w0,w4,w6,w3,w2,w1],[1,21,5,2,42,22,86,78,3,8,12,36,76,125,79,80,0]),([w0,w4,w3,w26,w2,w1],[80,79,12,18,2,3,1,10,78,8,13,76,81,0]),([w0,w4,w3,w2,w1,w107],[80,81,4,12,2,7,78,22,8,1,5,29,76,79,0]),([w0,w4,w36,w2,w1],[76,6,77,5,12,1,18,3,139,78,81,0]),([w43,w35,w4,w3,w2,w1],[77,78,29,5,21,7,16,4,80,22,3,8,2,81,79]),([w67,w0,w4,w3,w9,w2,w1],[12,1,21,29,4,6,7,16,79,23,14,13,5,18,30,76,92,77,80,0])]
noncomputable def s10_G6x10:=[([w30,w0,w3,w9,w2,w1],[76,3,9,6,20,17,2,7,13,4,1,12,78,8,14,87,25,92,80,0]),([w0,w4,w3,w105,w2,w1],[77,6,12,79,7,16,1,4,2,20,10,126,78,30,76,81,0]),([w0,w4,w3,w69,w2,w1],[80,79,12,7,18,2,1,10,78,8,13,81,76,0]),([w0,w4,w3,w2,w97,w1],[76,3,2,12,16,4,5,6,149,84,77,82,79,112,0]),([w0,w4,w3,w70,w2,w1],[78,79,7,18,16,82,1,2,21,13,76,81,0]),([w8,w0,w4,w3,w2,w212,w1],[2,1,3,4,16,10,22,156,81,12,18,7,35,76,79,96,82,0]),([w0,w4,w3,w58,w2,w1],[79,37,16,22,2,6,1,4,21,120,20,81,76,84,77,112,0])]
noncomputable def s10_G6x11:=[([w0,w3,w2,w143,w1],[76,3,9,13,2,118,17,15,26,1,77,14,0]),([w8,w17,w0,w4,w2,w1],[94,11,1,4,3,16,22,12,10,78,2,17,46,23,7,77,0]),([w8,w16,w0,w4,w2,w1],[94,11,1,4,22,2,39,24,12,10,21,78,3,17,8,0]),([w169,w0,w4,w2,w1],[78,76,11,16,12,1,6,77,170,5,4]),([w0,w4,w3,w2,w1,w223],[76,78,29,81,24,1,3,4,5,23,12,77,80]),([w50,w0,w4,w6,w3,w1],[86,18,1,10,78,5,53,3,11,76,21,176,79,101,0]),([w0,w4,w6,w3,w2,w1,w61],[1,3,22,5,42,78,86,23,24,2,12,36,76,79,80,125,0]),([w47,w0,w4,w2,w1],[77,5,10,4,3,28,136,2,78,7,79,76,84,81,0]),([w11,w0,w3,w9,w2,w1],[15,3,76,17,6,1,79,2,29,20,7,8,14,100,92,77,80,82,0]),([w64,w0,w7,w3,w2,w1],[91,76,2,7,27,14,1,9,11,5,23,34,82,81,0]),([w8,w0,w7,w3,w2,w1],[2,37,14,5,16,1,13,81,82,11,96,9,40,27,91,77,102,76,78,0]),([w22,w0,w7,w3,w2,w1],[91,5,3,14,2,1,9,83,7,19,13,23,15,40,82,81,76,102,0]),([w126,w0,w3,w9,w2,w1],[76,3,12,17,1,6,79,2,29,20,7,92,8,11,77,83,0])]
noncomputable def s10_G6x12:=[([w8,w35,w0,w4,w3,w2,w1],[4,1,5,2,16,29,78,12,8,11,13,77,80,81,96,115,0]),([w18,w83,w0,w4,w3,w2,w1],[20,16,3,10,11,59,1,5,6,77,78,4,18,2,12,23,44,29,13,31,79,80,76]),([w18,w35,w0,w4,w3,w2,w1],[12,1,2,11,16,5,29,4,22,6,8,9,13,31,77,80,81,76,100,0]),([w157,w0,w4,w14,w3,w2,w1],[24,1,7,20,4,5,10,2,11,8,13,16,18,32,12,79,76,0]),([w15,w0,w4,w14,w3,w2,w1],[3,1,12,4,2,20,54,24,82,10,8,7,14,27,18,21,33,31,76,81,95,79,0]),([w0,w45,w3,w2,w1],[77,15,14,19,5,13,23,1,76,9,17,91,85,0]),([w39,w0,w4,w14,w3,w2,w1],[2,1,7,20,10,5,78,22,76,21,24,16,82,114,79,0]),([w68,w0,w4,w3,w2,w1],[80,12,4,5,3,28,1,2,78,7,76,8,21,46,79,77,0]),([w0,w7,w6,w3,w2,w1],[76,2,13,19,1,3,9,5,82,23,77,80,81,78,86,101,0])]
noncomputable def s10_G6x13:=[([w0,w4,w14,w3,w9,w2,w1],[2,1,7,4,12,20,10,24,82,8,14,13,6,21,32,22,36,81,79,76,95,0]),([w0,w4,w14,w3,w2,w31,w1],[1,7,11,21,22,10,12,78,77,23,2,25,16,80,102,95,76,0]),([w0,w7,w3,w2,w1,w12],[91,3,5,14,16,2,1,7,19,83,81,23,33,9,115,76,77,82,0]),([w262,w0,w4,w3,w1],[76,78,5,3,4,2,1,12,16,82]),([w49,w0,w4,w3,w9,w2,w1],[3,20,6,4,2,1,10,7,16,79,8,13,5,22,30,112,76,82,0])]
noncomputable def s10_G6x14:=[([w16,w4,w3,w2,w31,w1],[99,6,78,22,2,11,80,23,3,7,51,12,24,77,0]),([w20,w4,w3,w2,w31,w1],[105,21,78,6,16,11,2,80,23,3,77,81,0]),([w0,w4,w3,w9,w2,w1,w12],[2,1,7,4,16,6,8,20,14,32,12,18,10,82,76,81,83,92,79,0]),([w0,w4,w3,w9,w2,w399,w1],[2,1,7,4,6,20,10,3,16,79,8,14,13,11,18,30,82,83,112,76]),([w17,w0,w7,w3,w2,w1],[91,11,77,28,15,13,1,5,14,2,23,3,80,76,81,0]),([w16,w0,w7,w3,w2,w1],[83,13,5,77,19,1,15,80,14,3,76,81,78,0]),([w0,w4,w3,w2,w216,w1],[76,21,2,7,1,16,4,10,11,77,173,6,78,0]),([w20,w0,w7,w3,w2,w1],[91,11,16,77,9,14,1,2,19,80,26,81,85,76,0]),([w28,w0,w7,w3,w2,w1],[91,9,14,3,15,77,81,1,2,23,26,19,76,133,80,0]),([w18,w15,w0,w4,w3,w1],[76,3,12,16,81,11,5,2,146,4,31,63,104,79,0])]
noncomputable def s10_G6x15:=[([w50,w0,w4,w14,w3,w2,w1],[1,21,10,12,2,11,22,78,77,7,8,25,16,102,95,79,80,76,0]),([w28,w35,w4,w3,w2,w1],[77,5,21,78,3,4,80,62,2,52,8,7,12,108,81,0]),([w18,w0,w4,w3,w138,w2,w1],[2,1,7,12,11,6,10,79,4,18,8,15,26,13,31,114,76,78,82,83,0]),([w0,w4,w77,w3,w2,w1],[2,37,1,5,6,22,11,12,20,114,79,59,82,81,84,77,0]),([w18,w0,w4,w77,w3,w2,w1],[2,12,7,11,10,114,6,79,22,76,13,31,82,81,0]),([w11,w17,w0,w3,w2,w1],[88,28,10,77,11,15,1,4,3,2,80,76,79,0]),([w11,w16,w0,w3,w2,w1],[83,27,6,80,15,11,77,1,4,8,3,76,78,79,0]),([w83,w0,w4,w3,w2,w1,w54],[20,5,22,18,3,16,21,1,47,11,77,2,12,78,23,44,30,4,6,80]),([w20,w4,w3,w2,w1,w61],[77,78,5,41,21,4,24,7,2,80,12,64,23,81,105,0]),([w11,w20,w0,w3,w2,w1],[88,17,77,21,6,11,4,2,19,80,8,1,3,76,79,0]),([w15,w0,w4,w3,w2,w1,w61],[12,1,3,4,21,22,7,42,81,29,23,64,2,14,18,77,80,78,76,90,0]),([w35,w0,w4,w3,w2,w1,w54],[1,12,11,5,2,42,21,81,18,8,27,36,4,29,76,107,77,80,0])]
noncomputable def s10_G6x16:=[([w0,w4,w3,w80,w2,w1],[80,11,21,22,1,4,2,78,24,12,29,8,76,79,81,0]),([w39,w35,w0,w4,w3,w2,w1],[1,22,2,12,5,103,78,21,3,8,42,36,76,80,128,0]),([w8,w39,w0,w4,w3,w2,w1],[2,1,7,5,10,20,82,22,76,12,81,112,113,0]),([w42,w4,w3,w2,w1],[82,3,4,10,78,1,5,2,12,18,19,81,76,0]),([w8,w0,w4,w14,w3,w2,w1],[2,4,1,7,5,20,82,24,11,13,95]),([w74,w0,w4,w14,w3,w2,w1],[7,1,2,12,22,10,21,24,20,11,4,8,34,6,32,82,95,76,79,0])]
noncomputable def s10_G6x17:=[([w76,w0,w4,w3,w2,w1],[80,16,4,5,3,1,2,78,12,108,79,8,49,27,77,0]),([w11,w0,w14,w3,w2,w1],[53,7,20,4,10,15,11,21,27,1,24,82,95,17,32,80,77,79,76,96,0]),([w8,w15,w0,w4,w3,w2,w1],[2,1,3,4,16,54,81,12,18,10,8,7,20,14,27,82,90,76,96,0]),([w30,w0,w14,w3,w2,w1],[78,1,5,25,27,10,24,7,20,95,4,8,9,58,2,17,76,0]),([w0,w4,w3,w140,w2,w1],[78,77,5,12,1,10,11,16,4,20,8,2,21,165,79,76,0]),([w0,w4,w14,w3,w2,w1,w61],[1,4,11,12,3,24,22,78,5,23,2,29,81,77,80,95,102]),([w0,w4,w6,w14,w3,w2,w1],[2,1,10,5,7,78,22,76,82,24,79,12,95,113,0]),([w0,w4,w79,w14,w3,w2,w1],[2,1,4,7,5,20,24,10,8,13,11,6,32,12,78,82,95,76,79,0]),([w18,w0,w4,w14,w3,w2,w1],[2,1,12,11,5,24,20,10,81,4,22,8,3,13,6,31,78,82,95,0]),([w0,w4,w118,w3,w2,w1],[76,10,2,21,24,5,18,11,160,3,22,81,84,77,82,0])]
noncomputable def s10_G6x18:=[([w15,w83,w0,w4,w3,w2,w1],[20,16,3,4,18,104,1,21,78,5,6,2,12,23,44,14,31,80,0]),([w113,w0,w4,w3,w2,w1],[78,77,10,5,1,6,12,18,20,8,2,81,174,79,0]),([w15,w35,w0,w4,w3,w2,w1],[12,1,4,2,22,21,42,108,77,80,29,18,8,52,14,31,81,78,90,0]),([w0,w3,w2,w13,w1],[15,3,14,2,11,17,76,6,1,77,9,10,78,92,0]),([w19,w0,w4,w3,w2,w1],[2,1,12,4,5,7,18,21,111,28,79,76,82,20,84,77,0]),([w39,w0,w4,w3,w9,w1],[76,2,7,20,12,16,6,5,1,36,4,151,11,79,78,103,87,81,0]),([w49,w0,w4,w3,w2,w1],[3,1,5,10,4,2,16,20,6,22,37,112,79,82,84,77,76,0]),([w39,w0,w4,w3,w2,w1,w61],[1,22,3,5,12,24,78,103,21,76,23,2,42,36,80,81,128,0]),([w0,w4,w199,w3,w2,w1],[78,77,5,10,1,11,12,4,20,22,23,3,180,79,76,81,0]),([w0,w4,w3,w85,w2,w1],[78,1,11,22,2,4,12,82,3,21,79,7,76,81,0])]
noncomputable def s10_G6x19:=[([w15,w0,w4,w3,w86,w2,w1],[1,16,2,4,18,24,20,21,97,5,6,8,38,3,14,12,31,77,80,78,0]),([w299,w0,w4,w14,w3,w2,w1],[1,4,47,2,20,7,78,10,5,24,8,13,16,77,0]),([w35,w17,w4,w3,w2,w1],[78,77,5,29,28,3,2,80,12,4,24,7,8,11,108,81,0]),([w0,w4,w14,w3,w376,w2,w1],[11,1,4,12,21,22,20,78,152,24,2,16,77]),([w35,w0,w4,w14,w3,w2,w1],[1,4,12,5,2,78,11,22,8,21,29,81,77,95,102,80,0])]
noncomputable def s10_G6x20:=[([w0,w93,w4,w3,w2,w1],[77,4,12,1,18,16,11,2,3,21,162,78,105,79,0]),([w11,w39,w0,w3,w1],[76,6,2,1,3,27,15,17,88,11,8,21,4,78,103,101,0]),([w154,w0,w4,w3,w2,w1],[77,5,78,4,1,21,16,10,2,81,8,3,163,76,79,0]),([w0,w4,w3,w86,w2,w1,w54],[1,2,16,21,11,18,5,24,20,8,38,3,19,77,12,30,4,6,81,80,0]),([w39,w50,w0,w4,w3,w1],[103,18,78,12,6,128,76,16,11,5,79,0]),([w47,w0,w4,w3,w2,w1],[78,77,5,4,10,136,2,22,3,79,76,0]),([w19,w0,w4,w6,w3,w2,w1],[3,1,18,5,21,2,79,76,8,7,20,19,12,4,45,82,81,111,0]),([w15,w0,w4,w6,w3,w1],[76,3,18,22,21,5,4,2,143,11,78,101,79,104,81,86,0]),([w8,w64,w0,w4,w2,w1],[82,7,11,2,4,1,22,10,39,78,12,76,17,5,79,113,0]),([w8,w22,w0,w4,w2,w1],[82,3,4,5,2,1,78,12,81,7,21,16,10,40,35,0]),([w22,w0,w4,w3,w2,w1,w54],[2,1,3,11,5,20,18,12,21,22,8,19,30,4,6,81,83,82,0])]
noncomputable def s10_G6x21:=[([w0,w4,w36,w3,w2,w1],[78,76,10,3,18,5,139,77,81,0]),([w0,w4,w3,w2,w1,w124],[76,81,12,2,5,11,6,148,3,16,4,84,77,114,82,0]),([w15,w22,w0,w4,w3,w2,w1],[3,1,2,4,12,20,18,82,6,22,8,7,14,19,21,63,76,81,111,83,0]),([w17,w0,w4,w3,w9,w2,w1],[1,6,4,3,12,7,29,2,16,79,23,38,15,14,13,5,18,30,76,80,92,77,78,0]),([w16,w0,w4,w3,w9,w2,w1],[1,6,4,29,2,12,80,3,16,8,44,15,14,13,5,18,30,76,79,77,92,78,0]),([w20,w0,w4,w3,w9,w2,w1],[12,1,16,4,2,6,21,76,79,29,8,41,14,18,30,81,77,80,92,0]),([w28,w0,w4,w3,w9,w2,w1],[21,1,16,3,4,7,6,2,29,23,24,62,14,18,81,76,92,79,77,80,0]),([w11,w0,w3,w2,w1,w12],[88,3,6,19,17,1,2,11,83,4,8,7,32,15,76,10,82,77,79,96,0]),([w0,w7,w14,w3,w2,w1],[37,14,2,1,5,15,11,13,91,24,9,95,27,81,78,33,77,82,76,0])]
noncomputable def s10_G6x22:=[([w15,w50,w0,w4,w3,w1],[104,12,1,18,3,2,76,22,4,20,16,179,5,78,79,81,0]),([w0,w4,w3,w211,w1],[76,78,24,5,4,22,3,6,23,80,12,81,0]),([w0,w4,w24,w2,w1],[76,10,3,2,4,5,12,90,18,22,77,81,0]),([w0,w4,w3,w2,w1,w147],[80,81,4,12,2,7,78,22,79,8,5,76,0]),([w0,w4,w3,w2,w1,w224],[77,5,12,81,21,2,18,1,7,11,130,78,30,76,79,0]),([w0,w4,w3,w2,w1,w37],[81,2,21,37,1,5,11,18,16,28,122,76,20,79,30,82,84,77,0]),([w0,w4,w6,w3,w2,w1,w37],[2,1,7,18,5,21,79,8,20,19,76,16,11,45,122,111,82,0]),([w0,w4,w3,w2,w397,w1],[76,78,21,11,3,1,4,16,2,82,7]),([w0,w4,w3,w2,w1,w145],[78,81,2,4,5,82,7,1,22,79,16,12,76,0]),([w0,w4,w14,w2,w1,w12],[78,11,1,2,4,82,24,12,21,33,16,32,7,20,10,81,0]),([w0,w4,w3,w9,w1,w54],[76,21,2,7,16,5,159,11,30,36,4,12,79,87,0])]
noncomputable def s10_G6x23:=[([w18,w17,w0,w4,w3,w2,w1],[1,12,3,6,11,5,29,80,4,18,2,16,23,38,15,13,31,77,81,78,76,100,0]),([w18,w16,w0,w4,w3,w2,w1],[1,12,2,6,11,29,5,80,4,18,3,16,8,44,15,13,31,79,77,76,78,100,0]),([w245,w0,w4,w3,w2,w1],[77,5,12,81,76,6,1,20,11,4,23,3,24,10,78,85,0]),([w18,w20,w0,w4,w3,w2,w1],[12,1,16,11,5,2,6,4,18,29,8,9,77,80,81,76,100,0]),([w0,w94,w3,w2,w1],[80,25,17,9,2,7,10,76,14,1,5,117,0]),([w0,w4,w3,w2,w1,w71],[80,81,4,12,3,28,78,7,23,24,1,5,77,79,76,0]),([w0,w4,w3,w386,w1],[76,78,10,2,7,5,4,8,80,12,16]),([w28,w11,w0,w3,w2,w1],[88,21,77,6,15,19,17,4,11,2,3,80,76,79,81,0]),([w8,w0,w4,w6,w2,w1],[3,1,21,22,5,16,10,2,113,78,7,76,0])]
noncomputable def s10_D6:=(BN (BN (BN (BN (BN (BL s10_G6x0) (BN (BL s10_G6x1) (BL s10_G6x2))) (BN (BN (BL s10_G6x3) (BL s10_G6x4)) (BL s10_G6x5))) (BL s10_G6x6)) (BN (BN (BN (BL s10_G6x7) (BL s10_G6x8)) (BN (BL s10_G6x9) (BN (BL s10_G6x10) (BL s10_G6x11)))) (BL s10_G6x12))) (BN (BN (BN (BL s10_G6x13) (BL s10_G6x14)) (BN (BN (BL s10_G6x15) (BL s10_G6x16)) (BN (BL s10_G6x17) (BL s10_G6x18)))) (BN (BL s10_G6x19) (BN (BN (BL s10_G6x20) (BL s10_G6x21)) (BN (BL s10_G6x22) (BL s10_G6x23))))))
set_option maxHeartbeats 0 in theorem s10_C6x0 : K true s10_T s10_t 5 s10_D5 s10_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x1 : K true s10_T s10_t 5 s10_D5 s10_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x2 : K true s10_T s10_t 5 s10_D5 s10_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x3 : K true s10_T s10_t 5 s10_D5 s10_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x4 : K true s10_T s10_t 5 s10_D5 s10_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x5 : K true s10_T s10_t 5 s10_D5 s10_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x6 : K true s10_T s10_t 5 s10_D5 s10_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x7 : K true s10_T s10_t 5 s10_D5 s10_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x8 : K true s10_T s10_t 5 s10_D5 s10_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x9 : K true s10_T s10_t 5 s10_D5 s10_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x10 : K true s10_T s10_t 5 s10_D5 s10_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x11 : K true s10_T s10_t 5 s10_D5 s10_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x12 : K true s10_T s10_t 5 s10_D5 s10_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x13 : K true s10_T s10_t 5 s10_D5 s10_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x14 : K true s10_T s10_t 5 s10_D5 s10_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x15 : K true s10_T s10_t 5 s10_D5 s10_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x16 : K true s10_T s10_t 5 s10_D5 s10_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x17 : K true s10_T s10_t 5 s10_D5 s10_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x18 : K true s10_T s10_t 5 s10_D5 s10_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x19 : K true s10_T s10_t 5 s10_D5 s10_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x20 : K true s10_T s10_t 5 s10_D5 s10_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x21 : K true s10_T s10_t 5 s10_D5 s10_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x22 : K true s10_T s10_t 5 s10_D5 s10_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C6x23 : K true s10_T s10_t 5 s10_D5 s10_G6x23 = true := rfl
theorem s10_I6 : LevelNT true s10_T 6 s10_D6 := (LN (LN (LN (LN (LN (LL s10_B s10_W s10_I5 s10_C6x0) (LN (LL s10_B s10_W s10_I5 s10_C6x1) (LL s10_B s10_W s10_I5 s10_C6x2))) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x3) (LL s10_B s10_W s10_I5 s10_C6x4)) (LL s10_B s10_W s10_I5 s10_C6x5))) (LL s10_B s10_W s10_I5 s10_C6x6)) (LN (LN (LN (LL s10_B s10_W s10_I5 s10_C6x7) (LL s10_B s10_W s10_I5 s10_C6x8)) (LN (LL s10_B s10_W s10_I5 s10_C6x9) (LN (LL s10_B s10_W s10_I5 s10_C6x10) (LL s10_B s10_W s10_I5 s10_C6x11)))) (LL s10_B s10_W s10_I5 s10_C6x12))) (LN (LN (LN (LL s10_B s10_W s10_I5 s10_C6x13) (LL s10_B s10_W s10_I5 s10_C6x14)) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x15) (LL s10_B s10_W s10_I5 s10_C6x16)) (LN (LL s10_B s10_W s10_I5 s10_C6x17) (LL s10_B s10_W s10_I5 s10_C6x18)))) (LN (LL s10_B s10_W s10_I5 s10_C6x19) (LN (LN (LL s10_B s10_W s10_I5 s10_C6x20) (LL s10_B s10_W s10_I5 s10_C6x21)) (LN (LL s10_B s10_W s10_I5 s10_C6x22) (LL s10_B s10_W s10_I5 s10_C6x23))))))
noncomputable def s10_G7x0:=[([w51,w0,w4,w3,w2,w1],[78,22,80,16,4,2,5,1,79,76,8,49,3,12,77,89,85,0]),([w43,w0,w4,w3,w2,w1],[78,76,29,21,1,7,4,5,2,23,55,16,80,85,89,77,0]),([w0,w4,w3,w86,w2,w1],[78,77,5,10,1,4,2,21,16,18,8,38,3,171,84,76,0]),([w64,w0,w4,w3,w2,w1],[82,7,22,78,11,1,4,21,2,76,79,5,61,123,89,0]),([w8,w0,w4,w3,w2,w1],[3,115,4,2,5,78,16,22,1,7,81,11,10,12,35,77,76,89,102,0]),([w22,w0,w4,w3,w2,w1],[82,3,5,78,1,4,21,7,2,6,18,16,10,19,12,35,76,102,0]),([w11,w0,w3,w2,w1],[6,15,3,21,89,4,11,2,1,76,10,77,17,8,85,78,0]),([w30,w0,w3,w2,w1],[9,6,5,13,4,3,89,2,78,1,17,7,77,76,15,85,84,0]),([w0,w4,w6,w3,w2,w1],[2,123,22,7,78,21,1,18,5,76,6,79,20,45,77,89,0]),([w18,w0,w4,w3,w2,w1],[2,100,16,12,7,11,1,6,5,79,76,29,81,4,20,13,31,84,77,82,89,92,0]),([w50,w0,w4,w3,w2,w1],[77,18,12,1,10,2,21,11,78,3,16,76,141,79,55,89,0])]
noncomputable def s10_G7x1:=[([w0,w4,w3,w2,w31,w1],[76,6,21,77,1,7,10,78,16,168,12,49,2,11,89,0]),([w0,w4,w3,w9,w2,w1],[2,37,1,12,92,16,4,6,76,79,29,20,13,21,5,30,84,77,82,89,100,0]),([w83,w0,w4,w3,w2,w1],[78,77,5,1,6,21,16,4,3,18,2,23,44,166,84,0]),([w35,w0,w4,w3,w2,w1],[77,5,1,12,4,29,2,78,21,16,22,182,3,52,89,76,0]),([w0,w7,w3,w2,w1],[15,3,14,5,89,19,13,1,2,9,7,77,20,16,76,23,85,0]),([w0,w4,w3,w2,w1,w61],[77,5,12,1,4,29,3,78,21,16,22,133,24,7,41,2,81,89,76,0])]
noncomputable def s10_G7x2:=[([w15,w0,w4,w3,w2,w1],[76,3,21,18,2,4,22,147,12,16,5,6,31,89,77,84,82,92,0]),([w0,w4,w3,w2,w1,w12],[78,82,3,1,5,4,16,2,7,6,18,19,32,12,10,81,115,89,76,0]),([w39,w0,w4,w3,w2,w1],[76,6,2,1,3,22,5,12,78,16,150,21,61,77,89,123,0]),([w17,w0,w4,w3,w2,w1],[78,11,28,80,12,3,10,1,4,2,23,38,7,5,85,89,77,76,0]),([w16,w0,w4,w3,w2,w1],[78,22,80,11,2,12,6,1,4,3,8,44,24,5,85,89,77,76,0]),([w20,w0,w4,w3,w2,w1],[78,11,80,16,2,21,4,1,6,18,3,8,41,19,77,85,89,76,0]),([w28,w0,w4,w3,w2,w1],[78,80,21,4,3,5,1,10,7,18,2,23,52,19,12,81,77,85,89,76,0]),([w0,w4,w3,w2,w400,w1],[76,78,10,3,1,2,4,82,45,21,12,16,5,11,0]),([w0,w4,w14,w3,w2,w1],[2,102,11,7,4,12,78,22,21,1,24,20,5,10,16,32,77,76,115,0]),([w0,w4,w3,w2,w1,w54],[76,21,2,18,3,5,22,11,107,12,16,81,30,4,6,89,84,77,82,100,0])]
noncomputable def s10_D7:=(BN (BN (BL s10_G7x0) (BL s10_G7x1)) (BL s10_G7x2))
set_option maxHeartbeats 0 in theorem s10_C7x0 : K true s10_T s10_t 6 s10_D6 s10_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x1 : K true s10_T s10_t 6 s10_D6 s10_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s10_C7x2 : K true s10_T s10_t 6 s10_D6 s10_G7x2 = true := rfl
theorem s10_I7 : LevelNT true s10_T 7 s10_D7 := (LN (LN (LL s10_B s10_W s10_I6 s10_C7x0) (LL s10_B s10_W s10_I6 s10_C7x1)) (LL s10_B s10_W s10_I6 s10_C7x2))
noncomputable def s10_G8x0:=[([w0,w4,w3,w2,w1],[2,85,12,4,22,7,6,5,1,16,11,21,20,0])]
noncomputable def s10_D8:=(BL s10_G8x0)
theorem s10_C8x0 : K true s10_T s10_t 7 s10_D7 s10_G8x0 = true := rfl
theorem s10_I8 : LevelNT true s10_T 8 s10_D8 := (LL s10_B s10_W s10_I7 s10_C8x0)
theorem s10_L : LowN true s10_R s10_T 9 := lowSearchT s10_B s10_I8 48 (rfl)
def s11_T : Nat := 0x1efe1efe1efe1efe1efe1efe1efe1efe
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s11_B s2_B s2_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0:=[([w0,w4,w3,w2],[1])]
noncomputable def s11_D4:=(BL s11_G4x0)
theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchT s11_B s11_I4 5 (rfl)
def s12_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  intro s hs; cases hs
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,8,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D0 : BTree StP := BL []
theorem s12_I0 : LevelNT true s12_T 0 s12_D0 := levelEmpty
noncomputable def s12_G1x0:=[([w195,w3],[1,2]),([w0,w330],[1,3,2])]
noncomputable def s12_D1:=(BL s12_G1x0)
theorem s12_C1x0 : K true s12_T s12_t 0 s12_D0 s12_G1x0 = true := rfl
theorem s12_I1 : LevelNT true s12_T 1 s12_D1 := (LL s12_B s12_W s12_I0 s12_C1x0)
noncomputable def s12_G2x0:=[([w0,w23,w3],[1,2,3,4,6,0]),([w25,w0,w3],[1,5,3]),([w0,w40,w3],[3,4,1]),([w30,w0,w3],[3,4,7,2,0])]
noncomputable def s12_D2:=(BL s12_G2x0)
set_option maxHeartbeats 0 in theorem s12_C2x0 : K true s12_T s12_t 1 s12_D1 s12_G2x0 = true := rfl
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := (LL s12_B s12_W s12_I1 s12_C2x0)
noncomputable def s12_G3x0:=[([w0,w4,w3],[1,2,4,6,8,5,0])]
noncomputable def s12_D3:=(BL s12_G3x0)
theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearchT s12_B s12_I3 63 (rfl)
def s13_T : Nat := 0x3ee03ee03ee03ee03ee03ee03ee03ee
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s13_B s12_B s12_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s13_t : Tabs := (1,0,s13_C.map (mkCut true s13_Z),RE,RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D3 : BTree StP := BL []
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := levelEmpty
noncomputable def s13_G4x0:=[([w0,w4,w3,w2],[1])]
noncomputable def s13_D4:=(BL s13_G4x0)
theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
theorem s13_L : LowN true s13_R s13_T 5 := lowSearchT s13_B s13_I4 5 (rfl)
def s14_T : Nat := 0x2cc02cc02cc02cc02cc02cc02cc02cc
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s14_B s12_B s12_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D3 : BTree StP := BL []
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := levelEmpty
noncomputable def s14_G4x0:=[([w0,w4,w3,w2],[1])]
noncomputable def s14_D4:=(BL s14_G4x0)
theorem s14_C4x0 : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_C4x0)
theorem s14_L : LowN true s14_R s14_T 5 := lowSearchT s14_B s14_I4 5 (rfl)
def s15_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := []
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  intro s hs; cases hs
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s15_t : Tabs := (0,9,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (3,5))) (RN (RL (4,5)) (RL (4,6)))) (RN (RN (RL (4,0)) (RL (3,6))) (RN (RL (2,0)) (RL (1,5))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D0 : BTree StP := BL []
theorem s15_I0 : LevelNT true s15_T 0 s15_D0 := levelEmpty
noncomputable def s15_G1x0:=[([w40,w3],[1,3])]
noncomputable def s15_D1:=(BL s15_G1x0)
theorem s15_C1x0 : K true s15_T s15_t 0 s15_D0 s15_G1x0 = true := rfl
theorem s15_I1 : LevelNT true s15_T 1 s15_D1 := (LL s15_B s15_W s15_I0 s15_C1x0)
noncomputable def s15_G2x0:=[([w40,w3],[1,3,2,5]),([w4,w40,w3],[2,6,4]),([w0,w40,w3],[2,5,1]),([w99,w4,w3],[6,2,1,3,0]),([w30,w0,w3],[4,7,1,3,0])]
noncomputable def s15_D2:=(BL s15_G2x0)
set_option maxHeartbeats 0 in theorem s15_C2x0 : K true s15_T s15_t 1 s15_D1 s15_G2x0 = true := rfl
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := (LL s15_B s15_W s15_I1 s15_C2x0)
noncomputable def s15_G3x0:=[([w0,w4,w3],[1,4,2,3,7,8,9,0])]
noncomputable def s15_D3:=(BL s15_G3x0)
theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
theorem s15_L : LowN true s15_R s15_T 4 := lowSearchT s15_B s15_I3 63 (rfl)
def s16_T : Nat := 0xa8eca8eca8eca8eca8eca8eca8eca8ec
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := []
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  intro s hs; cases hs
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s16_t : Tabs := (0,8,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RN (RL (5,4)) (RL (5,9)))) (RN (RN (RL (11,10)) (RL (11,9))) (RN (RL (2,4)) (RL (2,10))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D2 : BTree StP := BL []
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := levelEmpty
noncomputable def s16_G3x0:=[([w0,w4,w3,w2],[1,2,3,5,6,4,7,8])]
noncomputable def s16_D3:=(BL s16_G3x0)
theorem s16_C3x0 : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := rfl
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_C3x0)
theorem s16_L : LowN true s16_R s16_T 4 := lowSearchT s16_B s16_I3 5 (rfl)
def s17_T : Nat := 0x3a8eeec03a8eeec03a8eeec03a8eeec
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,2,18)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[0,3,1,4]),(0x33333333333333333333333333333333,6,[0,3,4,2]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0,1,2,4]),(0x55005500550055005500550055005500,4,[1,2,4]),(0x22222222222222222222222222222222,4,[2,3,4]),(0x33330000333300003333000033330000,4,[0,3,2]),(0x55555555555555555555555555555555,5,[3,1,2,4]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2,4]),(0x33003300330033003300330033003300,3,[0,4,2]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[1,3,4])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s17_B s4_B s4_L rfl,mkSlice (w:=0) s17_B s6_B s6_L rfl,mkSlice (w:=1) s17_B s11_B s11_L rfl,mkSlice (w:=8) s17_B s13_B s13_L rfl,mkSlice (w:=8) s17_B s12_B s12_L rfl,mkSlice (w:=1) s17_B s2_B s2_L rfl,mkSlice (w:=16) s17_B s1_B s1_L rfl,mkSlice (w:=0) s17_B s14_B s14_L rfl,mkSlice (w:=17) s17_B s15_B s15_L rfl,mkSlice (w:=4) s17_B s9_B s9_L rfl,mkSlice (w:=0) s17_B s16_B s16_L rfl,mkSlice (w:=8) s17_B s5_B s5_L rfl,mkSlice (w:=1) s17_B s2_B s2_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (6,[])) (RL (1,[(0,0,1)]))) (RL (0,[(0,1,3),(2,1,2)]))) (RN (RN (RL (6,[(2,0,1)])) (RL (0,[(2,0,1),(2,1,2)]))) (RL (0,[(1,1,3)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,1)]))) (RL (1,[(0,1,2),(2,0,4)]))) (RN (RL (0,[(3,1,2)])) (RL (0,[(0,1,3),(1,0,4)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(2,0,2)]))) (RL (0,[(0,1,3),(3,4,0),(1,1,2)]))) (RN (RN (RL (0,[(0,1,2)])) (RL (0,[(2,0,3)]))) (RL (1,[(2,1,3)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,1),(3,4,3),(1,1,2)]))) (RL (0,[(0,0,1),(1,4,2)]))) (RN (RL (5,[(0,0,2)])) (RL (0,[(2,0,1),(1,4,2)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (3,[(1,0,1)]))) (RL (0,[(1,1,2)]))) (RN (RN (RL (0,[(1,2,3)])) (RL (0,[(1,0,3)]))) (RL (1,[(0,1,3)])))) (RN (RN (RN (RL (4,[(1,0,1)])) (RL (0,[(2,0,1)]))) (RL (0,[(0,1,3),(0,0,1)]))) (RN (RL (0,[(0,1,3),(1,4,2)])) (RL (0,[(1,2,3),(0,4,1)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (0,[(0,0,1),(3,4,3)]))) (RL (0,[(0,1,3),(3,4,0)]))) (RN (RL (5,[(0,1,2)])) (RL (0,[(3,1,3),(1,1,2)])))) (RN (RN (RN (RL (7,[(1,1,2)])) (RL (0,[(2,0,1),(1,0,3)]))) (RL (1,[(0,0,1),(0,1,2)]))) (RN (RL (0,[(1,0,2),(2,0,1)])) (RL (1,[(2,0,1),(3,4,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (1,[(2,0,1)]))) (RL (0,[(0,0,3)]))) (RN (RN (RL (1,[(0,1,2)])) (RL (0,[(0,1,3),(2,0,1)]))) (RL (0,[(2,1,3)])))) (RN (RN (RN (RL (8,[(1,0,1)])) (RL (0,[(2,0,2),(3,4,3)]))) (RL (0,[(1,0,2),(2,0,1),(3,5,3)]))) (RN (RL (0,[(0,0,1),(1,1,2)])) (RL (0,[(3,2,3)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (0,[(0,0,1)]))) (RL (0,[(2,0,1),(3,4,3)]))) (RN (RN (RL (2,[(0,2,3),(1,0,1)])) (RL (0,[(3,0,3),(0,1,3)]))) (RL (1,[(2,1,3),(0,1,2)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,1),(3,4,3),(2,1,2)]))) (RL (0,[(1,1,2),(0,4,3)]))) (RN (RL (0,[(2,1,2)])) (RL (0,[(1,0,2)])))))) (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(1,0,2),(0,4,1)]))) (RL (0,[(0,1,3),(1,1,2)]))) (RN (RN (RL (3,[(1,0,1),(1,1,2)])) (RL (0,[(1,0,3),(0,1,3)]))) (RL (0,[(0,1,3),(3,4,0),(2,1,2)])))) (RN (RN (RN (RL (12,[])) (RL (0,[(2,0,1),(3,4,3),(1,0,3)]))) (RL (0,[(1,1,2),(0,4,0)]))) (RN (RL (0,[(0,1,3)])) (RL (0,[(3,1,3),(2,1,2)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (0,[(0,0,1),(2,1,2)]))) (RL (6,[(0,0,2)]))) (RN (RL (0,[(3,1,3),(1,4,2)])) (RL (0,[(0,2,3)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(2,0,1),(1,1,2)]))) (RL (0,[(3,1,3)]))) (RN (RL (4,[(3,1,2)])) (RL (2,[(0,2,3)]))))))))
def s17_t : Tabs := (86,51,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RN (RN (RL (5,1)) (RL (24,26))) (RN (RL (3,1)) (RL (24,0)))) (RN (RN (RL (24,16)) (RL (6,22))) (RL (6,4)))) (RN (RN (RN (RL (2,4)) (RL (2,8))) (RL (19,17))) (RN (RN (RL (25,27)) (RL (9,17))) (RL (13,12))))) (RN (RN (RN (RN (RL (9,1)) (RL (6,16))) (RN (RL (15,27)) (RL (15,28)))) (RN (RN (RL (6,18)) (RL (23,26))) (RL (25,29)))) (RN (RN (RN (RL (2,0)) (RL (24,12))) (RL (24,20))) (RN (RN (RL (10,26)) (RL (21,27))) (RL (24,22)))))) (RN (RN (RN (RN (RN (RL (19,18)) (RL (14,12))) (RN (RL (13,29)) (RL (23,22)))) (RN (RN (RL (24,8)) (RL (21,4))) (RL (2,1)))) (RN (RN (RN (RL (9,8)) (RL (11,27))) (RL (25,26))) (RN (RN (RL (10,12)) (RL (3,18))) (RL (21,29))))) (RN (RN (RN (RN (RL (5,4)) (RL (23,31))) (RL (19,27))) (RN (RN (RL (23,27)) (RL (9,0))) (RL (11,18)))) (RN (RN (RN (RL (24,28)) (RL (14,28))) (RL (21,17))) (RN (RN (RL (2,18)) (RL (5,12))) (RL (13,1))))))),RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D2 : BTree StP := BL []
theorem s17_I2 : LevelNT true s17_T 2 s17_D2 := levelEmpty
noncomputable def s17_G3x0:=[([w155,w10,w2,w41],[26,3,9,6,4,2,31,39,10]),([w102,w4,w53,w9],[2,9,12,11,52,53,55]),([w62,w40,w10,w41],[4,2,10,6,23])]
noncomputable def s17_D3:=(BL s17_G3x0)
set_option maxHeartbeats 0 in theorem s17_C3x0 : K true s17_T s17_t 2 s17_D2 s17_G3x0 = true := rfl
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := (LL s17_B s17_W s17_I2 s17_C3x0)
noncomputable def s17_G4x0:=[([w67,w10,w2,w60,w1],[6,2,3,22,1,14,15,9,11,10]),([w43,w62,w40,w10,w1],[10,11,17,6,5,2,3,4,26,23,0]),([w67,w62,w4,w10,w1],[2,6,10,11,7,88]),([w0,w53,w10,w2,w60],[4,3,10,12,2,6,11,18,57,52]),([w0,w10,w2,w106,w1],[6,2,1,8,3,9,53])]
noncomputable def s17_G4x1:=[([w40,w206,w10,w2,w1],[5,11,10,6,2,17,71]),([w102,w10,w2,w1,w59],[4,9,8,11,5,12,53,35,52,56,95]),([w89,w162,w0,w4,w1],[6,2,5,11,10,14,23]),([w158,w62,w0,w4,w1],[6,2,11,10,5,23,7,13,59]),([w10,w2,w88,w60,w1],[22,6,1,3,5,43,4,56,52]),([w0,w4,w53,w9,w98],[4,10,12,2,11,1,7,24,9,53,0]),([w0,w103,w10,w9,w1],[4,1,5,8,2,9,7,11,10,56,61]),([w51,w0,w10,w60,w1],[1,5,31,12,3,4,2,6,56]),([w0,w117,w10,w9,w1],[6,17,8,3,2,9,12,10,52]),([w43,w0,w10,w60,w1],[1,31,9,11,12,3,6,4,28,53,56]),([w264,w0,w53,w10,w2],[4,3,10,12,6,61,9,2])]
noncomputable def s17_G4x2:=[([w0,w194,w10,w2,w1],[4,8,1,9,3,2,5,56]),([w62,w0,w4,w10,w41],[4,10,11,6,5,2,7,128,0]),([w102,w4,w53,w2,w1],[2,6,26,12,9,10,35,53,95,57,0]),([w0,w10,w208,w2,w59],[6,2,1,12,3,7,18,52,53,57]),([w0,w10,w2,w41,w106],[6,1,8,11,5,4,53,2,73]),([w75,w0,w3,w41,w106],[4,1,8,3,9,2,15,26,53,54])]
noncomputable def s17_G4x3:=[([w89,w0,w53,w2,w59],[6,2,1,3,11,9,52,12,18,53]),([w155,w4,w3,w2,w41],[26,1,22,3,9,4,6,23,39,10,64,0]),([w0,w10,w142,w382,w2],[6,2,1,8,3,9,65]),([w40,w10,w2,w41],[6,26,9,10,2,4,22,3,73,71,0]),([w102,w4,w10,w9,w1],[2,9,12,11,4,8,26,53,55,0]),([w0,w53,w2,w98,w59],[4,5,2,6,35,1,31,10,11,21,18,3,53]),([w0,w10,w2,w123,w59],[6,2,1,8,3,53,5,52]),([w0,w10,w2,w123,w401],[6,2,1,8,3,53,11,5])]
noncomputable def s17_D4:=(BN (BN (BL s17_G4x0) (BL s17_G4x1)) (BN (BL s17_G4x2) (BL s17_G4x3)))
set_option maxHeartbeats 0 in theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C4x1 : K true s17_T s17_t 3 s17_D3 s17_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C4x2 : K true s17_T s17_t 3 s17_D3 s17_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C4x3 : K true s17_T s17_t 3 s17_D3 s17_G4x3 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LN (LN (LL s17_B s17_W s17_I3 s17_C4x0) (LL s17_B s17_W s17_I3 s17_C4x1)) (LN (LL s17_B s17_W s17_I3 s17_C4x2) (LL s17_B s17_W s17_I3 s17_C4x3)))
noncomputable def s17_G5x0:=[([w0,w4,w103,w3,w9,w1],[2,1,4,20,16,9,27,13,3,54,98,55,0]),([w0,w4,w117,w3,w9,w1],[1,2,8,6,17,20,16,53,54,0]),([w51,w0,w4,w3,w60,w1],[1,15,13,9,3,4,2,8,6,12,40,59,52,60,0]),([w43,w4,w3,w105,w1],[25,1,16,22,4,2,18,29,9,56,54,59,55]),([w43,w0,w4,w3,w60,w1],[1,15,8,33,20,3,6,53,22,28,59,64,58,0]),([w176,w0,w4,w3,w2,w1],[2,20,1,8,7,4,3,53,13,5,15,59,64]),([w306,w0,w4,w10,w2,w1],[3,4,5,1,9,61,12,10,19,42,7,57,70,58]),([w4,w3,w9,w88,w144,w1],[1,22,2,8,4,37,3,14,54,30,59,55]),([w4,w3,w2,w88,w60,w1],[1,2,16,20,4,3,8,22,51,59,53,54,55,0])]
noncomputable def s17_G5x1:=[([w62,w51,w0,w4,w10,w1],[11,4,12,10,2,9,1,6,5,47,32,19,7,56,77,62]),([w0,w4,w53,w10,w9,w2],[2,6,10,3,11,5,1,52,7,14,57,80,53,0]),([w67,w4,w10,w9,w2,w1],[2,1,5,8,11,3,68,7,14,10,63,53,92,0]),([w0,w4,w10,w142,w2],[4,10,9,12,11,5,1,2,6,61,3,14,57,7,54,125,0]),([w89,w0,w10,w2,w1,w59],[4,11,5,6,53,2,8,1,12,3,32,76,0]),([w43,w62,w0,w4,w10,w1],[11,6,10,12,29,5,3,4,30,1,28,7,53,131,0]),([w0,w4,w10,w2,w385,w1],[2,3,1,14,8,4,53,11,7,5,63,66,70,52]),([w0,w4,w380,w10,w2,w1],[2,3,19,10,6,14,4,53,21,5,24,9,63,57]),([w89,w127,w0,w4,w2,w1],[6,2,5,9,11,18,14,27,24,13,10,57,54]),([w0,w10,w2,w98,w1,w59],[6,2,11,5,12,8,31,53,1,3,52,56,77,78,0]),([w0,w10,w2,w60,w1],[6,2,8,1,3,5,11,12,19,52,63,69,0])]
noncomputable def s17_G5x2:=[([w75,w0,w4,w3,w41,w1],[1,4,8,7,3,68,21,5,20,60]),([w43,w175,w0,w4,w3,w1],[1,8,17,6,15,7,30,3,13,9,28,5,53,59,52,64]),([w67,w4,w3,w2,w60,w1],[2,1,15,4,8,22,59,40,54,53,55,0]),([w0,w4,w353,w3,w2,w1],[7,4,3,2,1,13,27,9,5,15,65,55]),([w0,w4,w3,w2,w106,w1],[2,3,4,15,1,20,8,13,53,7,0]),([w67,w75,w4,w3,w1],[68,1,3,7,4,2,15,59,54,23,103,5,10])]
noncomputable def s17_G5x3:=[([w0,w40,w141,w10,w2,w1],[10,19,2,5,3,17,9,14,4,26,8,12,23,73,66,72]),([w0,w4,w379,w10,w2,w1],[4,3,14,11,10,6,2,7,5,8,12,19,23,63,66,65,59]),([w0,w4,w381,w10,w2,w1],[4,11,18,6,14,1,5,2,7,57,9,24,60]),([w43,w40,w10,w2,w1],[61,17,71,5,11,6,10,4,2,9,0]),([w0,w4,w10,w2,w41,w1],[4,3,5,1,8,68,61,7,14,53,0]),([w324,w4,w10,w2,w1],[91,12,11,10,2,1,66,57,5,4,7,14,54,53]),([w67,w4,w10,w2,w1],[68,1,62,11,6,10,2,5,7,3,88,0]),([w0,w4,w10,w2,w123],[62,11,2,1,3,4,5,8,12,53,57,7,0]),([w0,w103,w10,w2,w1],[62,11,4,10,9,13,12,2,5,1,61,56,67,0]),([w51,w0,w4,w10,w9,w1],[3,2,5,27,1,9,11,4,61,6,7,10,54,0]),([w0,w117,w10,w2,w1],[62,17,11,6,2,10,5,9,12,8,52,67,0]),([w43,w0,w4,w10,w9,w1],[5,1,6,11,3,9,61,4,28,7,23,53,54,0])]
noncomputable def s17_G5x4:=[([w0,w4,w206,w10,w2,w1],[29,9,19,10,5,6,3,53,17,14,1,57,67,0]),([w0,w10,w9,w2,w60,w1],[6,8,1,2,5,52,3,53,0]),([w62,w0,w40,w10,w2,w1],[11,10,2,5,17,62,3,4,43,19,73,0]),([w62,w0,w4,w10,w9,w1],[4,12,11,6,2,3,5,1,7,47,24,87,52,105,53,0]),([w162,w0,w4,w10,w2,w1],[4,11,10,6,14,5,2,12,59,3,7,60,52,0]),([w4,w10,w9,w2,w88,w1],[5,8,2,6,1,14,11,7,61,19,3,56,66,0]),([w127,w114,w0,w4,w2,w1],[9,12,19,7,11,6,61,33,10,58,57]),([w65,w0,w4,w3,w2,w41],[1,3,4,15,8,9,7,55,53,5,37,58])]
noncomputable def s17_G5x5:=[([w0,w4,w53,w2,w98,w1],[4,5,12,2,10,1,6,14,7,23,24,3,53,77,57,52,0]),([w0,w4,w10,w2,w123,w1],[2,3,12,4,1,8,5,53,7,78,0]),([w51,w0,w4,w191,w3,w1],[7,1,20,4,2,3,21,24,6,12,5,59]),([w75,w76,w0,w4,w3,w1],[1,4,8,2,9,3,7,21,5,54]),([w158,w0,w4,w10,w2,w1],[6,2,3,11,10,14,13,5,8,52,63,59,57,0]),([w0,w192,w10,w2,w1],[62,11,2,6,10,3,12,52,63,53]),([w176,w0,w4,w3,w2,w41],[1,3,4,8,9,7,15,13,26,2,5,37,53,58,55]),([w0,w53,w10,w2,w59],[61,9,12,4,10,5,11,6,2,35,19,18,0]),([w15,w62,w0,w4,w10,w1],[2,6,19,12,5,24,1,9,30,11,3,7,53,106,52]),([w4,w40,w3,w2,w41],[1,9,10,2,8,26,4,22,3,93,114,115,58,0]),([w4,w3,w2,w41,w61],[68,7,1,8,22,3,4,127,54,5]),([w301,w0,w4,w10,w2,w1],[6,2,10,11,3,14,13,5,27,32,56,57,67,58])]
noncomputable def s17_G5x6:=[([w0,w4,w194,w3,w2,w1],[4,3,2,1,20,18,15,8,9,7,21,0]),([w0,w4,w10,w142,w2,w1],[4,3,12,2,1,5,61,9,7,58,57]),([w89,w0,w4,w53,w2,w1],[6,2,5,1,3,10,14,52,9,57,53,76,0]),([w0,w4,w10,w2,w41],[53,11,4,1,8,5,9,6,10,3,66,7,14,68,93,0]),([w62,w0,w10,w2,w1,w59],[4,11,5,6,1,12,2,21,3,32,19,14,53,52,75,0])]
noncomputable def s17_G5x7:=[([w65,w0,w103,w3,w2,w1],[7,1,8,20,4,9,2,16,55,5,15,56,58]),([w76,w0,w4,w10,w2,w1],[4,9,2,1,8,5,3,10,7,14,19,18,56,0]),([w114,w0,w4,w53,w2,w1],[7,12,3,6,1,61,9,57,91,58]),([w161,w0,w4,w53,w2,w1],[3,12,4,2,7,10,6,17,1,9,35,55,57,52,56,63]),([w0,w141,w10,w2,w1,w59],[4,11,5,19,29,14,1,21,6,2,12,31,3,53]),([w0,w4,w10,w208,w2,w1],[4,12,3,2,5,6,10,57,7,52,75,0]),([w283,w0,w4,w3,w2,w1],[8,4,3,1,7,9,13,2,21,10,5,58,64]),([w265,w0,w4,w10,w2,w1],[4,3,2,1,5,9,24,10,6,7,14,19,18,23,65,70])]
noncomputable def s17_G5x8:=[([w0,w4,w3,w2,w41,w106],[6,3,1,8,9,33,15,22,2,7,53,55,58,0]),([w114,w40,w10,w2,w1],[61,9,19,12,10,5,6,2,26,22,11,4,66,71]),([w75,w0,w4,w3,w41],[53,15,1,4,8,7,3,54,129,26,68,5,0]),([w102,w4,w10,w2,w1],[53,2,11,9,8,12,4,10,66,57,26,5,64,0]),([w0,w4,w10,w9,w98,w1],[2,11,6,12,3,8,53,13,23,9,84,62,52,0])]
noncomputable def s17_D5:=(BN (BN (BN (BL s17_G5x0) (BL s17_G5x1)) (BN (BL s17_G5x2) (BN (BL s17_G5x3) (BL s17_G5x4)))) (BN (BL s17_G5x5) (BN (BN (BL s17_G5x6) (BL s17_G5x7)) (BL s17_G5x8))))
set_option maxHeartbeats 0 in theorem s17_C5x0 : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C5x1 : K true s17_T s17_t 4 s17_D4 s17_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C5x2 : K true s17_T s17_t 4 s17_D4 s17_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C5x3 : K true s17_T s17_t 4 s17_D4 s17_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C5x4 : K true s17_T s17_t 4 s17_D4 s17_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C5x5 : K true s17_T s17_t 4 s17_D4 s17_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C5x6 : K true s17_T s17_t 4 s17_D4 s17_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C5x7 : K true s17_T s17_t 4 s17_D4 s17_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C5x8 : K true s17_T s17_t 4 s17_D4 s17_G5x8 = true := rfl
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LN (LN (LN (LL s17_B s17_W s17_I4 s17_C5x0) (LL s17_B s17_W s17_I4 s17_C5x1)) (LN (LL s17_B s17_W s17_I4 s17_C5x2) (LN (LL s17_B s17_W s17_I4 s17_C5x3) (LL s17_B s17_W s17_I4 s17_C5x4)))) (LN (LL s17_B s17_W s17_I4 s17_C5x5) (LN (LN (LL s17_B s17_W s17_I4 s17_C5x6) (LL s17_B s17_W s17_I4 s17_C5x7)) (LL s17_B s17_W s17_I4 s17_C5x8))))
noncomputable def s17_G6x0:=[([w43,w4,w40,w3,w2,w1],[55,1,17,118,82,10,117,4,8,9,6,28,58,64,0]),([w0,w4,w103,w3,w2,w1],[56,15,27,1,2,4,20,13,10,96,16,54,55,58,0]),([w51,w0,w4,w3,w9,w1],[55,7,1,54,13,27,94,3,2,4,5,98,16,60,59,0]),([w0,w4,w117,w3,w2,w1],[53,16,1,56,17,8,112,58,21,9,60,55,0]),([w43,w0,w4,w3,w9,w1],[54,17,1,55,133,13,3,8,28,6,5,53,16,59,0]),([w132,w0,w4,w3,w2,w1],[54,1,13,56,27,9,7,63,5,59]),([w0,w4,w351,w3,w2,w1],[54,1,55,7,16,9,27,25,119,15,4,116,64]),([w0,w4,w3,w2,w41,w1],[55,7,1,8,4,13,3,89,58,53,5,60,0]),([w67,w4,w3,w2,w1],[54,1,7,90,2,4,22,9,10,15,68,5,39,60,0]),([w0,w4,w3,w105,w1],[52,63,7,4,13,1,8,3,5,58,59,54,0]),([w0,w4,w138,w2,w1],[52,55,7,9,6,1,14,2,16,18,57,67,59,83])]
noncomputable def s17_G6x1:=[([w0,w4,w3,w9,w2,w60,w1],[2,8,1,6,13,52,16,3,59,69,53,0]),([w4,w3,w9,w2,w88,w1],[7,1,55,22,8,2,3,4,108,59,5,16,74,54,60,0]),([w175,w0,w4,w3,w2,w1],[52,2,1,8,17,3,59,4,15,25,36,13,6,38,21,41,58,64,57,67,53,0]),([w75,w0,w4,w3,w9,w1],[52,6,1,8,17,3,20,4,16,59,7,54,84,5,21,74,0])]
noncomputable def s17_G6x2:=[([w0,w4,w10,w9,w2,w1],[52,2,1,8,6,5,3,11,14,61,7,53,66,57,56,74,94,69,0]),([w0,w4,w3,w2,w219,w1],[52,54,1,25,13,4,8,2,3,97,60]),([w261,w0,w4,w3,w1],[52,54,17,1,3,63,5,58,55])]
noncomputable def s17_G6x3:=[([w43,w4,w3,w2,w1,w61],[55,25,1,54,130,56,2,4,29,28,0]),([w4,w3,w2,w88,w1],[63,56,55,7,4,1,22,8,3,5,58,67,59,54]),([w67,w4,w3,w9,w2,w1],[54,1,7,22,8,2,4,16,59,25,90,92,60,64,68,0]),([w75,w51,w0,w4,w3,w1],[56,15,8,18,54,1,21,9,20,123,12,5,7,59,60,0]),([w0,w4,w3,w105,w2,w1],[54,1,52,63,7,13,8,5,59,0]),([w0,w4,w3,w384,w2,w1],[52,59,6,13,8,25,1,3,55,110,58,60]),([w43,w75,w0,w4,w3,w1],[53,1,15,17,8,56,36,9,132,54,5,21,59,0]),([w169,w0,w4,w2,w1],[54,56,17,1,55,7,3,10,4,57,60]),([w279,w0,w4,w2,w1],[52,63,7,1,29,2,41,14,3,60,83,55]),([w0,w4,w3,w9,w144,w1],[54,1,13,34,52,4,20,2,8,36,3,87,59,0]),([w0,w4,w3,w2,w60,w1],[52,2,1,8,6,15,13,3,78,33,38,20,59,40,58,64,69,0])]
noncomputable def s17_G6x4:=[([w0,w4,w141,w10,w2,w1],[4,19,10,5,9,29,1,14,2,3,62,6,102,24,11,57,7,23,56,52,72,0]),([w62,w0,w4,w10,w2,w1],[6,2,10,11,12,5,1,57,104,19,62,3,7,32,24,56,86,72,52,0]),([w127,w0,w4,w10,w2,w1],[9,2,6,12,11,18,52,1,57,5,10,7,14,56,66,70,53,61,0]),([w0,w40,w10,w2,w1],[61,9,10,8,19,17,2,5,12,11,14,62,65,67,0]),([w51,w0,w4,w10,w2,w1],[62,19,56,27,1,9,5,10,6,2,4,7,11,61,57,96,0]),([w43,w0,w4,w10,w2,w1],[53,1,11,56,5,6,9,10,29,61,4,7,14,57,52,66,82,0])]
noncomputable def s17_G6x5:=[([w76,w0,w4,w3,w2,w1],[55,7,1,54,122,21,18,8,3,5,38,65,58,0]),([w0,w4,w191,w3,w2,w1],[53,2,24,17,4,3,36,10,18,21,25,8,1,59,58,64,57,67,0]),([w114,w0,w4,w10,w2,w1],[62,19,12,3,10,6,56,61,5,63,57,67,66,0]),([w161,w0,w4,w10,w2,w1],[62,3,11,10,2,56,9,5,57,6,4,61,63,52,0]),([w35,w0,w4,w3,w9,w2],[74,8,33,25,1,54,137,4,52,16,6,55]),([w89,w0,w4,w10,w2,w1],[62,11,4,10,6,5,2,3,8,53,13,32,9,72,57,52,76,0]),([w65,w51,w0,w4,w3,w2,w1],[1,8,7,15,9,38,55,27,58,6,5,37,16,52,59,60,56,0]),([w0,w4,w3,w2,w223],[55,25,60,52,9,18,7,30,58,3,67]),([w20,w0,w4,w10,w2,w1],[61,3,5,12,66,1,10,11,14,56,7,54,52,85]),([w0,w4,w3,w2,w219],[54,1,69,2,97,25,36,4,13,8,60]),([w0,w4,w3,w2,w41],[89,4,25,13,3,15,60,58,1,8,53,55,64,0])]
noncomputable def s17_G6x6:=[([w15,w0,w4,w10,w2,w1],[62,52,2,6,24,19,10,3,5,11,7,57,75,0]),([w43,w65,w0,w4,w3,w2,w1],[1,8,17,15,9,6,7,55,53,4,5,37,16,58,52,56,0]),([w0,w4,w53,w10,w2,w1],[52,2,6,12,9,5,1,10,107,61,14,57,3,66,53,80,0]),([w0,w4,w3,w9,w2,w61],[55,25,8,13,1,54,18,41,52,135,2,28,4]),([w246,w0,w4,w3,w2],[54,52,18,20,15,4,13,34,1,3,30,55,60]),([w0,w4,w192,w3,w2,w1],[53,2,15,24,20,4,3,54,75,1,52,0]),([w15,w75,w0,w4,w3,w1],[53,2,24,15,4,54,52,111,20,5,1,59]),([w0,w10,w2,w1,w59],[61,6,1,3,8,4,11,5,12,19,14,52,67,65,0]),([w0,w4,w10,w2,w98,w1],[62,2,11,6,10,12,5,8,53,57,13,23,3,81,52,56,0])]
noncomputable def s17_D6:=(BN (BN (BN (BN (BL s17_G6x0) (BL s17_G6x1)) (BL s17_G6x2)) (BN (BL s17_G6x3) (BL s17_G6x4))) (BN (BL s17_G6x5) (BL s17_G6x6)))
set_option maxHeartbeats 0 in theorem s17_C6x0 : K true s17_T s17_t 5 s17_D5 s17_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C6x1 : K true s17_T s17_t 5 s17_D5 s17_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C6x2 : K true s17_T s17_t 5 s17_D5 s17_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C6x3 : K true s17_T s17_t 5 s17_D5 s17_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C6x4 : K true s17_T s17_t 5 s17_D5 s17_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C6x5 : K true s17_T s17_t 5 s17_D5 s17_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C6x6 : K true s17_T s17_t 5 s17_D5 s17_G6x6 = true := rfl
theorem s17_I6 : LevelNT true s17_T 6 s17_D6 := (LN (LN (LN (LN (LL s17_B s17_W s17_I5 s17_C6x0) (LL s17_B s17_W s17_I5 s17_C6x1)) (LL s17_B s17_W s17_I5 s17_C6x2)) (LN (LL s17_B s17_W s17_I5 s17_C6x3) (LL s17_B s17_W s17_I5 s17_C6x4))) (LN (LL s17_B s17_W s17_I5 s17_C6x5) (LL s17_B s17_W s17_I5 s17_C6x6)))
noncomputable def s17_G7x0:=[([w51,w0,w4,w3,w2,w1],[54,13,27,18,16,121,7,2,4,1,55,48,5,56,60,58,0]),([w43,w0,w4,w3,w2,w1],[58,17,1,60,18,16,126,55,6,4,44,5,56,0]),([w75,w0,w4,w3,w2,w1],[4,81,15,65,6,8,1,20,54,2,10,16,56,17,52,5,21,59,53,0]),([w0,w4,w40,w3,w2,w1],[55,9,8,10,65,113,16,2,1,13,17,58,64,60,0]),([w99,w0,w4,w3,w2,w1],[56,54,9,15,1,7,120,3,18,55,2,5,65]),([w18,w0,w4,w3,w2,w1],[52,6,55,34,101,4,1,7,16,3,60,23,49,79,0]),([w50,w0,w4,w3,w2,w1],[54,56,55,25,1,7,3,4,44,30,10,18,60,58])]
noncomputable def s17_G7x1:=[([w0,w4,w3,w2,w31,w1],[54,56,16,25,55,1,124,48,4,60,58,0]),([w0,w4,w3,w9,w2,w1],[2,7,8,13,1,79,6,52,54,3,16,55,5,45,59,69,0]),([w35,w0,w4,w3,w2,w1],[55,33,8,9,56,63,7,1,4,3,6,42,5,54,52,0]),([w0,w4,w10,w2,w1],[2,6,9,10,11,12,65,1,5,56,52,3,14,58,67,60,0]),([w0,w4,w3,w2,w1,w61],[52,64,7,134,13,50,1,3,54,9,46,4,5,23,0]),([w0,w4,w3,w2,w144,w1],[54,1,65,2,16,4,86,20,34,13,7,39,52,60,0])]
noncomputable def s17_G7x2:=[([w15,w0,w4,w3,w2,w1],[54,21,24,2,99,4,7,3,52,15,1,16,5,49,53,60,79,0]),([w0,w4,w3,w2,w1,w59],[55,1,3,2,4,65,70,6,13,21,15,8,7,16,60,0]),([w20,w0,w4,w3,w2,w1],[55,54,7,1,3,85,4,46,5,20,15,56,52,58,0]),([w28,w0,w4,w3,w2,w1],[55,54,17,1,3,52,136,4,42,5,58,64]),([w0,w4,w3,w2,w1,w54],[54,52,1,25,4,100,55,9,45,3,16]),([w65,w0,w4,w3,w2,w1],[52,4,1,3,109,34,8,9,15,7,6,55,26,16,65,58,60,56,0])]
noncomputable def s17_D7:=(BN (BN (BL s17_G7x0) (BL s17_G7x1)) (BL s17_G7x2))
set_option maxHeartbeats 0 in theorem s17_C7x0 : K true s17_T s17_t 6 s17_D6 s17_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C7x1 : K true s17_T s17_t 6 s17_D6 s17_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s17_C7x2 : K true s17_T s17_t 6 s17_D6 s17_G7x2 = true := rfl
theorem s17_I7 : LevelNT true s17_T 7 s17_D7 := (LN (LN (LL s17_B s17_W s17_I6 s17_C7x0) (LL s17_B s17_W s17_I6 s17_C7x1)) (LL s17_B s17_W s17_I6 s17_C7x2))
noncomputable def s17_G8x0:=[([w0,w4,w3,w2,w1],[4,67,18,16,7,13,9,1,3,2,8,65,6,20,5,0])]
noncomputable def s17_D8:=(BL s17_G8x0)
theorem s17_C8x0 : K true s17_T s17_t 7 s17_D7 s17_G8x0 = true := rfl
theorem s17_I8 : LevelNT true s17_T 8 s17_D8 := (LL s17_B s17_W s17_I7 s17_C8x0)
theorem s17_L : LowN true s17_R s17_T 9 := lowSearchT s17_B s17_I8 48 (rfl)
def s18_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := []
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  intro s hs; cases hs
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s18_t : Tabs := (0,8,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (5,7)) (RL (3,7)))) (RN (RN (RL (6,4)) (RL (5,4))) (RN (RL (3,2)) (RL (6,7))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D0 : BTree StP := BL []
theorem s18_I0 : LevelNT true s18_T 0 s18_D0 := levelEmpty
noncomputable def s18_G1x0:=[([w0,w23],[1,3,2])]
noncomputable def s18_D1:=(BL s18_G1x0)
theorem s18_C1x0 : K true s18_T s18_t 0 s18_D0 s18_G1x0 = true := rfl
theorem s18_I1 : LevelNT true s18_T 1 s18_D1 := (LL s18_B s18_W s18_I0 s18_C1x0)
noncomputable def s18_G2x0:=[([w0,w23,w3],[1,6,3,2,5]),([w82,w0,w4],[1,4,0]),([w25,w0,w3],[1,6,0]),([w0,w23],[1,8,2,3]),([w0,w23,w4],[1,4,7,5,2])]
noncomputable def s18_D2:=(BL s18_G2x0)
set_option maxHeartbeats 0 in theorem s18_C2x0 : K true s18_T s18_t 1 s18_D1 s18_G2x0 = true := rfl
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := (LL s18_B s18_W s18_I1 s18_C2x0)
noncomputable def s18_G3x0:=[([w0,w4,w3],[1,2,5,4,6,3,7,0])]
noncomputable def s18_D3:=(BL s18_G3x0)
theorem s18_C3x0 : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_C3x0)
theorem s18_L : LowN true s18_R s18_T 4 := lowSearchT s18_B s18_I3 63 (rfl)
def s19_T : Nat := 0x7a807a807a807a807a807a807a807a8
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,4,[0,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,0,1])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s19_B s15_B s15_L rfl,mkSlice (w:=2) s19_B s12_B s12_L rfl,mkSlice (w:=0) s19_B s1_B s1_L rfl,mkSlice (w:=0) s19_B s18_B s18_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s19_t : Tabs := (4,6,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RL (5,4)) (RL (5,1))) (RL (10,11))) (RN (RN (RL (8,0)) (RL (8,12))) (RL (3,1)))),RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D4 : BTree StP := BL []
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := levelEmpty
noncomputable def s19_G5x0:=[([w0,w4,w3,w2],[1,3,2,8,5,6,7,10,4,9])]
noncomputable def s19_D5:=(BL s19_G5x0)
theorem s19_C5x0 : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := rfl
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LL s19_B s19_W s19_I4 s19_C5x0)
theorem s19_L : LowN true s19_R s19_T 6 := lowSearchT s19_B s19_I5 5 (rfl)
def s20_T : Nat := 0x3feeea003feeea003feeea003feeea
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,0,16)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x55555555555555555555555555555555,6,[1,2,3,4])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s20_B s19_B s19_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,0,s20_C.map (mkCut true s20_Z),RE,RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D5 : BTree StP := BL []
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := levelEmpty
noncomputable def s20_G6x0:=[([w0,w4,w3,w2,w1],[1])]
noncomputable def s20_D6:=(BL s20_G6x0)
theorem s20_C6x0 : K true s20_T s20_t 5 s20_D5 s20_G6x0 = true := rfl
theorem s20_I6 : LevelNT true s20_T 6 s20_D6 := (LL s20_B s20_W s20_I5 s20_C6x0)
theorem s20_L : LowN true s20_R s20_T 7 := lowSearchT s20_B s20_I6 48 (rfl)
def s21_T : Nat := 0x2cccf8882cccf8882cccf8882cccf888
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,2,18)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0,1,2,4])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s21_B s4_B s4_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s21_t : Tabs := (1,0,s21_C.map (mkCut true s21_Z),RE,RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D6 : BTree StP := BL []
theorem s21_I6 : LevelNT true s21_T 6 s21_D6 := levelEmpty
noncomputable def s21_G7x0:=[([w0,w4,w3,w2,w1],[1])]
noncomputable def s21_D7:=(BL s21_G7x0)
theorem s21_C7x0 : K true s21_T s21_t 6 s21_D6 s21_G7x0 = true := rfl
theorem s21_I7 : LevelNT true s21_T 7 s21_D7 := (LL s21_B s21_W s21_I6 s21_C7x0)
theorem s21_L : LowN true s21_R s21_T 8 := lowSearchT s21_B s21_I7 48 (rfl)
def s22_T : Nat := 0x2accc0002accc0002accc0002accc0
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,2,10),(4,1,17)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s22_B s19_B s19_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,0,s22_C.map (mkCut true s22_Z),RE,RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D5 : BTree StP := BL []
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := levelEmpty
noncomputable def s22_G6x0:=[([w0,w4,w3,w2,w1],[1])]
noncomputable def s22_D6:=(BL s22_G6x0)
theorem s22_C6x0 : K true s22_T s22_t 5 s22_D5 s22_G6x0 = true := rfl
theorem s22_I6 : LevelNT true s22_T 6 s22_D6 := (LL s22_B s22_W s22_I5 s22_C6x0)
theorem s22_L : LowN true s22_R s22_T 7 := lowSearchT s22_B s22_I6 48 (rfl)
def s23_T : Nat := 0x2fc02fc02fc02fc02fc02fc02fc02fc
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s23_B s15_B s15_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s23_t : Tabs := (1,0,s23_C.map (mkCut true s23_Z),RE,RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D3 : BTree StP := BL []
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := levelEmpty
noncomputable def s23_G4x0:=[([w0,w4,w3,w2],[1])]
noncomputable def s23_D4:=(BL s23_G4x0)
theorem s23_C4x0 : K true s23_T s23_t 3 s23_D3 s23_G4x0 = true := rfl
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := (LL s23_B s23_W s23_I3 s23_C4x0)
theorem s23_L : LowN true s23_R s23_T 5 := lowSearchT s23_B s23_I4 5 (rfl)
def s24_T : Nat := 0x3eee3eee3eee3eee3eee3eee3eee3eee
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s24_B s18_B s18_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s24_t : Tabs := (1,0,s24_C.map (mkCut true s24_Z),RE,RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D3 : BTree StP := BL []
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := levelEmpty
noncomputable def s24_G4x0:=[([w0,w4,w3,w2],[1])]
noncomputable def s24_D4:=(BL s24_G4x0)
theorem s24_C4x0 : K true s24_T s24_t 3 s24_D3 s24_G4x0 = true := rfl
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := (LL s24_B s24_W s24_I3 s24_C4x0)
theorem s24_L : LowN true s24_R s24_T 5 := lowSearchT s24_B s24_I4 5 (rfl)
def s25_T : Nat := 0x2ac02ac02ac02ac02ac02ac02ac02ac0
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[3,1,2])]
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s25_B s18_B s18_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s25_t : Tabs := (1,0,s25_C.map (mkCut true s25_Z),RE,RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D3 : BTree StP := BL []
theorem s25_I3 : LevelNT true s25_T 3 s25_D3 := levelEmpty
noncomputable def s25_G4x0:=[([w0,w4,w3,w2],[1])]
noncomputable def s25_D4:=(BL s25_G4x0)
theorem s25_C4x0 : K true s25_T s25_t 3 s25_D3 s25_G4x0 = true := rfl
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := (LL s25_B s25_W s25_I3 s25_C4x0)
theorem s25_L : LowN true s25_R s25_T 5 := lowSearchT s25_B s25_I4 5 (rfl)
def s26_T : Nat := 0x2ccc2ccc2ccc2ccc2ccc2ccc2ccc2ccc
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s26_B s18_B s18_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s26_t : Tabs := (1,0,s26_C.map (mkCut true s26_Z),RE,RE)
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s26_D3 : BTree StP := BL []
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := levelEmpty
noncomputable def s26_G4x0:=[([w0,w4,w3,w2],[1])]
noncomputable def s26_D4:=(BL s26_G4x0)
theorem s26_C4x0 : K true s26_T s26_t 3 s26_D3 s26_G4x0 = true := rfl
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := (LL s26_B s26_W s26_I3 s26_C4x0)
theorem s26_L : LowN true s26_R s26_T 5 := lowSearchT s26_B s26_I4 5 (rfl)
def s27_T : Nat := 0x3a8fefc03a8fefc03a8fefc03a8fefc
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0x33333333333333333333333333333333,7,[0,3,2,4])]
theorem s27_Y : ∀ s ∈ s27_Z, SliceN true s27_R s27_T s := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s27_B s4_B s4_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s27_t : Tabs := (1,0,s27_C.map (mkCut true s27_Z),RE,RE)
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s27_D6 : BTree StP := BL []
theorem s27_I6 : LevelNT true s27_T 6 s27_D6 := levelEmpty
noncomputable def s27_G7x0:=[([w0,w4,w3,w2,w1],[1])]
noncomputable def s27_D7:=(BL s27_G7x0)
theorem s27_C7x0 : K true s27_T s27_t 6 s27_D6 s27_G7x0 = true := rfl
theorem s27_I7 : LevelNT true s27_T 7 s27_D7 := (LL s27_B s27_W s27_I6 s27_C7x0)
theorem s27_L : LowN true s27_R s27_T 8 := lowSearchT s27_B s27_I7 48 (rfl)
def s28_T : Nat := 0x7f807f807f807f807f807f807f807f8
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s28_Y : ∀ s ∈ s28_Z, SliceN true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s28_B s15_B s15_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s28_t : Tabs := (1,0,s28_C.map (mkCut true s28_Z),RE,RE)
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s28_D3 : BTree StP := BL []
theorem s28_I3 : LevelNT true s28_T 3 s28_D3 := levelEmpty
noncomputable def s28_G4x0:=[([w0,w4,w3,w2],[1])]
noncomputable def s28_D4:=(BL s28_G4x0)
theorem s28_C4x0 : K true s28_T s28_t 3 s28_D3 s28_G4x0 = true := rfl
theorem s28_I4 : LevelNT true s28_T 4 s28_D4 := (LL s28_B s28_W s28_I3 s28_C4x0)
theorem s28_L : LowN true s28_R s28_T 5 := lowSearchT s28_B s28_I4 5 (rfl)
def s29_T : Nat := 0xa888f8c8a888f8c8a888f8c8a888f8c8
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12),(4,6,22)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := []
theorem s29_Y : ∀ s ∈ s29_Z, SliceN true s29_R s29_T s := by
  intro s hs; cases hs
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s29_t : Tabs := (0,12,s29_C.map (mkCut true s29_Z),(RN (RN (RN (RN (RL (6,5)) (RL (29,25))) (RL (3,10))) (RN (RN (RL (3,1)) (RL (12,20))) (RL (3,9)))) (RN (RN (RN (RL (3,2)) (RL (12,4))) (RL (3,18))) (RN (RN (RL (6,2)) (RL (6,22))) (RL (19,17))))),RE)
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s29_D3 : BTree StP := BL []
theorem s29_I3 : LevelNT true s29_T 3 s29_D3 := levelEmpty
noncomputable def s29_G4x0:=[([w0,w4,w3,w2,w1],[2,3,4,9,10,12,1,5,6,7,8,11])]
noncomputable def s29_D4:=(BL s29_G4x0)
theorem s29_C4x0 : K true s29_T s29_t 3 s29_D3 s29_G4x0 = true := rfl
theorem s29_I4 : LevelNT true s29_T 4 s29_D4 := (LL s29_B s29_W s29_I3 s29_C4x0)
theorem s29_L : LowN true s29_R s29_T 5 := lowSearchT s29_B s29_I4 48 (rfl)
def s30_T : Nat := 0xeeeaece0eeeaece0eeeaece0eeeaece0
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,1,17)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := []
theorem s30_Y : ∀ s ∈ s30_Z, SliceN true s30_R s30_T s := by
  intro s hs; cases hs
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s30_t : Tabs := (0,13,s30_C.map (mkCut true s30_Z),(RN (RN (RN (RN (RL (5,4)) (RL (17,3))) (RN (RL (10,3)) (RL (17,9)))) (RN (RN (RL (6,4)) (RL (5,9))) (RL (17,16)))) (RN (RN (RN (RL (10,9)) (RL (17,1))) (RL (10,2))) (RN (RN (RL (5,1)) (RL (6,18))) (RL (10,8))))),RE)
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s30_D3 : BTree StP := BL []
theorem s30_I3 : LevelNT true s30_T 3 s30_D3 := levelEmpty
noncomputable def s30_G4x0:=[([w0,w4,w3,w2,w1],[1,3,4,6,10,7,8,2,5,9,11,12,13])]
noncomputable def s30_D4:=(BL s30_G4x0)
theorem s30_C4x0 : K true s30_T s30_t 3 s30_D3 s30_G4x0 = true := rfl
theorem s30_I4 : LevelNT true s30_T 4 s30_D4 := (LL s30_B s30_W s30_I3 s30_C4x0)
theorem s30_L : LowN true s30_R s30_T 5 := lowSearchT s30_B s30_I4 48 (rfl)
def s31_T : Nat := 0x3a803a803a803a803a803a803a803a8
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s31_Y : ∀ s ∈ s31_Z, SliceN true s31_R s31_T s := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s31_B s15_B s15_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s31_t : Tabs := (1,0,s31_C.map (mkCut true s31_Z),RE,RE)
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s31_D3 : BTree StP := BL []
theorem s31_I3 : LevelNT true s31_T 3 s31_D3 := levelEmpty
noncomputable def s31_G4x0:=[([w0,w4,w3,w2],[1])]
noncomputable def s31_D4:=(BL s31_G4x0)
theorem s31_C4x0 : K true s31_T s31_t 3 s31_D3 s31_G4x0 = true := rfl
theorem s31_I4 : LevelNT true s31_T 4 s31_D4 := (LL s31_B s31_W s31_I3 s31_C4x0)
theorem s31_L : LowN true s31_R s31_T 5 := lowSearchT s31_B s31_I4 5 (rfl)
def s32_T : Nat := 0x3fe03fe03fe03fe03fe03fe03fe03fe
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s32_Y : ∀ s ∈ s32_Z, SliceN true s32_R s32_T s := by
  unfold s32_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s32_B s15_B s15_L rfl,by simp⟩
def s32_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s32_t : Tabs := (1,0,s32_C.map (mkCut true s32_Z),RE,RE)
theorem s32_W : TabsP true s32_R s32_T s32_t := ⟨cutsGoodT s32_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s32_D3 : BTree StP := BL []
theorem s32_I3 : LevelNT true s32_T 3 s32_D3 := levelEmpty
noncomputable def s32_G4x0:=[([w0,w4,w3,w2],[1])]
noncomputable def s32_D4:=(BL s32_G4x0)
theorem s32_C4x0 : K true s32_T s32_t 3 s32_D3 s32_G4x0 = true := rfl
theorem s32_I4 : LevelNT true s32_T 4 s32_D4 := (LL s32_B s32_W s32_I3 s32_C4x0)
theorem s32_L : LowN true s32_R s32_T 5 := lowSearchT s32_B s32_I4 5 (rfl)
def s33_T : Nat := 0x7f8fff807f8fff807f8fff807f8fff8
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,11,27)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
def s33_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4])]
theorem s33_Y : ∀ s ∈ s33_Z, SliceN true s33_R s33_T s := by
  unfold s33_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s33_B s11_B s11_L rfl,by simp⟩
def s33_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s33_t : Tabs := (1,0,s33_C.map (mkCut true s33_Z),RE,RE)
theorem s33_W : TabsP true s33_R s33_T s33_t := ⟨cutsGoodT s33_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s33_D4 : BTree StP := BL []
theorem s33_I4 : LevelNT true s33_T 4 s33_D4 := levelEmpty
noncomputable def s33_G5x0:=[([w0,w4,w3,w2,w1],[1])]
noncomputable def s33_D5:=(BL s33_G5x0)
theorem s33_C5x0 : K true s33_T s33_t 4 s33_D4 s33_G5x0 = true := rfl
theorem s33_I5 : LevelNT true s33_T 5 s33_D5 := (LL s33_B s33_W s33_I4 s33_C5x0)
theorem s33_L : LowN true s33_R s33_T 6 := lowSearchT s33_B s33_I5 48 (rfl)
def stop_T : Nat := 0x3030fafa64cceac03030fafa64cceac0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,2,18),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,9,[2,0,1,4,5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,9,[2,0,5,1,4]),(0xaaaaaaaa00000000aaaaaaaa,7,[2,1,3,4]),(0x55005500550055005500550055005500,6,[2,1,4,5]),(0xcccccccccccccccccccccccccccccccc,7,[2,0,3,5,4]),(0x500050005000500050005000500050,4,[1,5,4]),(0xffffffff00000000ffffffff,8,[2,1,0,3,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,6,[0,3,5,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[1,0,3,5,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,5,[1,3,5,4]),(0xc0c0c0c000000000c0c0c0c,4,[4,0,3]),(0xcccccccc00000000cccccccc,5,[2,4,0,3]),(0xf0f0f0f000000000f0f0f0f,5,[1,0,3,4]),(0xf0f0000000000000f0f00000,4,[1,0,3]),(0xffff000000000000ffff0000,5,[2,1,0,3]),(0xa0a00000a0a00000a0a00000a0a00000,4,[3,5,1]),(0x3333000033330000333300003333,4,[0,5,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,8,[2,3,5,1,4]),(0x8080808080808080808080808080808,4,[3,5,4]),(0xf0f00000f0f00000f0f00000f0f00000,5,[0,3,5,1]),(0x550000005500000055000000550000,4,[2,1,5]),(0x33333333333333333333333333333333,5,[2,5,0,3,4]),(0xffff0000ffff0000ffff0000ffff,5,[0,2,5,1,3]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,5,[2,3,5,1]),(0x88888888888888888888888888888888,5,[2,3,5,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0,3,5,1,4])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s10_B s10_L rfl,mkSlice (w:=8) stop_B s17_B s17_L rfl,mkSlice (w:=1) stop_B s4_B s4_L rfl,mkSlice (w:=8) stop_B s6_B s6_L rfl,mkSlice (w:=2) stop_B s20_B s20_L rfl,mkSlice (w:=4) stop_B s2_B s2_L rfl,mkSlice (w:=0) stop_B s21_B s21_L rfl,mkSlice (w:=2) stop_B s19_B s19_L rfl,mkSlice (w:=0) stop_B s22_B s22_L rfl,mkSlice (w:=1) stop_B s23_B s23_L rfl,mkSlice (w:=2) stop_B s18_B s18_L rfl,mkSlice (w:=2) stop_B s24_B s24_L rfl,mkSlice (w:=0) stop_B s25_B s25_L rfl,mkSlice (w:=20) stop_B s18_B s18_L rfl,mkSlice (w:=16) stop_B s26_B s26_L rfl,mkSlice (w:=21) stop_B s15_B s15_L rfl,mkSlice (w:=0) stop_B s8_B s8_L rfl,mkSlice (w:=1) stop_B s27_B s27_L rfl,mkSlice (w:=3) stop_B s15_B s15_L rfl,mkSlice (w:=20) stop_B s28_B s28_L rfl,mkSlice (w:=16) stop_B s1_B s1_L rfl,mkSlice (w:=0) stop_B s29_B s29_L rfl,mkSlice (w:=0) stop_B s30_B s30_L rfl,mkSlice (w:=17) stop_B s31_B s31_L rfl,mkSlice (w:=3) stop_B s32_B s32_L rfl,mkSlice (w:=4) stop_B s33_B s33_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (13,[])) (RL (0,[(0,0,2),(3,5,3)]))) (RL (1,[(1,0,4),(0,5,3)]))) (RN (RN (RL (2,[(3,1,3)])) (RL (0,[(2,0,2),(1,0,3),(0,6,2)]))) (RL (1,[(1,0,4)])))) (RN (RN (RN (RL (24,[])) (RL (2,[(3,0,3),(0,1,3),(0,0,1)]))) (RL (0,[(2,0,4),(3,5,3)]))) (RN (RN (RL (1,[(0,3,4),(1,5,0)])) (RL (1,[(3,0,3)]))) (RL (1,[(3,0,4),(3,5,3)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(2,1,3),(2,0,2)]))) (RL (2,[(1,0,1)]))) (RN (RN (RL (2,[(1,0,3),(0,4,1)])) (RL (1,[(2,0,3)]))) (RL (0,[(2,2,4),(3,0,3)])))) (RN (RN (RN (RL (17,[])) (RL (0,[(0,2,3),(0,1,2)]))) (RL (0,[(1,3,4)]))) (RN (RN (RL (0,[(0,2,3),(3,5,0),(2,1,5)])) (RL (4,[(1,3,4)]))) (RL (0,[(2,2,4),(2,2,3)])))))) (RN (RN (RN (RN (RN (RL (20,[])) (RL (0,[(2,1,3),(3,2,3)]))) (RL (2,[(1,0,3),(2,0,1)]))) (RN (RN (RL (2,[(0,0,1)])) (RL (0,[(2,0,2),(0,2,3),(1,6,0)]))) (RL (2,[(0,0,3)])))) (RN (RN (RN (RL (9,[])) (RL (0,[(2,1,3),(1,5,0)]))) (RL (0,[(1,0,4)]))) (RN (RN (RL (0,[(2,2,3)])) (RL (0,[(1,0,2)]))) (RL (0,[(3,2,3)]))))) (RN (RN (RN (RN (RL (23,[])) (RL (0,[(0,0,2),(0,2,3)]))) (RL (0,[(1,2,3)]))) (RN (RN (RL (2,[(3,0,3)])) (RL (0,[(2,0,2),(3,5,3),(1,0,3)]))) (RL (0,[(2,2,4),(0,3,5)])))) (RN (RN (RN (RL (6,[(0,1,4)])) (RL (0,[(0,2,3),(2,1,5)]))) (RL (0,[(0,2,3),(1,5,0),(0,2,6)]))) (RN (RL (0,[(2,0,2),(3,5,3)])) (RL (0,[(2,1,3),(0,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (19,[])) (RL (1,[(0,0,3)]))) (RL (2,[(2,0,3)]))) (RN (RN (RL (2,[(2,1,3)])) (RL (0,[(2,0,2),(1,0,3)]))) (RL (1,[(1,0,4),(2,5,3)])))) (RN (RN (RN (RL (0,[])) (RL (2,[(3,0,3),(0,0,1)]))) (RL (0,[(0,2,3),(3,4,5)]))) (RN (RN (RL (0,[(1,0,3)])) (RL (1,[(1,0,3),(2,5,2)]))) (RL (0,[(2,3,4),(3,2,3)]))))) (RN (RN (RN (RN (RL (21,[])) (RL (0,[(2,1,3),(2,0,2),(1,5,6)]))) (RL (0,[(1,0,4),(0,2,3)]))) (RN (RN (RL (2,[(2,0,1)])) (RL (0,[(2,0,2),(1,5,4)]))) (RL (1,[(2,0,4)])))) (RN (RN (RN (RL (2,[(2,0,1),(3,4,3)])) (RL (0,[(0,1,2),(1,5,0)]))) (RL (0,[(2,3,4),(3,2,5)]))) (RN (RL (0,[(2,3,4),(0,5,2)])) (RL (1,[(2,3,4),(1,5,2)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(2,1,3),(0,2,3),(1,0,6)]))) (RL (3,[(0,0,1),(0,1,2)]))) (RN (RN (RL (0,[(1,0,3),(0,5,2)])) (RL (0,[(2,0,2),(0,2,3)]))) (RL (1,[(0,0,4)])))) (RN (RN (RN (RL (25,[])) (RL (0,[(3,0,1)]))) (RL (0,[(2,3,4),(0,5,2),(1,0,6)]))) (RN (RN (RL (0,[(0,2,3)])) (RL (0,[(1,3,4),(0,0,2)]))) (RL (0,[(3,0,3),(1,5,4)]))))) (RN (RN (RN (RN (RL (18,[])) (RL (0,[(2,1,3)]))) (RL (1,[(0,3,4),(1,0,4)]))) (RN (RN (RL (1,[(0,3,4),(3,5,0)])) (RL (1,[(2,0,3),(1,5,4)]))) (RL (1,[(1,3,4)])))) (RN (RN (RN (RL (3,[(0,1,2)])) (RL (0,[(2,3,4),(2,0,2)]))) (RL (0,[(2,3,4)]))) (RN (RL (0,[(0,2,3),(3,0,3)])) (RL (0,[(0,0,2),(1,5,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(0,0,2),(3,5,3),(2,1,6)]))) (RL (2,[(1,0,3),(2,0,1),(3,5,3)]))) (RN (RN (RL (1,[])) (RL (1,[(2,0,3),(1,0,4)]))) (RL (0,[(1,0,3),(2,5,2)])))) (RN (RN (RN (RL (4,[])) (RL (0,[(2,1,3),(1,5,0),(0,0,2),(0,2,3)]))) (RL (0,[(0,2,3),(1,2,4)]))) (RN (RN (RL (2,[(1,0,3)])) (RL (0,[(3,0,2)]))) (RL (0,[(1,2,4)]))))) (RN (RN (RN (RN (RL (14,[])) (RL (0,[(2,1,3),(2,0,2),(3,6,3)]))) (RL (1,[(0,3,4),(3,0,4)]))) (RN (RN (RL (0,[(2,1,3),(0,2,3),(2,0,6)])) (RL (0,[(2,0,2)]))) (RL (0,[(2,2,4),(1,0,3)])))) (RN (RN (RN (RL (2,[])) (RL (7,[(3,0,3)]))) (RL (0,[(1,3,4),(0,5,2)]))) (RN (RN (RL (0,[(0,2,3),(1,5,4)])) (RL (1,[(0,0,3),(0,3,4)]))) (RL (1,[(2,3,4)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(2,1,3),(2,2,3)]))) (RL (2,[(1,0,3),(0,1,3)]))) (RN (RN (RL (2,[(0,1,3),(0,0,1)])) (RL (1,[(2,0,3),(0,3,4)]))) (RL (0,[(2,0,3)])))) (RN (RN (RN (RL (12,[])) (RL (0,[(3,0,1),(0,2,3)]))) (RL (0,[(2,3,4),(0,5,2),(2,0,6)]))) (RN (RN (RL (1,[(2,0,3),(1,0,4),(0,6,3)])) (RL (0,[(2,3,4),(0,0,2)]))) (RL (0,[(3,2,3),(1,5,4)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (0,[(2,1,3),(0,0,2),(1,5,6)]))) (RL (0,[(2,0,4)]))) (RN (RN (RL (1,[(2,0,3),(3,5,4)])) (RL (0,[(2,0,2),(3,5,3),(2,2,4)]))) (RL (0,[(2,2,4)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(0,2,3),(3,5,0),(0,1,5)]))) (RL (1,[(0,3,4)]))) (RN (RL (0,[(2,1,3),(0,2,3)])) (RL (0,[(0,0,2),(0,2,3),(2,1,6)]))))))) (RN (RN (RN (RN (RN (RN (RL (16,[])) (RL (0,[(0,0,2)]))) (RL (2,[(3,0,3),(0,1,3)]))) (RN (RN (RL (0,[(0,2,3),(1,5,0)])) (RL (0,[(2,0,2),(2,2,4)]))) (RL (1,[(1,0,4),(2,5,2)])))) (RN (RN (RN (RL (8,[])) (RL (0,[(2,1,3),(1,5,0),(0,0,2)]))) (RL (0,[(0,2,3),(3,4,5),(1,0,6)]))) (RN (RN (RL (0,[(3,0,3)])) (RL (1,[(1,0,3)]))) (RL (1,[(3,3,4)]))))) (RN (RN (RN (RN (RL (22,[])) (RL (0,[(2,1,3),(0,0,2),(0,2,3)]))) (RL (0,[(2,3,4),(0,2,3)]))) (RN (RN (RL (2,[(0,0,1),(3,4,3)])) (RL (0,[(0,2,3),(2,1,5),(1,0,5)]))) (RL (0,[(2,2,4),(3,3,5)])))) (RN (RN (RN (RL (5,[(0,0,2)])) (RL (1,[(2,0,3),(3,5,4),(1,0,4)]))) (RL (0,[(0,2,3),(3,0,5)]))) (RN (RL (0,[(2,0,2),(3,5,3),(2,1,6)])) (RL (0,[(2,2,3),(1,5,4)])))))) (RN (RN (RN (RN (RN (RL (15,[])) (RL (0,[(2,1,3),(2,0,2),(0,2,3)]))) (RL (2,[(1,1,3)]))) (RN (RN (RL (2,[(0,1,3),(2,0,1)])) (RL (0,[(2,0,2),(0,2,3),(2,1,6)]))) (RL (0,[(0,0,3)])))) (RN (RN (RN (RL (2,[(0,1,3),(3,4,0)])) (RL (0,[(3,0,1),(1,5,3)]))) (RL (0,[(0,2,3),(3,5,0),(2,2,4)]))) (RN (RN (RL (0,[(0,2,3),(3,5,0)])) (RL (8,[(0,0,4),(1,5,3)]))) (RL (1,[(3,0,4)]))))) (RN (RN (RN (RN (RL (2,[(0,1,3)])) (RL (0,[(2,1,3),(1,5,0),(0,2,3)]))) (RL (0,[(0,2,3),(1,0,3)]))) (RN (RN (RL (2,[(3,0,3),(3,4,1)])) (RL (0,[(2,0,2),(1,5,3)]))) (RL (0,[(1,2,4),(0,5,3)])))) (RN (RN (RN (RL (2,[(0,1,3),(1,0,4)])) (RL (0,[(1,3,4),(2,0,2)]))) (RL (0,[(3,0,3),(3,5,2)]))) (RN (RL (0,[(0,2,3),(2,2,4)])) (RL (1,[(0,0,3),(3,5,4)])))))))))
def stop_t : Tabs := (186,71,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (33,32)) (RL (44,42))) (RL (38,34))) (RN (RL (35,51)) (RL (41,57)))) (RN (RN (RL (6,2)) (RL (7,17))) (RN (RL (7,3)) (RL (18,0))))) (RN (RN (RN (RN (RL (29,25)) (RL (52,28))) (RL (44,28))) (RN (RL (36,4)) (RL (29,21)))) (RN (RN (RL (14,12)) (RL (23,31))) (RN (RL (7,5)) (RL (19,3)))))) (RN (RN (RN (RN (RN (RL (9,1)) (RL (53,51))) (RL (13,5))) (RN (RL (35,3)) (RL (46,58)))) (RN (RN (RL (6,4)) (RL (14,10))) (RN (RL (22,54)) (RL (6,0))))) (RN (RN (RN (RN (RL (36,32)) (RL (44,40))) (RL (26,24))) (RN (RL (18,2)) (RL (36,34)))) (RN (RN (RL (9,25)) (RL (38,54))) (RN (RL (11,3)) (RL (30,54))))))) (RN (RN (RN (RN (RN (RN (RL (9,8)) (RL (14,24))) (RL (13,12))) (RN (RL (18,16)) (RL (19,17)))) (RN (RN (RL (36,12)) (RL (19,51))) (RN (RL (39,55)) (RL (53,55))))) (RN (RN (RN (RN (RL (18,50)) (RL (37,5))) (RL (53,49))) (RN (RL (29,28)) (RL (30,62)))) (RN (RN (RL (52,54)) (RL (6,5))) (RN (RL (52,20)) (RL (35,34)))))) (RN (RN (RN (RN (RN (RL (33,1)) (RL (26,28))) (RL (11,10))) (RN (RL (44,12)) (RL (30,31)))) (RN (RN (RL (26,27)) (RL (6,20))) (RN (RL (26,50)) (RL (13,25))))) (RN (RN (RN (RL (19,27)) (RL (26,58))) (RN (RL (15,31)) (RL (22,2)))) (RN (RN (RL (33,49)) (RL (18,20))) (RN (RL (60,62)) (RL (26,10)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D5 : BTree StP := BL []
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := levelEmpty
noncomputable def stop_G6x0:=[([w55,w25,w0,w3,w2,w1,w38],[12,8,26,72,2,3,29,77,13,1,82]),([w0,w4,w32,w137,w2,w5],[79,77,1,3,19,17,37,5,75,2,9,43,78,74]),([w25,w0,w44,w2,w1,w5,w125],[34,8,5,7,12,3,6,77,1,75,28,72]),([w0,w44,w32,w2,w12,w5],[79,6,3,37,1,11,5,75,7,2,13,72,76,65,4,73]),([w0,w4,w32,w122,w2,w5],[86,37,3,6,2,11,9,18,137,43,1,83,80,74,13,76]),([w21,w0,w32,w2,w12,w5],[72,1,3,12,14,9,75,37,4,5,77,137,43,73]),([w21,w0,w32,w3,w2,w108],[75,12,8,25,4,37,17,43,85,32,35,1,2,7,98,72])]
noncomputable def stop_G6x1:=[([w0,w23,w7,w120,w2,w5],[86,27,142,216,217,6,4,74,34,9]),([w0,w4,w32,w2,w12,w5,w108],[12,8,1,3,6,72,9,7,2,75,28,77]),([w25,w0,w133,w2,w1,w5],[77,78,75,5,8,7,1,2,6,10,79,74]),([w0,w7,w3,w2,w1,w148,w38],[2,3,38,13,12,8,9,72,1,77,11]),([w21,w0,w7,w3,w2,w12,w38],[6,12,8,2,3,72,77,1,75]),([w21,w34,w0,w2,w1,w38],[77,22,3,1,25,8,20,5,15,4,75,95,17,72])]
noncomputable def stop_D6:=(BN (BL stop_G6x0) (BL stop_G6x1))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1))
noncomputable def stop_G7x0:=[([w0,w23,w7,w3,w2,w1,w5,w38],[12,8,11,5,1,27,3,72,75,2,46,9,13,255,17,28]),([w22,w0,w7,w4,w2,w12,w5],[76,75,5,9,81,1,73,6,2,24,3,10,4]),([w25,w0,w7,w33,w2,w1,w5],[79,21,3,12,13,1,6,236,73,72,8,4,10,82]),([w28,w25,w0,w7,w3,w2,w5],[86,21,3,74,12,111,207,22,8,6,29,2,25,9,16,5,13,10]),([w25,w20,w0,w7,w3,w2,w5],[99,86,35,111,8,21,9,6,74,41,16,1,2,10,84,75]),([w21,w0,w32,w3,w2,w5],[98,14,7,11,245,73,85,35,1,12,8,10,74,75,0]),([w21,w25,w0,w2,w1,w12,w5],[77,72,1,3,14,26,33,34,5,20,4,39,140,24,43,78,75,73,0])]
noncomputable def stop_G7x1:=[([w34,w20,w0,w4,w2,w1,w5],[79,20,86,3,7,11,95,1,2,23,4,75,80,74]),([w91,w25,w0,w7,w3,w2,w1,w5],[8,4,9,6,13,3,12,79,86,99,21,10,82,88,239]),([w153,w0,w4,w32,w3,w2,w5],[75,98,8,12,17,19,9,37,72,43,1,49,6,85,47,91,83,99,117,0]),([w25,w0,w33,w2,w1,w5],[79,78,13,4,3,72,2,73,14,1,10,84]),([w0,w4,w33,w2,w1,w5,w38],[72,1,3,103,7,8,16,14,2,13,6,9,5,40,82,15,77,78,120]),([w0,w4,w3,w2,w1,w5,w231],[77,1,72,3,2,54,19,18,31,119,32,15,5,17,90,105,82]),([w111,w0,w4,w3,w2,w1,w5,w230],[22,18,5,8,9,6,3,2,11,75,1,17,46,7,28,74,101]),([w0,w4,w3,w2,w1,w5,w108],[72,1,3,26,98,7,8,14,2,49,40,13,6,93,85,90,105,83]),([w21,w22,w0,w7,w3,w2,w5],[77,75,12,8,14,7,16,1,37,4,139,15,72,24,73,81]),([w0,w4,w3,w2,w1,w5,w125],[77,1,72,3,2,40,112,8,33,14,15,17,6,5,32,90,105,82]),([w0,w95,w4,w3,w2,w1,w5,w231],[36,31,9,16,5,1,19,3,72,77,82,7,63,78,79])]
noncomputable def stop_G7x2:=[([w28,w34,w0,w4,w2,w1,w5],[86,74,3,4,22,7,95,113,11,23,6,10,80,88,83]),([w0,w4,w32,w2,w12,w5],[73,2,4,244,6,12,11,72,7,227,26,92,99,1,9,83,0])]
noncomputable def stop_G7x3:=[([w25,w0,w44,w2,w1,w12,w5],[72,78,1,3,4,73,6,5,8,21,2,10,79,75,0]),([w0,w44,w3,w2,w1,w5,w125],[72,1,3,7,15,8,112,16,2,14,5,32,40,6,12,33,82,77,76,125,0]),([w178,w0,w3,w2,w1,w5],[76,73,81,1,31,14,19,9,74,2,10,75,84,80]),([w0,w7,w3,w2,w1,w5,w149],[72,1,3,12,5,7,45,27,13,18,16,109,32,15,54,73,76,82]),([w0,w23,w3,w2,w1,w5,w38],[72,1,3,26,15,45,109,7,14,2,5,27,40,13,39,52,9,82,78,256]),([w25,w0,w7,w2,w1,w12,w5],[72,1,3,21,13,12,6,79,73,8,39,9,20,41,66,43,4,76,78,75]),([w0,w7,w33,w2,w1,w5,w150],[72,1,3,103,8,7,16,14,2,5,6,73,32,40,12,15,11,13,82])]
noncomputable def stop_G7x4:=[([w25,w0,w135,w3,w2,w1,w5],[86,78,21,6,8,29,111,3,2,74,1,10,80,82]),([w22,w0,w95,w7,w3,w2,w5],[79,6,8,75,12,11,72,73,1,13,37,5,15,16,19,24,78]),([w34,w0,w7,w4,w2,w1,w5,w38],[12,8,25,1,3,7,6,77,82,5,2,28,72,83]),([w28,w34,w0,w7,w4,w2,w1,w5],[3,4,5,6,8,12,7,86,75,74,10,88,113]),([w0,w4,w32,w3,w2,w1,w5,w108],[12,8,7,1,3,72,6,83,2,93,28,75,85,0]),([w55,w25,w0,w7,w3,w2,w1,w5],[12,8,21,1,16,72,75,4,29,13,77,6,41,10,0]),([w110,w0,w4,w2,w1,w5],[76,73,4,3,1,81,11,7,74,2,10,80,96])]
noncomputable def stop_G7x5:=[([w0,w334,w4,w3,w2,w1,w5],[78,86,4,6,3,115,8,12,74,29,10,92,213]),([w34,w0,w4,w2,w1,w5,w38],[77,1,22,3,25,11,8,6,5,15,7,95,17,40,13,72,83,113,118,0]),([w0,w7,w4,w3,w2,w12,w5,w38],[2,3,5,12,8,6,72,16,1,77,26,41,38,28,83,0]),([w56,w0,w4,w200,w2,w1,w5],[72,1,77,7,75,95,2,5,20,4,6,14,17]),([w314,w0,w4,w32,w3,w2,w5],[99,98,75,8,42,9,12,2,1,35,10,79,92,88,0]),([w172,w0,w4,w32,w3,w2,w5],[99,98,9,4,8,35,6,29,25,79,92,12,10,83,88,131]),([w236,w0,w4,w3,w2,w1,w5],[75,115,14,22,5,7,1,17,18,13,24,21,3,35,20,23,6,4,80,90,89,94]),([w56,w0,w4,w3,w2,w1,w149],[72,36,31,75,5,1,20,14,7,45,50,108,32,16,17,76]),([w0,w4,w32,w3,w2,w5,w72],[79,85,1,3,7,6,37,12,8,49,2,11,9,13,76,93,83,74,99,117]),([w56,w0,w4,w3,w2,w1,w38],[72,2,3,4,75,29,5,1,20,13,9,8,87,7])]
noncomputable def stop_G7x6:=[([w288,w0,w4,w3,w2,w1,w5],[76,115,83,42,74,31,4,92,1,2,13,10,80,82]),([w0,w7,w4,w3,w120,w2,w5],[86,102,4,25,6,79,23,139,215,34,82,0]),([w21,w111,w0,w3,w2,w1,w5],[75,115,8,18,22,13,5,1,7,73,14,26,20,4,32,24]),([w25,w130,w0,w7,w3,w2,w1,w5],[21,8,42,9,2,22,79,13,75,86,12,1,41,10,76,78]),([w55,w25,w0,w3,w2,w1,w5],[77,1,72,3,12,21,39,29,26,13,4,8,20,111,6,15,78,82,0]),([w0,w4,w345,w3,w2,w1,w5],[79,85,1,3,6,20,49,2,8,26,93,74,11,13,80,90]),([w25,w0,w4,w137,w2,w1,w5],[77,79,21,2,3,19,78,16,5,1,10,94,75,0]),([w0,w7,w4,w33,w2,w1,w5,w38],[12,8,1,3,6,9,7,72,83,2,77,28,82,81]),([w0,w44,w4,w3,w2,w1,w5,w125],[12,8,7,1,3,72,6,77,82,28,81,76,84,75,0]),([w286,w0,w4,w3,w2,w1,w5],[79,77,75,19,1,2,5,20,80,6,74,90,83,93]),([w25,w0,w116,w3,w2,w1,w5],[77,79,4,1,12,3,13,8,26,20,39,6,15,76,74,78,82])]
noncomputable def stop_G7x7:=[([w0,w23,w4,w120,w2,w1,w5],[86,78,218,7,74,3,4,34,9,25,27,5,10,80,219,0]),([w22,w0,w7,w4,w33,w2,w5],[79,75,6,12,8,9,15,1,72,73,43,37,16,24,4,78]),([w25,w0,w4,w122,w2,w1,w5],[86,78,21,3,5,74,140,2,7,1,18,41,4,10,0]),([w56,w34,w0,w4,w2,w1,w5],[72,1,77,7,75,5,2,19,20,95,17,74]),([w178,w0,w7,w3,w2,w1,w5],[76,75,8,19,74,81,13,1,73,2,6,10,84])]
noncomputable def stop_G7x8:=[([w290,w0,w4,w3,w2,w1,w5],[79,77,6,3,2,1,8,24,11,5,9,17,40,13,30,80,90,75,74]),([w0,w7,w3,w2,w146,w5],[76,74,4,3,1,81,73,8,6,2,10,84,83]),([w25,w0,w7,w3,w2,w1,w5,w38],[2,3,9,16,29,6,12,8,72,13,1,77,41,27,28,82,0]),([w56,w0,w4,w32,w3,w2,w5],[72,75,12,8,19,49,20,1,98,85,93,83,74,76,0]),([w73,w34,w0,w7,w2,w1,w5],[79,19,1,8,7,72,83,11,73,13,5,18,2,20,46,39,6]),([w21,w34,w0,w7,w2,w1,w5],[77,75,25,12,8,1,16,7,5,95,159,10,72,73,0]),([w56,w0,w4,w3,w2,w1,w229],[72,77,1,75,4,2,20,104,83,81,85])]
noncomputable def stop_G7x9:=[([w55,w0,w4,w33,w2,w1,w5],[72,1,3,82,9,20,29,103,8,5,4,2,13,16,6,14,78,77,83,120]),([w21,w0,w4,w119,w2,w1,w5],[77,1,72,3,7,17,103,2,14,20,4,75,19,5]),([w237,w0,w4,w3,w2,w1,w5],[77,75,9,119,1,72,20,4,2,80,19,14,5,17,90,82]),([w21,w0,w4,w3,w2,w1,w228],[77,72,1,75,20,2,4,9,16,116,24]),([w0,w23,w135,w3,w2,w1,w5],[86,78,27,109,8,75,2,74,1,29,10,80,88]),([w153,w0,w4,w3,w2,w1,w5],[72,75,1,98,14,7,26,2,20,4,93,80,6,90,85,83]),([w91,w34,w0,w4,w2,w1,w5],[86,3,6,7,95,8,18,4,128,12,83,29,23,10,84,80]),([w21,w0,w4,w33,w2,w1,w5],[77,1,72,3,7,16,103,2,20,4,75,5,73]),([w55,w0,w4,w119,w2,w1,w5],[72,1,3,82,9,17,103,8,158,14,7,27,2,10,77,78,81]),([w21,w0,w4,w3,w2,w1,w227],[77,72,1,75,20,2,4,9,106,82,81]),([w152,w0,w4,w3,w2,w1,w5],[77,75,33,112,1,72,2,20,4,80,6,14,17,90,82]),([w21,w0,w95,w3,w2,w1,w5],[77,75,14,5,16,1,7,36,31,20,4,72,119,32,73])]
noncomputable def stop_G7x10:=[([w0,w333,w4,w3,w2,w1,w5],[86,78,75,119,2,74,1,19,25,10,80,82]),([w91,w0,w7,w4,w33,w2,w1,w5],[8,4,6,3,12,11,79,83,76,88,10,86,243]),([w0,w44,w33,w2,w1,w5],[78,72,1,3,4,6,13,73,2,8,7,10,79,82]),([w21,w0,w7,w3,w2,w1,w38],[75,12,8,9,87,20,4,6,5,13,58,1,7,15,3,72,2,32,16,77,0]),([w0,w339,w3,w2,w1,w5],[76,73,81,1,3,14,7,4,8,84,2,6,10,74]),([w0,w133,w3,w2,w1,w5],[79,78,7,81,3,4,2,8,11,27,1,10,82,94,89,77,0]),([w0,w95,w7,w3,w2,w1,w5],[79,82,19,1,72,13,8,39,5,2,83,20,73,6,76,78])]
noncomputable def stop_G7x11:=[([w91,w34,w0,w7,w4,w2,w1,w5],[8,4,6,5,3,7,29,12,86,11,83,10,79,82,88,128]),([w0,w134,w7,w3,w2,w1,w5],[76,109,4,9,3,74,6,13,82,1,2,10,73,80]),([w25,w0,w3,w2,w1,w5,w38],[77,1,72,3,2,27,29,26,39,13,40,8,111,5,14,15,4,78,0]),([w111,w313,w0,w4,w3,w2,w1,w5],[6,8,11,9,4,5,3,79,22,83,25,10,92,201]),([w0,w7,w3,w2,w1,w5,w148],[72,1,3,12,38,21,13,18,9,32,16,111,85,8,20,73,15,76,0]),([w0,w7,w4,w33,w2,w12,w5],[79,4,3,12,1,8,6,73,72,24,5,16,37,11,13,15,78,76]),([w21,w34,w0,w2,w1,w5],[77,1,17,9,3,5,95,20,15,4,18,2,72,13,23,30,75,73])]
noncomputable def stop_G7x12:=[([w172,w0,w4,w32,w3,w2,w1,w5],[8,4,11,9,6,3,12,79,92,83,10,88,131,99]),([w0,w338,w4,w3,w2,w1,w5],[86,78,4,42,3,112,18,2,74,1,10,82,80]),([w20,w0,w23,w7,w3,w2,w5],[99,86,109,7,3,8,42,5,4,2,1,27,142,74,84,88]),([w28,w0,w23,w7,w3,w2,w5],[86,27,74,3,12,4,211,109,13,8,29,5,10,75,78,88,0]),([w0,w7,w4,w371,w2,w1,w5],[79,6,3,76,82,1,72,13,83,2,10,73,80,86]),([w0,w44,w4,w33,w2,w1,w5],[79,3,4,78,6,73,72,1,8,2,10,82]),([w0,w7,w4,w119,w2,w1,w5],[79,3,4,1,27,8,72,82,155,11,77,2,10,73,83,78]),([w0,w133,w4,w3,w2,w1,w5],[77,78,19,1,75,74,2,6,10,80,82,96,0]),([w0,w23,w116,w3,w2,w1,w5],[77,79,4,1,13,39,75,2,27,5,20,74,8,76,78,85]),([w0,w7,w189,w3,w2,w1,w5],[79,75,27,5,8,13,1,39,72,2,20,73,76,78]),([w0,w332,w4,w3,w2,w1,w5],[77,78,75,6,1,9,2,74,19,10,80,82,96])]
noncomputable def stop_G7x13:=[([w20,w0,w4,w32,w3,w2,w5],[99,98,75,8,42,50,9,2,1,35,10,92,74,0]),([w28,w0,w4,w32,w3,w2,w5],[99,4,3,98,9,8,6,88,25,74,29,22,92,10,83,209]),([w22,w0,w7,w4,w3,w2,w5,w38],[12,8,15,9,1,3,6,72,7,2,75,77,28,81]),([w285,w0,w4,w3,w2,w1,w5],[78,98,4,3,9,8,6,88,29,92,34,74,10,210]),([w170,w0,w23,w4,w2,w1,w5],[77,79,1,6,78,5,16,7,9,3,21,33,2,45,27,10]),([w0,w7,w44,w3,w2,w12,w5],[76,4,8,1,74,6,3,73,81,84,2,10,75]),([w0,w7,w4,w3,w122,w2,w5],[86,37,3,52,1,6,74,23,8,15,141,5,41,11,13,80,76]),([w0,w4,w3,w2,w1,w5,w230],[115,14,9,31,16,5,36,13,1,24,6,8,35,22,30,75,40,18,89,91,94,90,105]),([w55,w0,w4,w200,w2,w1,w5],[77,1,83,5,12,14,8,7,95,157,6,9,10,17,72,82])]
noncomputable def stop_G7x14:=[([w20,w0,w7,w4,w33,w2,w5],[79,75,6,5,8,11,51,1,2,37,103,76,13,4,74,78,92,88]),([w28,w0,w7,w4,w33,w2,w5],[99,4,3,103,8,6,86,12,76,74,15,10,83,73,206,88]),([w0,w7,w44,w3,w2,w1,w5],[76,75,8,6,74,1,2,81,73,10,84]),([w0,w23,w7,w33,w2,w1,w5],[79,75,27,5,11,7,8,72,2,1,13,68,20,9,73,78]),([w0,w4,w344,w2,w1,w12,w5],[79,75,6,78,72,1,73,3,4,2,41,5,10]),([w34,w0,w7,w4,w2,w1,w5,w72],[12,8,5,1,3,6,7,77,75,2,74,28,85]),([w0,w4,w32,w2,w1,w12,w5],[79,75,6,9,72,73,1,2,5,43,20,76,4,83]),([w0,w7,w44,w33,w2,w1,w5],[79,75,6,8,1,72,11,164,4,73,2,3,10,78,76]),([w55,w34,w0,w4,w2,w1,w5],[77,1,83,5,12,8,9,19,20,15,95,17,82,6,72,118,113])]
noncomputable def stop_G7x15:=[([w28,w34,w0,w7,w4,w2,w5],[86,3,4,5,6,8,12,29,113,95,11,7,74,88,83,23,10]),([w34,w0,w4,w2,w1,w5,w72],[79,77,1,7,11,3,5,2,6,17,40,13,30,49,74,85,75,113,118]),([w21,w0,w32,w3,w2,w1,w5],[72,75,8,1,98,14,7,2,20,4,85,73,32,37,83,0]),([w0,w4,w32,w3,w2,w5,w108],[98,7,11,3,47,8,2,49,43,1,6,85,93,40,12,72,13,83,99,117,0]),([w25,w0,w44,w2,w1,w5],[73,232,2,6,4,12,5,7,79,125,33,16,77,1,78,82,72,0]),([w34,w130,w0,w4,w2,w1,w5],[86,83,95,7,229,11,8,42,2,9,12,82,23,1,10,79,80,84]),([w55,w0,w7,w4,w3,w2,w12,w5],[8,12,1,19,3,21,72,77,6,75,26,41,10]),([w21,w0,w7,w3,w2,w12,w5],[72,1,3,12,21,77,14,24,16,141,8,37,73,13,15,76,75,0])]
noncomputable def stop_G7x16:=[([w91,w0,w23,w7,w3,w2,w1,w5],[8,4,27,5,13,7,3,12,79,75,10,197,88,86]),([w21,w0,w4,w3,w2,w1,w38],[77,22,75,25,8,1,15,20,4,5,7,3,87,17]),([w0,w190,w3,w2,w1,w5],[76,74,4,3,1,81,33,8,6,2,89,10,82,84,77]),([w0,w190,w4,w3,w2,w1,w5],[77,76,1,33,75,6,74,2,10,80,82,96]),([w152,w0,w44,w3,w2,w1,w5],[72,75,8,12,5,1,7,58,20,4,16,112,6,33,32,77,76,73,125]),([w34,w20,w0,w7,w4,w2,w5],[86,75,8,5,6,7,15,16,23,1,2,37,11,95,22,64,79,88]),([w55,w0,w4,w3,w2,w1,w38],[12,8,9,87,3,14,5,26,20,1,42,15,4,27,13,82,7,72,40,2,85,0]),([w0,w4,w119,w2,w1,w5],[78,72,1,19,3,13,77,79,2,82,14,10,85,81]),([w0,w341,w4,w3,w2,w1,w5],[77,78,19,75,9,79,1,2,10,74,80,82]),([w55,w0,w23,w3,w2,w1,w5],[72,75,8,5,29,1,39,7,13,2,20,4,109,23,6,9,14,17,78]),([w21,w0,w7,w33,w2,w1,w5],[72,75,12,1,5,8,7,11,67,20,4,32,103,13,73,9,16]),([w21,w0,w44,w3,w2,w1,w5],[77,75,14,112,7,16,1,72,2,32,20,4,73])]
noncomputable def stop_D7:=(BN (BN (BN (BL stop_G7x0) (BN (BL stop_G7x1) (BL stop_G7x2))) (BN (BN (BL stop_G7x3) (BL stop_G7x4)) (BN (BL stop_G7x5) (BN (BL stop_G7x6) (BL stop_G7x7))))) (BN (BN (BN (BL stop_G7x8) (BN (BL stop_G7x9) (BL stop_G7x10))) (BN (BL stop_G7x11) (BL stop_G7x12))) (BN (BN (BL stop_G7x13) (BL stop_G7x14)) (BN (BL stop_G7x15) (BL stop_G7x16)))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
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
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LN (LL stop_B stop_W stop_I6 stop_C7x1) (LL stop_B stop_W stop_I6 stop_C7x2))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x3) (LL stop_B stop_W stop_I6 stop_C7x4)) (LN (LL stop_B stop_W stop_I6 stop_C7x5) (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LL stop_B stop_W stop_I6 stop_C7x7))))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LL stop_B stop_W stop_I6 stop_C7x10))) (LN (LL stop_B stop_W stop_I6 stop_C7x11) (LL stop_B stop_W stop_I6 stop_C7x12))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x13) (LL stop_B stop_W stop_I6 stop_C7x14)) (LN (LL stop_B stop_W stop_I6 stop_C7x15) (LL stop_B stop_W stop_I6 stop_C7x16)))))
noncomputable def stop_G8x0:=[([w0,w4,w3,w80,w2,w1,w5],[76,86,11,2,9,3,74,4,80,1,14,61,17,92]),([w0,w4,w3,w122,w2,w1,w5],[78,121,74,4,3,23,18,1,80,2,5,11,14,86,0]),([w0,w4,w10,w2,w1,w12,w5],[79,78,4,3,73,1,72,2,11,55,60,10,76,91,107])]
noncomputable def stop_G8x1:=[([w239,w0,w4,w3,w2,w1,w5],[72,73,1,3,24,144,17,7,4,250,11,85]),([w0,w4,w3,w33,w2,w1,w5],[78,72,1,73,3,4,2,48,11,9,10,79,110,0]),([w0,w7,w4,w3,w2,w1,w12,w5],[76,73,4,3,1,81,5,8,6,74,2,10,84,83,0]),([w240,w0,w4,w3,w2,w1,w5],[72,73,1,3,24,20,143,16,18,2,4,7,32,80,85,90]),([w248,w0,w4,w3,w2,w1,w5],[76,74,19,1,3,89,9,81,11,2,18,15,14,28,80,90]),([w0,w4,w3,w358,w2,w1,w5],[78,85,1,3,4,17,74,11,2,48,5,10,73,101]),([w0,w44,w4,w3,w2,w1,w12,w5],[76,73,4,3,1,81,5,8,6,94,2,10,84,75,0]),([w241,w0,w4,w3,w2,w1,w5],[72,1,121,3,14,33,16,171,5,19,77,13,4,94,0]),([w249,w0,w4,w3,w2,w1,w5],[76,77,1,11,7,21,3,74,2,14,10,80,90,94,93,81]),([w170,w0,w4,w3,w2,w1,w5],[72,78,1,6,16,3,18,21,13,77,2,9,10,80,84,90,79,0]),([w0,w4,w3,w137,w2,w1,w5],[78,81,1,3,16,19,5,13,4,79,2,18,77,9,10,94,89,0])]
noncomputable def stop_G8x2:=[([w25,w0,w4,w2,w1,w12,w5],[73,21,22,234,1,72,4,26,233,9,38,18,6,78,33,92,7,41,93,0]),([w0,w4,w3,w53,w2,w1,w5],[79,73,20,3,1,72,7,11,2,4,13,60,15,107,89,80,78]),([w0,w4,w3,w2,w403,w1,w5],[77,104,7,14,1,5,23,20,30,3,13,24,2,81,25,80,17,90,83,100]),([w25,w0,w7,w3,w2,w1,w5],[73,21,237,1,12,111,6,33,29,16,79,238,13,5,25,41,78,72,0])]
noncomputable def stop_G8x3:=[([w21,w0,w4,w3,w2,w1,w12,w5],[77,72,1,3,21,26,121,177,5,4,73,2,10,75,0]),([w177,w0,w3,w2,w1,w5],[73,22,21,169,1,11,84,9,17,23,170,14,38,81,78]),([w0,w4,w3,w2,w1,w5,w149],[93,14,108,45,17,73,1,198,7,22,3,5,15,63,27,72,0]),([w56,w0,w23,w4,w3,w2,w1,w5],[72,75,5,52,1,45,19,77,26,108,253,16,7,10,85,74,93,0]),([w0,w4,w3,w2,w1,w5,w38],[87,7,14,129,5,2,26,3,72,8,1,77,9,6,11,22,15,27,28,4,0]),([w56,w0,w7,w4,w3,w2,w1,w5],[72,75,12,8,19,87,1,147,16,81,9,7,10,83,85,74,0]),([w0,w4,w3,w372,w2,w1,w5],[74,144,73,4,3,2,1,23,18,13,94,226,9,10]),([w312,w0,w4,w3,w2,w1,w5],[88,80,104,7,5,6,18,61,21,11,3,24,1,2,35,225,84,94,90,83]),([w0,w44,w3,w2,w1,w12,w5],[76,81,1,3,4,94,13,5,6,73,2,8,51,7,10,84,91,0])]
noncomputable def stop_G8x4:=[([w0,w4,w3,w2,w1,w71,w5],[76,73,1,3,4,9,74,11,121,2,80,91]),([w0,w7,w3,w2,w1,w59,w5],[76,74,4,3,1,7,81,8,6,73,2,10,15,84,0]),([w55,w56,w0,w4,w3,w2,w1,w5],[72,75,12,8,87,1,130,17,14,7,81,30,9,10,85,0])]
noncomputable def stop_G8x5:=[([w0,w4,w3,w2,w1,w410,w5],[76,73,1,3,4,81,7,2,74,44,18,10,110]),([w25,w0,w4,w3,w2,w1,w5,w72],[79,85,2,35,6,33,16,30,231,9,74,5,26,28,4,93,76,0]),([w0,w7,w3,w2,w1,w5,w150],[87,73,153,2,7,3,6,19,5,12,8,14,81,28,15,4,0]),([w0,w4,w3,w2,w1,w5,w227],[72,1,31,106,7,32,17,195,5,36,15,9,3,19,76,100,194,0]),([w65,w0,w4,w3,w2,w1,w5,w72],[76,77,53,9,1,5,30,6,3,2,11,17,16,28,97,74,100,83]),([w0,w4,w3,w2,w1,w406,w5],[76,77,1,7,3,4,9,74,2,18,44,14,10,17,101,89]),([w0,w4,w14,w2,w1,w12,w5],[76,73,1,3,4,81,11,74,2,7,10,94,0]),([w0,w4,w3,w2,w1,w5,w411],[72,73,1,138,20,11,17,2,3,7,21,13,15,105,90,91,81]),([w0,w4,w3,w2,w1,w5,w228],[72,1,116,18,16,190,7,3,24,14,2,77,9,13,6,28,78,105,0]),([w0,w4,w3,w2,w405,w1,w5],[79,77,4,11,1,38,9,3,2,15,20,74,13,14,78]),([w0,w4,w3,w2,w1,w407,w5],[76,73,1,3,4,81,7,11,2,28,74,91,0])]
noncomputable def stop_G8x6:=[([w8,w22,w0,w4,w2,w1,w5],[76,81,35,73,1,11,4,5,25,7,6,74,2,10,94,0]),([w0,w4,w3,w2,w1,w146,w5],[76,74,4,3,1,89,9,81,2,11,10,91,0]),([w0,w4,w32,w3,w2,w5],[132,2,89,4,7,91,6,98,12,117,11,25,1,18,17,5,80,0])]
noncomputable def stop_G8x7:=[([w0,w4,w3,w359,w2,w1,w5],[78,72,1,73,3,4,18,2,11,10,79,84]),([w0,w7,w4,w3,w33,w2,w1,w5],[79,3,4,12,73,1,72,107,8,6,10,83,0])]
noncomputable def stop_G8x8:=[([w111,w0,w4,w3,w2,w1,w5],[73,22,200,4,6,1,5,115,9,18,8,47,11,199,7,83,80,74,0]),([w21,w25,w0,w3,w2,w1,w5],[85,33,17,34,35,73,235,114,14,1,24,72,5,23,10,30,4,0]),([w0,w7,w4,w3,w2,w1,w5,w38],[87,7,3,8,2,5,16,12,11,6,129,72,77,9,83,1,44,27,28,82,0]),([w73,w65,w0,w3,w2,w1,w5],[76,73,81,19,32,1,11,3,18,74,46,13,15,2,9,10,84,0]),([w21,w65,w0,w3,w2,w1,w5],[85,17,22,5,1,7,73,3,104,30,24,20,81,11,14,32,13,15,75,100])]
noncomputable def stop_G8x9:=[([w0,w4,w3,w2,w1,w409,w5],[74,143,80,4,9,5,11,3,88,12,1]),([w16,w0,w7,w4,w3,w2,w1,w5],[86,76,87,7,102,4,74,6,34,9,73,221,0]),([w20,w0,w23,w4,w3,w2,w1,w5],[78,75,8,42,50,5,108,7,47,84,1,2,27,10,74,80,92,88,0]),([w20,w0,w7,w4,w3,w2,w1,w5],[76,75,79,6,87,102,1,2,9,84,74,83,88,0]),([w28,w0,w23,w4,w3,w2,w1,w5],[86,78,108,74,3,4,12,5,47,27,10,75,80,92,196,88,0]),([w28,w0,w7,w4,w3,w2,w1,w5],[76,25,4,3,87,74,6,88,29,5,102,22,83,133,0]),([w22,w0,w7,w4,w3,w2,w5],[73,2,134,4,6,15,25,12,3,7,79,8,26,72,16,99,1,145,5,102,83,0]),([w73,w22,w0,w4,w3,w2,w5],[79,73,72,24,18,6,12,32,15,1,37,36,11,31,19,8,76,78])]
noncomputable def stop_G8x10:=[([w0,w4,w3,w2,w1,w107,w5],[86,80,21,84,11,9,138,223,34,92]),([w25,w20,w0,w4,w3,w2,w1,w5],[79,78,88,9,3,21,114,92,1,2,10,80,74,75,0]),([w65,w20,w0,w4,w3,w2,w1,w5],[79,75,5,76,104,30,1,2,23,88,10,80,83,74,87,86]),([w73,w0,w4,w3,w2,w12,w5],[76,73,1,3,81,19,36,31,18,74,11,15,4,9,10,94]),([w22,w0,w4,w2,w1,w12,w5],[76,81,1,3,4,13,5,73,18,6,7,94,2,9,10,84,0]),([w0,w4,w347,w3,w2,w1,w5],[76,73,2,3,25,4,87,8,7,12,1,80]),([w244,w0,w4,w3,w2,w1,w5],[76,73,1,21,3,11,81,9,2,18,10,80,74,96,90]),([w34,w0,w7,w4,w2,w1,w5],[73,2,127,4,6,5,12,95,9,118,16,7,1,83,11,18,107,0]),([w0,w4,w32,w3,w2,w1,w5],[89,2,4,7,117,91,6,98,12,11,1,18,132,25,83,80,74,84,0]),([w0,w4,w3,w2,w402,w1,w5],[72,73,1,116,18,4,3,152,6,11,2,24,7,10,80,84])]
noncomputable def stop_G8x11:=[([w28,w25,w0,w4,w3,w2,w1,w5],[78,88,9,4,3,114,74,25,2,5,21,22,10,92,80,208,0]),([w28,w65,w0,w4,w3,w2,w1,w5],[76,88,4,3,5,29,74,25,104,30,22,23,10,87,83,80,204]),([w242,w0,w4,w3,w2,w1,w5],[76,73,1,3,81,19,11,18,94,9,2,4,10,80,110,96]),([w55,w0,w4,w3,w2,w1,w5],[87,7,130,14,12,8,1,26,72,3,77,5,9,30,19,6,11,10,91,82,0]),([w151,w21,w0,w4,w3,w2,w1,w5],[72,36,31,82,9,17,106,179,1,7,6,14,10,100,85,81,0]),([w130,w0,w7,w4,w3,w2,w1,w5],[76,87,7,8,42,82,11,83,22,79,86,12,1,9,5,10,73,78,0]),([w91,w0,w7,w4,w3,w2,w1,w5],[76,87,25,8,4,3,5,6,29,86,12,99,102,7,83,74,228,78,0]),([w0,w44,w3,w2,w1,w5],[110,2,15,5,11,4,6,7,84,12,78,136,24,73,34,1,14,16,81,91,0])]
noncomputable def stop_G8x12:=[([w0,w4,w3,w2,w1,w408,w5],[76,73,3,21,62,11,106,9,80,36,18,16,90]),([w22,w0,w7,w4,w3,w2,w1,w5],[72,75,12,6,8,73,1,79,134,9,10,84,0]),([w21,w22,w0,w4,w3,w2,w1,w5],[77,75,9,26,12,8,1,116,176,7,72,10,73,81,0]),([w34,w0,w4,w2,w1,w5],[73,22,127,4,5,1,6,95,7,18,118,23,17,11,0]),([w0,w7,w4,w3,w2,w12,w5],[73,34,21,151,15,26,84,1,5,150,12,4,6,11,76,81,16,41,9,38,102,0]),([w0,w116,w4,w3,w2,w1,w5,w72],[76,9,1,8,6,30,16,74,3,2,81,85,33,5,11,84,28,37,75]),([w73,w20,w0,w4,w3,w2,w5],[76,79,31,19,106,9,47,3,7,11,1,2,14,10,84,88,74,87,75]),([w68,w0,w4,w3,w2,w1,w5],[76,73,116,4,3,11,8,1,7,80,9,2]),([w0,w4,w3,w2,w1,w5,w412],[79,93,26,73,1,11,2,3,54,27,74,13,14,15,101]),([w0,w4,w3,w2,w1,w5,w413],[76,74,2,3,13,33,81,21,1,5,6,77,16,9,10,4,84,89,0])]
noncomputable def stop_G8x13:=[([w182,w0,w7,w4,w3,w2,w1,w5],[102,88,4,7,3,6,5,73,87,224,82,2,84,78]),([w287,w0,w4,w3,w2,w1,w5,w72],[76,85,1,53,16,5,30,6,3,74,2,9,11,28,19,100]),([w0,w7,w4,w33,w2,w1,w5],[2,107,6,4,12,5,79,15,11,73,7,120,72,1,16,82,44,78,103,89,0]),([w167,w0,w7,w4,w3,w2,w1,w5],[72,1,8,12,6,82,9,79,163,73,83,5,10,107,0]),([w0,w44,w4,w3,w2,w1,w5],[73,34,110,4,6,15,7,12,84,136,78,81,1,16,5,55,82,107,0]),([w0,w340,w4,w3,w2,w1,w5],[72,106,7,31,1,17,18,19,20,36,9,39,15,5,82,11,85,80,100,90])]
noncomputable def stop_G8x14:=[([w177,w0,w3,w2,w1,w12,w5],[76,73,1,81,3,13,4,94,14,2,9,10,91,84,110]),([w56,w25,w0,w4,w3,w2,w1,w5],[72,85,2,3,21,9,230,19,16,114,34,35,18,26,10,91,74,75,0]),([w56,w65,w0,w4,w3,w2,w1,w5],[72,75,5,104,1,186,22,19,85,53,7,10,17,83,100,74,0]),([w0,w134,w4,w3,w2,w1,w5],[92,80,108,23,9,6,73,5,4,45,3,15,2,1,7,74,0]),([w0,w135,w4,w3,w2,w1,w5],[87,80,7,23,4,9,74,8,6,86,5,29,15,12,1,75,78,90,0]),([w0,w4,w3,w2,w1,w5,w148],[85,1,38,35,17,114,91,14,242,9,15,2,23,72,10,30,21,0]),([w0,w4,w3,w2,w1,w5,w229],[85,1,7,17,104,73,189,5,3,14,11,2,23,24,69,30,81,105,100,0])]
noncomputable def stop_G8x15:=[([w293,w0,w4,w3,w2,w1,w5],[84,80,9,106,6,50,23,7,4,78,15,35,86,1,2,90]),([w235,w56,w0,w4,w3,w2,w1,w5],[72,75,5,1,22,14,7,104,162,53,6,10,17,100,85,83,0]),([w21,w73,w0,w4,w3,w2,w1,w5],[72,85,1,7,31,16,192,106,36,9,82,10,100,89,81,0]),([w20,w0,w7,w4,w3,w2,w5],[102,87,7,4,3,8,16,79,6,9,23,86,22,5,1,2,89,78,0]),([w28,w0,w7,w4,w3,w2,w5],[102,87,25,4,8,3,7,74,6,86,2,22,23,89,133,78,0]),([w28,w73,w0,w4,w3,w2,w5],[76,106,74,19,31,25,15,3,4,47,5,2,11,22,10,89,87,205]),([w0,w23,w7,w3,w2,w1,w5],[73,27,257,34,4,109,12,11,7,1,16,212,5,79,46,44,48,78,82,72,110,89,0]),([w0,w4,w3,w2,w404,w1,w5],[87,73,183,2,9,38,4,3,6,12,14,8,5,10]),([w55,w21,w0,w4,w3,w2,w1,w5],[77,75,9,12,8,1,5,17,87,180,14,7,19,10,81,0])]
noncomputable def stop_G8x16:=[([w0,w4,w3,w2,w146,w5],[247,2,5,89,21,4,91,17,81,9,246,14,1,84,80,11,38,101,76,0]),([w0,w4,w3,w120,w2,w1,w5],[79,80,116,18,23,4,6,25,220,34,11,94,89,0]),([w22,w0,w95,w4,w3,w2,w1,w5],[79,75,6,12,8,73,78,72,5,1,31,19,9,10,0]),([w56,w0,w4,w3,w2,w1,w72],[76,74,3,2,13,9,81,97,30,6,1,18,31,16,17,19,75])]
noncomputable def stop_G8x17:=[([w167,w0,w4,w3,w2,w1,w5],[72,78,73,1,6,3,4,18,2,5,9,11,10,80,107,96]),([w233,w0,w4,w3,w2,w1,w5],[77,78,1,3,4,74,11,2,5,33,10,73,93,85]),([w0,w4,w33,w2,w1,w5],[107,2,24,5,79,4,7,11,6,16,22,120,73,1,14,72,78,46,89,0]),([w151,w0,w4,w3,w2,w1,w5],[76,74,31,9,1,81,15,17,6,3,11,19,2,18,14,10,82,84,80,96,100,85]),([w0,w95,w4,w3,w2,w1,w5],[73,22,167,4,5,15,36,79,9,19,6,184,78,72,1,7,16,82,0]),([w0,w189,w4,w3,w2,w1,w5],[93,108,73,17,7,1,15,5,3,4,74,2,20,80,78,23,48,39,90,75,0]),([w0,w116,w4,w3,w2,w1,w5],[87,33,161,5,12,17,74,1,3,4,8,6,77,15,26,11,10,0]),([w0,w23,w4,w3,w2,w1,w5,w72],[77,79,6,26,2,3,1,254,27,30,5,45,16,28,74,93,76,85,75,0]),([w0,w7,w4,w3,w2,w1,w5,w232],[72,77,1,3,27,12,16,8,79,21,7,146,73,33,38,10,85,0]),([w0,w7,w4,w3,w2,w1,w5,w72],[76,9,1,8,6,30,3,11,74,2,85,81,5,84,28,37,16,83,82,0]),([w234,w0,w4,w3,w2,w1,w5],[72,78,1,16,3,19,18,13,77,6,2,9,14,10,80,75,79,96,81,90,0])]
noncomputable def stop_G8x18:=[([w21,w0,w23,w3,w2,w1,w5],[77,108,17,14,7,1,24,18,45,20,30,2,5,31,39,72,48,23,32,75,86,85,0]),([w73,w0,w7,w3,w2,w1,w5],[76,74,19,3,9,1,81,11,8,6,89,46,13,2,18,10,84,0]),([w55,w0,w7,w4,w3,w2,w1,w5],[83,87,8,12,7,82,154,19,5,72,9,21,16,77,6,44,10,73,0]),([w21,w0,w7,w3,w2,w1,w5],[87,7,135,32,2,13,15,73,72,5,21,9,12,8,30,75,44,1,10,85,0]),([w73,w0,w7,w4,w3,w2,w1,w5],[76,73,1,81,31,9,19,36,82,74,8,6,10,84]),([w21,w0,w7,w4,w3,w2,w1,w5],[75,87,8,12,73,9,1,16,135,5,7,10,85,81,0])]
noncomputable def stop_D8:=(BN (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BL stop_G8x2)) (BL stop_G8x3)) (BN (BN (BN (BL stop_G8x4) (BL stop_G8x5)) (BL stop_G8x6)) (BN (BL stop_G8x7) (BN (BL stop_G8x8) (BL stop_G8x9))))) (BN (BN (BN (BL stop_G8x10) (BL stop_G8x11)) (BN (BL stop_G8x12) (BL stop_G8x13))) (BN (BN (BL stop_G8x14) (BL stop_G8x15)) (BN (BL stop_G8x16) (BN (BL stop_G8x17) (BL stop_G8x18))))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x10 : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x11 : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x12 : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x13 : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x15 : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x16 : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x17 : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x18 : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LL stop_B stop_W stop_I7 stop_C8x2)) (LL stop_B stop_W stop_I7 stop_C8x3)) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x4) (LL stop_B stop_W stop_I7 stop_C8x5)) (LL stop_B stop_W stop_I7 stop_C8x6)) (LN (LL stop_B stop_W stop_I7 stop_C8x7) (LN (LL stop_B stop_W stop_I7 stop_C8x8) (LL stop_B stop_W stop_I7 stop_C8x9))))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x10) (LL stop_B stop_W stop_I7 stop_C8x11)) (LN (LL stop_B stop_W stop_I7 stop_C8x12) (LL stop_B stop_W stop_I7 stop_C8x13))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x14) (LL stop_B stop_W stop_I7 stop_C8x15)) (LN (LL stop_B stop_W stop_I7 stop_C8x16) (LN (LL stop_B stop_W stop_I7 stop_C8x17) (LL stop_B stop_W stop_I7 stop_C8x18))))))
noncomputable def stop_G9x0:=[([w0,w4,w3,w2,w1,w5,w150],[73,97,7,185,2,15,5,32,6,19,22,3,9,8,28,4,0]),([w0,w4,w3,w2,w1,w59,w5],[73,2,4,148,5,7,23,17,18,84,182,1,22,14,76,44,11,15,81,80,96,124,101,0]),([w238,w0,w4,w3,w2,w1,w5],[73,97,35,34,11,24,18,4,149,6,71,21,23,38,28,72,0]),([w56,w0,w4,w3,w2,w1,w5],[97,14,7,166,5,2,72,3,16,18,26,8,19,21,22,11,9,6,36,10,89,91,0]),([w0,w4,w14,w3,w2,w1,w5],[73,22,27,175,11,4,172,1,14,7,174,23,17,25,79,5,24,51,80,123,72,0])]
noncomputable def stop_G9x1:=[([w25,w0,w4,w3,w2,w1,w5],[89,34,21,91,241,15,114,33,1,240,23,17,18,22,6,11,5,59,24,92,80,0]),([w65,w0,w4,w3,w2,w1,w5],[73,22,30,188,5,9,1,104,4,187,11,23,17,18,15,57,7,80,126,0]),([w17,w0,w4,w3,w2,w1,w5],[73,80,70,97,29,35,24,18,8,34,1,2,9,17,76,0]),([w16,w0,w4,w3,w2,w1,w5],[80,97,17,50,7,4,11,3,73,35,24,9,15,74,34,14,76,222,0]),([w20,w0,w4,w3,w2,w1,w5],[80,97,50,7,42,23,11,5,3,4,79,9,22,1,2,31,78,89,91,90,105,0]),([w28,w0,w4,w3,w2,w1,w5],[80,97,29,25,4,23,18,5,74,6,214,2,22,7,105,78,89,91,0]),([w0,w4,w3,w10,w2,w1,w5],[73,2,21,15,252,25,79,22,11,1,251,17,33,4,78,48,14,5,24,72,80,96,91,101,0]),([w0,w4,w3,w2,w1,w12,w5],[2,122,11,4,6,5,24,81,73,22,78,168,18,38,1,14,26,84,46,51,9,76,80,96,101,123,0])]
noncomputable def stop_G9x2:=[([w82,w0,w4,w3,w2,w1,w5],[73,34,24,4,249,5,11,79,7,1,23,17,248,14,72,78,59,80,96,91,89,101,0]),([w73,w0,w4,w3,w2,w1,w5],[2,124,5,19,9,74,15,31,18,36,73,6,84,4,7,81,1,193,14,16,11,22,57,80,96,76,101,126,0]),([w21,w0,w4,w3,w2,w1,w5],[97,7,17,181,2,24,9,3,14,73,8,5,22,15,21,36,77,1,35,10,30,0]),([w0,w23,w4,w3,w2,w1,w5],[73,52,24,27,203,1,4,108,18,7,202,23,17,5,11,48,15,80,89,0]),([w0,w7,w4,w3,w2,w1,w5],[2,126,5,6,4,12,87,9,73,11,165,16,7,34,1,21,18,44,80,124,0]),([w8,w0,w4,w3,w2,w1,w5],[73,34,21,173,11,84,23,17,18,178,1,22,5,9,24,76,14,56,38,81,96,80,122,101,0]),([w22,w0,w4,w3,w2,w1,w5],[2,123,11,6,79,24,9,12,4,18,8,73,7,25,72,191,1,14,26,78,5,56,80,96,101,122,0]),([w182,w0,w4,w3,w2,w1,w5],[80,97,17,25,19,18,5,31,11,35,73,15,4,78,1,2,7,8,76,0]),([w99,w0,w4,w3,w2,w1,w5],[73,80,4,97,5,3,9,15,8,2,62,36,11,7,17,76,0]),([w0,w4,w3,w2,w1,w5,w232],[97,14,23,156,24,2,18,74,3,7,73,13,21,1,33,15,35,38,10,17,93,0]),([w0,w4,w3,w2,w1,w5,w72],[97,14,9,160,5,13,2,74,3,16,6,26,8,1,18,30,36,22,28,4,89,91,0])]
noncomputable def stop_D9:=(BN (BN (BL stop_G9x0) (BL stop_G9x1)) (BL stop_G9x2))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x2 : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LL stop_B stop_W stop_I8 stop_C9x1)) (LL stop_B stop_W stop_I8 stop_C9x2))
noncomputable def stop_G10x0:=[([w0,w4,w3,w2,w1,w5],[2,90,5,15,11,6,9,4,97,23,105,22,18,36,7,1,14,24,21,17,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (14974192807666980159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 276225102433415057925791723376325367103
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨9, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨9, by omega⟩ ⟨25, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨25, by omega⟩ ⟨29, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨9, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨25, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨29, by omega⟩ graphF = false := by decide +kernel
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
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 11) :
    ∀ k, k < 11 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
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

def tableWitness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [8, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127878__k13

theorem PEqualNP.Outside.V_meta_127878__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974192807666980159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974192807666980159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127878__k13.Main.upper, PEqualNP.Outside.V_meta_127878__k13.LB.lower⟩
