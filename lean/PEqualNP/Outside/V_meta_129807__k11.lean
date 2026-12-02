import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129807__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x44ee44cc44ee44cc44ee44cc44ee44cc44ee44cc44ee44cc44ee44cc44ee44cc
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x55f055f00000000055f055f00000000055f055f00000000055f055f000000000
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xf0f0f0f0aaaa0000f0f0f0f0aaaa0000f0f0f0f0aaaa0000f0f0f0f0aaaa0000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf0f0fcfcccccccccf0f0fcfcccccccccf0f0fcfcccccccccf0f0fcfccccccccc
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0x5500550000aa00005500550000aa00005500550000aa00005500550000aa0000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x55cc55cc44cc44cc55cc55cc44cc44cc55cc55cc44cc44cc55cc55cc44cc44cc
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xcccceeeecccc0000cccceeeecccc0000cccceeeecccc0000cccceeeecccc
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xff00ffccccccccccff00ffccccccccccff00ffccccccccccff00ffcccccccccc
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x55fc55fc44cc44cc55fc55fc44cc44cc55fc55fc44cc44cc55fc55fc44cc44cc
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xf0f0fcfceeeeccccf0f0fcfceeeeccccf0f0fcfceeeeccccf0f0fcfceeeecccc
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x550055cc44ee44cc550055cc44ee44cc550055cc44ee44cc550055cc44ee44cc
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x55f055f000aa000055f055f000aa000055f055f000aa000055f055f000aa0000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfff0fffcccccccccfff0fffcccccccccfff0fffcccccccccfff0fffccccccccc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x55f055fc44ee44cc55f055fc44ee44cc55f055fc44ee44cc55f055fc44ee44cc
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 17), (11, 3), (8, 10), (11, 10), (16, 17), (16, 18), (25, 17), (27, 19), (24, 26), (27, 26)]
def r1sG : List Nat := [0, 1, 1, 11, 8, 11, 16, 16, 25, 27, 24, 27]
def r2sG : List Nat := [2, 3, 17, 3, 10, 10, 17, 18, 17, 19, 26, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [29803231183362]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000f000f00c0c0c0ca0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0f38a28b2e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc4c30ebb34e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (8, 40), (12, 44), (32, 36), (32, 40), (33, 37), (45, 37), (41, 40), (45, 44)]
def r1sG : List Nat := [4, 5, 8, 12, 32, 32, 33, 45, 41, 45]
def r2sG : List Nat := [36, 37, 40, 44, 36, 40, 37, 37, 40, 44]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [49672054121508]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000000330000003300c0c00000c0c222200002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc38ca2fc2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff2cb6cc2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 5 := S_45.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(1, 17), (4, 36), (5, 21), (5, 37), (16, 17), (49, 17), (20, 21), (20, 52), (32, 36), (33, 37), (48, 52), (49, 53)]
def r1sG : List Nat := [1, 4, 5, 5, 16, 49, 20, 20, 32, 33, 48, 49]
def r2sG : List Nat := [17, 36, 21, 37, 17, 17, 21, 52, 36, 37, 52, 53]
def mpG : Nat := 0xfff
def pool6G : List Nat := [54087346360593]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7e2d59b
  | 4, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330000003300008800880088008b3003300000000c000c000c000c22000000220000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcf0a2df200ce820
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcf5a7df8afce875
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 5 := S_53.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 2), (4, 6), (4, 36), (16, 18), (50, 18), (20, 22), (20, 52), (32, 34), (32, 36), (50, 34), (48, 52), (50, 54)]
def r1sG : List Nat := [0, 4, 4, 16, 50, 20, 20, 32, 32, 50, 48, 50]
def r2sG : List Nat := [2, 6, 36, 18, 18, 22, 52, 34, 36, 34, 52, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [55191168745986]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa0000000154000001540002800280028002844004400440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf90e78066a10
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc4c78d66abb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 5 := S_54.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(1, 17), (8, 40), (16, 17), (25, 17), (49, 17), (24, 56), (32, 40), (41, 40), (48, 56), (57, 56)]
def r1sG : List Nat := [1, 8, 16, 25, 49, 24, 32, 41, 48, 57]
def r2sG : List Nat := [17, 40, 17, 17, 17, 56, 40, 40, 56, 56]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [62917933338897]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 11
  | 4 => 41
  | 5 => 17
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8435901380df728c74cd3e0a673b2ac94c738f282e9677ee1bb6ea8d13a26dc70e35e6d308fc3b660152b984
  | 4, 0 => 0xfaae93c5f128170ae0a8eabee0288d13d01b7e88c89ce3d2bc812eccabf3c296ab33364da6d57b19966afa2193114669927c3a6a8b2738c386960d6b76eda9e175daf61a7581d52072f929eb6db452136bf4ce3469199ba2626e51795ee6b0f45d8aa8a051ef252d515a192e4b3af45d4a9a5e2a3c169af33aad8827359af85a346bd4472a8e7b962715a94125e859ef23d2fd70128a9dd00a27f31e094f0a560152b984
  | 5, 0 => 0xf128170ae2441e89e0a8eabec7c704b3bc812ecca81ab3c3861926d87e4193966d2d5b4b5ffe5a235fbb00714b3af45d3aad88272f6cb8212a9cc66925e859ef0b8640c6
  | 6, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80008000800080303030000000000c000c080c000c0b0303030000000380808080808080b03030300000000c000c000c000c0202020002020200
  | 0, 1 => 0xc0c0c0e020200020200008080808080808020202020202000000c000c000c000d0101010101030300000000c0c0c0302030003020300
  | 0, 2 => 0xc080c080c000c0303030003030300c0c0c0c0c0c0c0303030302020202c0c00000c0c00020202020000000000000000c0c000000000300000003
  | 0, 3 => 0x40404040404040703030303000300c000c0000000003020000030200000000c0c00000c0f03030003030000c0c0c0c0c0c000300030003000000
  | 0, 4 => 0x4040c0c04040c0f00030002000200c000c0c0c000c0c03000000030000c0c00000000000303020203030000c0c04040c0c040602000002020000
  | 0, 5 => 0x302030203020302c0c08080c0c080800020200000202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x130f308138c204d308c2cc204a304324c2207318100c214331010cc20403
  | 4, 0, 0 => 0x937cb464205f40930434793743409c04340810db409a043464260340935c340810c040960434542043451305240810d140810d040020403
  | 4, 0, 1 => 0x9398340a504344c32cf46410cf40832e4408380b4088043466304346420cb40a204340814a040a105f4096040408181f409304c41930434
  | 4, 0, 2 => 0xa104340810e040930cb40a906040832db40810e8409305f40817db40810e74
  | 5, 0, 0 => 0x930437d400930cb40930436d4009305f409305d0d5e0930435093043815909304350a94c10d424c10c750024c10d000810db40938c10d424c10cb50025810d024ea0435
  | 5, 0, 1 => 0x810e04
  | 6, 0, 0 => 0x930434
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa2390aafd1a67d0aaa98
  | 0, 1 => 0xbe98a6298555670baba
  | 0, 2 => 0xaebbeffbd9cf2900b041
  | 0, 3 => 0x59bfaa023830fbcff2a8
  | 0, 4 => 0x79e88bad14c43bcdfa18
  | 0, 5 => 0x2bbef481
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e2f8be2077e2f881d
  | 0, 1 => 0x741d0741d077e2077ff
  | 0, 2 => 0xf8bfffffffcf40007400
  | 0, 3 => 0xf8be2f8b3d30bfffffe2
  | 0, 4 => 0xf8be2f881dc833dffc1d
  | 0, 5 => 0x3ffcf400
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 43 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 43 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 43 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 43 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_57 == dom_57) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 41 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 41 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 7 := S_57.noCircuit

def isoMv_43 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_iso isoMv_43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_51 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_51 : Lower dom_51 roots_51 goal_51 5 :=
  lower_iso isoMv_51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_58 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_45

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 17), (4, 6), (4, 36), (5, 7), (5, 21), (5, 37), (16, 17), (16, 18), (49, 17), (50, 18), (51, 19), (20, 21), (20, 22), (20, 52), (32, 34), (32, 36), (33, 35), (33, 37), (50, 34), (51, 35), (48, 52), (49, 53), (50, 54), (51, 55)]
def r1sG : List Nat := [0, 1, 1, 4, 4, 5, 5, 5, 16, 16, 49, 50, 51, 20, 20, 20, 32, 32, 33, 33, 50, 51, 48, 49, 50, 51]
def r2sG : List Nat := [2, 3, 17, 6, 36, 7, 21, 37, 17, 18, 17, 18, 19, 21, 22, 52, 34, 36, 35, 37, 34, 35, 52, 53, 54, 55]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [56294992118274]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x41474a40
  | 5, 0 => 0xf903eb6e27b801ee2352f7d6
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000000000ff00ffaa00aa00aa00aa0000ff000000ffff00ff00000000ff000000aa0000f000f000f000f0cc00cc00cc00cc
  | 0, 1 => 0xff00ff00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x837105710565310545
  | 6, 0, 0 => 0x371055
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc3fc0000e3ffab053980f00ffffc7003f01c0000383e3301800
  | 0, 1 => 0x3ff1ce6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf03fd10007f6fab0d7983f00bbffe0243c0b544f2b83e3355a2b
  | 0, 1 => 0x3ffb5f6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfc6186b5a5e2e6eba5a556ed236d2b7b11927a611081c7760f146716
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1624
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 2 => checkCutEntry dom_53 roots_53 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 17), (11, 3), (8, 10), (8, 40), (11, 10), (16, 17), (16, 18), (25, 17), (49, 17), (50, 18), (27, 19), (51, 19), (24, 26), (24, 56), (27, 26), (32, 34), (32, 40), (33, 35), (50, 34), (43, 35), (51, 35), (41, 40), (43, 42), (48, 56), (50, 58), (57, 56), (59, 58)]
def r1sG : List Nat := [0, 1, 1, 11, 8, 8, 11, 16, 16, 25, 49, 50, 27, 51, 24, 24, 27, 32, 32, 33, 50, 43, 51, 41, 43, 48, 50, 57, 59]
def r2sG : List Nat := [2, 3, 17, 3, 10, 40, 10, 17, 18, 17, 17, 18, 19, 19, 26, 56, 26, 34, 40, 35, 34, 35, 35, 40, 42, 56, 58, 56, 58]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [65125579096578]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 18
  | 5 => 121
  | 6 => 136
  | 7 => 21
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe504b41cb91d0b0fb6d645f5b646c044b02cf5299659563984b98b8182bda7dd7d2ca5215c4bbf2f4f5be5aa4950d0164685e6a03c250f1233bb6f472dd85dc72373db4a0d3f4920
  | 5, 0 => 0x94960c48948e0a7592949db7917f8c7e90044e1f8e4cb8cd8e0f6f7a889fc2ef7f348c0578ecaf4477b64af072579d206eecf4856eca8d4e6b88929668a4bde06232e20f60c3122b5f0ddbe85b4232985a7a67445a05aed056ab24cf50c12a9d4fdb9a334fa50eaf4f3a5ce04a7a9e0540fa42333e943c673e25074a3d9581993c29fd9d3858689d37f889f2377bb67e359ae65f34353bbb338667e6303b00962ed5a54f2cf2bfea2a3a5d152a275a4a29de22a227882bf827175ea522396a8921162beb201e6a521fc687291f708a0b1b4d4a991a6da95f1799ede51171396810cffc150f891f9e0df1a8a10ba2497b0658de2f053ff4f802a2f3ce017ce5a9
  | 5, 1 => 0xfac360dbf9c7cf79f881c7fcf65a05e4f5ae51f9f224409ef0b6e5eaef290268ef1bc31cee87c515e97dba26e84c1628e62e0954e3c65ffadfffd923d97fc8e3d92f8d1ad868e2bbd74860e8d6aaa6ffd33081cdd2d3d01bd09f916bce600e6bcbdfaa51ca2b79edc6d5942dc603df28c4034cd6c3e5d254c2b16a26c28dc01ec06d5d10c048dba8bf6bd287bdcfebe0bc0ff7d6bbf4ca63b5271f1cb50b8a3fb4df9dd1b4332594b24c851fb1591820b0e84acdaf2d6904ae877c75adf1cfd5ad34ee19ab5f41ffa8536fd3a5a674b3a17de3faa11b8bce9a6e4a0c99ac9363993aa51b
  | 6, 0 => 0x6dc3019c6dbcc28b6978f236696d0a13670c46a4663a919f641c84cb61acb0385fa284fe5fa23d215f4ab62b5f4421ba5edd3ff3571e089156167cdf545ec2f553f08e0653de03915366037951be7225519c681a518fca97511efd444b7aca9c4a002b7b49ce25c8495a244b47979cfd44c40fa442ab3da93f6479383e70bac73de9876c3cfbeaba3aeb8cb539e345da396d0f6e378eeb793483af6e303b00962f4793972e8b16512d2ec19c2c72e1272c18e5692adb6a2a26c4360a25f664522061a4831c311d641c2883c71bc5544f19c45e54192361bb17ecfd6715862d3b14ecd21f13d1fcd70fb6f6d10e310d2b0bbb604906b4a1570387678202ba013b
  | 6, 1 => 0xf40edb8cf33df63bf18240daf0dd32ccee82f3c0ecb908c5e7d78a7fe7d2a1e4e63fe7e1e414ccf6e35629e6def8c4acde2e8696dd36efa1dc3b20a1db5d54bbd930ae0fd88f1b14d6dc53aed579ca03d50c53cbd3d117a3d0c36bd4ce1d5439cd938a26c84a408cc1a9de74bffd4df6bf8fd7bebb83fd10b99e7f7ab62466a4b3e83135b09dbbcfac2d6267a864ed40a828d88ca576a76fa5240f61a3f04d9fa3954a7ca017110399fe81f09989c97c98b6b74b96d7e0f3961dd611954069f6949eeb84942a331092590b099257979f8f5fb4df8ebe778c883e11d28747e981812576f38114018c7b0a16d17aac864c7753fbaf7493c4e0730a82927010d409
  | 6, 2 => 0xff7f26a1fdd9a87efd61eb87fb78e50ffb02aea3f7ceb243f6e1d746f6194ea3
  | 7, 0 => 0xff8168a2ff13f26aebb17d13e4fac21bdf9b2bafdd329d31cf7e460ebc5f363e9374a8b29113e54389a9dbc07d6da2187967608678f12a1a771306257407ca1a6ecbae436cb2dc484638bc0343cbfcf310478680
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a000a0a0a00f0f0f0f00000000c0c0c0c0c0c0c0ca0a05050a0a0505f0f0f0000000000f000f000f000f00e0e0e0c0e0e0e0ca0a0a0a0a0a0a0a
  | 0, 1 => 0xa050a050a050a05f0f0f0c0c0c0c0ce0e0c0c0e0e0c0cf0f00000f0f0000a0a0a0a05050505f0f0f0a00000000f0f000000000f0ff0000000f000000
  | 0, 2 => 0xa0a0a0a0a0a0a0000f000f000f000f505050f0505050ff0f00000a0a0000f000f000a000a00f0f0f000a0a0a00a0a0a0a00000000000000f0f0f0f0f
  | 0, 3 => 0xf000f5050505050505050000f0f00000f0f00000000f0f0f0f103010301030103000000f00000f0ff00000f0f00000ff000f00000f000f
  | 0, 4 => 0xf0f0f0f0a0a0a0a00000000f0f0f00101030301010303f0f0f000f0f0f00f000f0f0f000f0ff0f0f0f0f0f0f00000000f0000000ff000f0000000000
  | 0, 5 => 0xf0a0f0a0f0a0f0aa000a000a000a00f0f0c0c0c0c0c0ca0a0a0f0a0a0a0ff0f0f0f0f0f0000f0f000000000000000050f0000050ff0f00000f0f0505
  | 0, 6 => 0x3030303030300500050005000500f0000000f0000f0f0f000f0f0000f0f0a000f0f0a00505050005050500f0f0f0f0000000fa0f0a0f0a0a0a0a
  | 0, 7 => 0xf0f0f000f0a0f00000000005050505003000303030303f0f00000f0f0f00f000f000f050f05e0c0e0c0e0c0e0ca0a00000a0a0000000050500000505
  | 0, 8 => 0xf0ff0f0f0f0f000f00f0f0a0a0f0f0a0af0f0f0a0f0f0f0af0f0f0f00000a0a0000000050f050ff0c0f0c0c0c0c0cf0a0f0a0f000f00
  | 0, 9 => 0xf0f000000a000a000a000a5050000050500000000f0000000f000000f0f00000a0af0f05000f0f0500f0f0f0f0a000a0000f000f000a000a
  | 0, 10 => 0xf0f0a0a0a0a0a0af0a0a0a0f0a0a0af0f0f000f000f005050505000000000000a0a00000a0af0a0f000f0a0f00f0f0f0f0a0a0000f0f0f0f0f0a0f0a
  | 0, 11 => 0xf0a0f0a0a0a0a0a00f000f00000000f0f0f0f0f00000000000000a0a0a0a0000f0f00000000f0f0f0f0f0f0a0a00000000f000f00f0f0a0a0f0f0000
  | 0, 12 => 0x500050005000500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x60829740614396406082954284c291424082914041439040c3028f41c0c10740608087406086804180828b41408287412082804062028740c08284406080804
  | 4, 0, 1 => 0xc64280418602804
  | 5, 0, 0 => 0x6082800ea186130a7953820a44eaa404140265480828738a18602009552030414f286281401650c8c2802ca881820a0141820a010a860608287518802803ea0829e3a71430c0400da86041401a5
  | 5, 0, 1 => 0xc8c28042a317855c7143245a080286480829550c4c2803aa001820a1d03241014f2860414021506301050ea192020ab155aa0a00b286041402950c2028042a1829e2c7543020a1cea8650082805
  | 5, 0, 2 => 0x620828042a186055cd94524041402a40a00b1c50c14f166aa19a020a7959820a00e2a4062028050c501053ca1968c005943230414f28618082b25623010500a18605605943240414ba8648143965
  | 5, 0, 3 => 0xcfc10500a19202020146020a45f286180803d5041402138af01050071432d1808f28618ec28051c9018200a3013a0071410500d4e28604143a150c082b970a0c6050059430c0401baab540829e5
  | 5, 0, 4 => 0x4e9010522a182802c8546053c58e28c041439c586082803aa197855c7546020a021283180829e5629010500a18641047952020a0082861c9010050c9200500a9c6130a4552020a78e2a406082875
  | 5, 0, 5 => 0x4e5010522a140163a7146021a00e2c6188029e58a082b938a0c1050075430c0415628654082875060828072a30985007143410400ea86880828750c9029e2ca192080a1d46020a01328648082b25
  | 5, 0, 6 => 0x460828038aa8105011d430c1a00b2868a15c9650c082ac42a18a130a0163200a00eaa4061401650c0829e6aa18a020ab9432404043a8618143965482028038a192021a014312041402a718148965
  | 5, 0, 7 => 0x6041404b50a00b3538a1a5020a7964820a00ea861814048518a898500a181053c854a020a00e28604e801d5
  | 6, 0, 0 => 0x1246020a0143020a00e9c618082803c71a806180828060c082805c7580061809d005001810500d55386181401661808280393d9386280828060c302802d39830c0414f4d60c302802259830c0414f1c601186200a0143020a00ecc6
  | 6, 0, 1 => 0xd146020a7986020a01c9c60c329020a018006480829e50c315020a79830c042029e60c906020a7980060414021500301053c714324060828060c301200a79910618082806a2186020a01830c041402160c901050079938c54082806
  | 6, 0, 2 => 0x4e186020a79830c0414f5460d1410500759203180828060c30105011d80061814f16500186020a1d630c041401c60c9010500758027180829150c082803b4d83240414039600082803a714302401401d618082803a71830c0a00f166
  | 6, 0, 3 => 0x8c186050059830cac0828060c917820a019386041401d600182802c75400618086805001a2820ae5430c0a00b1d600186130a0143020a0089d618082802c71830c0a01c96618bc10500718024060828058c192020a01835518082806
  | 6, 0, 4 => 0xc302802cd58334180828065618605005983020a00f1d60018a020a014006460828050c3010500e1830c041403660c31785005986020a00e5960d606020a019586480828060d5c6020a0183441808280600192080a01558c041401c6
  | 6, 0, 5 => 0x180828039718324041401c68c186020a7983240414007600ad5020a0140060414f1d50c320020a0183020a00edb618082805c71830c0414f1d600182802cd54006680828058c9c6020a01910648082806b4186020a01832404140216
  | 6, 0, 6 => 0x901050071400618bc2ae51808405007183020a00b1d60cbc1050075920c041401c656186020a79830c0a00b5e6001968c0401430c0a00b1c68c181050075830c0414f1660c317820a79800648082875ba186020a01832418082876
  | 6, 0, 7 => 0xc901050045938c041401c60ccc6020a01800c0a00b1c50c30105007d8003180828050018641040143248a082806561810500759386184c28060c915020a018344480828060c32f820a01a28c041401c60c3010500f9938618082ae6
  | 6, 0, 8 => 0xd1460500599386480828060c301053d818006481401650c315050059a4861808280600199820a01432418140166
  | 7, 0, 0 => 0xc3010500e58006180829e50c30105007993861808280600186050059430c041401160d146020a018006480828050c315020a01830c042028060c906020a01800c041401c50c301200a01830c041401c60c3010500b9958618082806
  | 7, 0, 1 => 0x30c041401660c317820a01a3061808280600181050075430c041401d6
  | 8, 0, 0 => 0x618082805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcf09b247ff8b002ae270918473631ff81600668749e3be27c919e9364e
  | 0, 1 => 0xfdb8de4ffc4f123ae27c91e51ff80cf472d8ffe0b003ca058ff801d200
  | 0, 2 => 0xcf49b241978b61cc3d936fe513e00cd089247fc4f9233d0480000fd3ff
  | 0, 3 => 0xc3985b26c435c00fe001d3ff10762db803801ff01fa40f9a00187
  | 0, 4 => 0xfff9f2700074fe051d836fff1fff8cd7e93fffffffe001c000f9a00000
  | 0, 5 => 0xcf4fb3f66844923ee278919ef364ffffffc07940b00001c006fe51ffb1
  | 0, 6 => 0x4761db98582604ca05b01ff1ff80ff8ffe4184326c3ffc580ffff3e4e
  | 0, 7 => 0xff8ff3c000306c441d8f6fe51fff8cd0e9fcf7c4e9230826c000060031
  | 0, 8 => 0x3ffffff9e3ff3ff9dff9fffefff1627000306dfbe270919e9f678
  | 0, 9 => 0xe9c001209018c2193001a000780d700277947fec3ffe7c9065e2c06
  | 0, 10 => 0xffc9f2767a7d93bfe3fcf061608000d400276787d9e3ffe7c01ffffe7e
  | 0, 11 => 0xcf49b271978b003ffffc00001124e0d700007fffff38003a4f1ff9ff80
  | 0, 12 => 0xc030
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1b427ffa0082af6f2b619636f5fc240107e1701c2af6ffbe068368e
  | 0, 1 => 0x90480ffffe5eeaf6ffbfe01ff84034a4a8ffb20083c0100b7e01c000
  | 0, 2 => 0x341b4201e8fe3ffff92f7e00b684fc240107e12da900d0000007b7fdf
  | 0, 3 => 0x1fc7fe5f25c43fc00f60017fdf542435201e8016fcf78017f84bfaf
  | 0, 4 => 0xfff5b570005ff515090041f85fff4fffe03dffffffd00f40017f848020
  | 0, 5 => 0xff6fb7f00000003ef7f2b607a368ffffffd2780200003fc00f7e01ffd5
  | 0, 6 => 0x420352004824040007f09f85ffa4f00ffc27e1725c3ffd005607a368e
  | 0, 7 => 0xfc2fb7a000525440000d09e01ffd4fc2e4b8d5ede56c0006d081960071
  | 0, 8 => 0x2dffff01c3cd3ff1dfedfffefff40150005ff7fffff2f7fedc070
  | 0, 9 => 0xbfc201a0da3bc03920018400700ff00157e17ffd3ffd004007a368e
  | 0, 10 => 0xf345b4779a7da3bf0b80e1f96802003400057e17dbd3ffd6d49ffff6fe
  | 0, 11 => 0xff65b5701e80003fff8040000368e0ff00107ffffeb800280a1e69ff84
  | 0, 12 => 0x1f85c070
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 97 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 97 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 97 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 97 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 136
  | 6 => 216
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x80e2878d
  | 5, 0 => 0x7f7fb8ca7ce84c687bf4df697a59461f7967608678f35bcf774071877731055c715d64c87101c8c76ecbae436dec674e6d0ef0556c45a7336c34ad6469e90f08699167cb66ba01f864e4939764caa73c649a493964398000642394a45fa284fe5f26cc2d5e02de625cdbcc015a5b575059b7eb29571e0891523c8a4b511efd445034b3544c170be7482630e147a0d808438f231842f41ae03e10334d3d8a7e9e3c32f3003b4174e73966549738fe73d02f9417fb2e67e3db2d5cd7af2c0b851c26b676f325ddf9e1253c66e62061a4831b9b4e0517ecfd67178a201d14cf8c391466b55f0fa49cb20f0260ba0e84e368083148e203f3e90602f5773902b05108
  | 5, 1 => 0xf223f341f14790c5edcc4aeded199918ecb908c5e9ee5edde9bd6ad6e8ff8e1de6abcdc2e637154ee4fac21be2b01c15e266222de0dd89d7dc5c9147dc0d00b1db9c9638db6bc35ed99f470fd831238dd588f16bd3c0077ecf7e460ecd16b6b2caad909aca0784cac7790d20c637479dc4e9d50ec3fa3775c06e91a0bfb7ce64bb83fd10bb54b5b0b7dd73d4b7a9af40b75dbc9ab7487768b3b99276b0c9d09db0153d82ae233da8ac4fd0d0a3cb5463a38beb87a273290c9f43449c9e3d16699dcc49169b34e64499fe81f09989c97c9975d774967b719a91715b769113e5438f5fb4df8ebe778c8e0ed0448c7df3808ac6a44f869091ac85565d8d83886187
  | 5, 2 => 0xfd4cf349f9531705f840a0b2f6e1d746f630f00ff4d6245ef4a8dc1cf35dc4f7
  | 6, 0 => 0x43e5a6ea4370c8e141a37f503ea163cb3e7591563dffed743d45a29b3ce606333a9ef4f83983e33f385ec8e5380242eb3782538636af15f8346ace16330ef52231a80ded30d9886e3060454f305ed37a2fd609292da41d8f2cc19fda2c4877812bab737f2b7939922b11d46e29dfe903293946c127a96b3426c90c9925991dde251b493a24076732214ab403213b33882055be2e1f67255c1f65d2121c69f4651c2d5a561c2b91e01afd6b9b18b614d5170178b315ba0beb1550288013ccb4d5134e83c412edf1a3128d66fb125ffa721227ae880f0260ba0e6d31dd0e5af45c0a625f7c09310292090c8210086c054f07b94d5506a72c5f0657c9850447e247
  | 6, 1 => 0x8f97c61e8f8041d08ec3f0f58da572488be91fc38a001e73895ee1208902944a8850daf38715e09a7f95e64c7f60166a7ebb14a77eb9f2877cdff2217bb003667990861f77d3bd13766ca3b675b96b537361c2ea734caeea71f4eae1710c2c2b6daaec266d380ad06b26dd0e69e6686e69e39a5d68b6b4d4684203935f90f1ee5f5742815ebcee5f5e63dae35dd032dd5d0e41fb5cf4d2525b7c3a935b25c00459092ccc58f1d00358550ce056fd873c55576950552b40bc541ee3ac50fd74fb501b71054ee98b7b4decfdf44db527d74d0b67864c80fcfd4c2eb4744c0bcfb04bc13e3c4a25c114494e4b3548d48d6a47e1077646fc9e734638bc034588060d
  | 6, 2 => 0xddc13115dc502ae6daf47542da90f8f0d9ec5d2dd9518d6cd8ba77a3d7735298d717dc14d6e04b7ad6572792d4ec02b3d2dbdfc6d2502e8fd0b1d339ce10085dcdf7ec3ecdf081aacdeaa29bcc7c29d1cb4886e5ca1aedeac97e0056c614ac58c5dd817cc59e75ecc5700b44c4261685c3c051f7c354cf67c2e35fefc1d8da44c0b515ecbf67a6ecbd59f062bc5f363ebbe5f767bb78fa15bb2aee5ab960281ab8ac1506b5238496b32afe92b1857134b0895a51af39fffdaea3e454ae30fcbfa7bb222fa4a5e337a3ff4a9ca30732c0a2c94220a2965c229f150c9a9dae82859d1f6fec93621e3d92e607d592cc13e3925c6e2e912c7f73907948c58feb4249
  | 6, 3 => 0xff8168a2ff3497e8fdd207b7fd1d9b12fc34942dfba20aa8fac9d792fab971d8f9248aaef73a450af1098be0f0dc2aa3ef6113a7eec460d1eac8395de9732949e9201473e59d0667e4880f70e3a77b58e3671ea8e17805f1e021f484df9b2baf
  | 7, 0 => 0xbc640ccdbb341e12b5f0be62a967b5099d544d897a230fa4638b81de5bafac8c3d5622630f0260ba0d6ebd47
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80a20000244c420000420c1200001440a200002148420000324c8200000180a200002048020000410c12000000080100000080620000304c020000214022000004885200000080e200000280e200003444020000314c420000214062000024440200000180e2000034085200002140e20000104402000024006200000000000300000000020000000000000000000100000000040040085200d040085300
  | 1 => 0xc410000000c110000000811000000040100000008410000000c510000000c9100000000610000000c8100000000a10000000c01000000041100000000e10000000021000000085100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x3863463050cb0c62820c5186089202147146085103043081
  | 5, 1 => 0x1524462451831454053c21850831461c50850830c514a142
  | 5, 2 => 0x4214509a6581825ca0c55950451c509440b0c314a1530c5
  | 5, 3 => 0x7c50851822831de40208215d0dc0820c24420c50c108309b
  | 5, 4 => 0x18614215a186
  | 6, 0 => 0xa11468289c38a18a61621209640c21048a3162845820102
  | 6, 1 => 0xa4612a9c29c5865a670c20859420829831650a7196184820
  | 6, 2 => 0xc31610e8083085105ac20829430830c39c68c2082585885
  | 6, 3 => 0x8a75829430c61431a51048611208440a51600e2b05867142
  | 6, 4 => 0x8271a116212e1830e10e61058040ad0e90828868a1965ac4
  | 6, 5 => 0x9e51838821841459050a19451a08461acba0166086aa2168
  | 6, 6 => 0x9c68629e7ae51451028859c6827806945b65
  | 7, 0 => 0x4104104104104104
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 7 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 2 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 3 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 4 => checkCutEntry dom_58 roots_58 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 121 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 121 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 136 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 21 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 21 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(1, 17), (4, 36), (5, 21), (5, 37), (8, 40), (12, 44), (16, 17), (25, 17), (49, 17), (20, 21), (20, 52), (29, 21), (24, 56), (28, 60), (32, 36), (32, 40), (33, 37), (45, 37), (41, 40), (45, 44), (48, 52), (48, 56), (49, 53), (61, 53), (57, 56), (61, 60)]
def r1sG : List Nat := [1, 4, 5, 5, 8, 12, 16, 25, 49, 20, 20, 29, 24, 28, 32, 32, 33, 45, 41, 45, 48, 48, 49, 61, 57, 61]
def r2sG : List Nat := [17, 36, 21, 37, 40, 44, 17, 17, 17, 21, 52, 21, 56, 60, 36, 40, 37, 37, 40, 44, 52, 56, 53, 53, 56, 60]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [67333226828049]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 116
  | 5 => 482
  | 6 => 267
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8dd169668d32d8de892d5799869a3f1086313c1d8595b9d984f727887c3f74257c1ff44d7ba30e2c74d86e0f744d37a4733952286f20ac466caeb8066c5b59266c1194ae6a22fa51670f2b5b61e0841a61a650405c6bf2c45c2d0eab5b4b84315881716957f22f7f57356860556698e75317befb514a2b685045d6bd4f00b10f4e0d77e84c5a71204be04f1a4b50115749a7f04548e94d2848539a3c4589877443a46d8a4324bc2732c938c4311a229f2f6078f72d94f5a92d4f2d7926472111240ec23c230713a71bfa484c1a1dbf2e19c1e9771951c1e618e298cb171da506167b091b14080bcb13978d450f14030509025e5708cf78d90717bd470238e6e2
  | 4, 1 => 0xfd7955a8fb40f6d3f9039f08f8dc32d9f6a3d404f612cadbf5d78ee4f5871927f521829af39cd242f31c8339ec5eaa1aea816bb3ea1bd526e98767a4e8fa2a07e89724cee6a95825e5e448e4e3abea0fe31ae0e6e1677936e09a9b9dde40b583d98b4addd966c025d57aa5efce6f8f41c9edc1c5c7bbf2b1c4f33c76c4a87f10bc609cf0b6b5c563b635dd42b476a262ad79c398abc7093caa43ba91a5c54802a4b589c7a212e87ba1618fc89e6764e79e01346b9a2400d098e52c04962a80d1904e5fd1902020e68e548b858dda2182
  | 5, 0 => 0x1e315a9b1db690c51c1963d41bd6e50d1bcf9f5c1b564781199b7a791975f96a192a4412191de8ac1905a3c5190594de18ce456318cae5bb181e8be717346d811621fad915e856d7147a7c801411248e1367dfa0136590db12cf439012857f18123ce57e11268281110c0ce510f606ea0fbb749a0fa7d1610eee23ac0ec247640e40e8740d6f728c0d5c65d20ca791a00c99eff30b48de8b0a1c8e860a105bd40977acc509025e5708469acf08290f780819861407fa063c07b594e007a6ae220713faa406c9ff82067e0ae3056e4f4d0481472c043da48e0425bb1103f3b3ff03f026fd030e696302c671010180eac0015338f0008e1410006da6e6005e3ba2
  | 5, 1 => 0x3f00cc063ea21b4e3e8a5df23e4d87653d98742d3d707d9d3d4decc83cf0e38c3cefa4523c6f90e33c0475633b158df33a63ed503a053c9839de06de38e83da238b86b65384b6b70381fbc5637a11b2b374bd85f36fb77fa35b5602534d9a281341b48963382998732e4419e329b4ccc2f8cff892f7217c02f15b6772e77ad332decfa6a2de2902e2d3ba1b72c23a49e2bddfefb2baa31592b071b252aa8ee3f2a7893a82a4c577b2908a1ea28a984d427f5a75d2594ed48255aeae3254750e923edf0df23ec013b23d63a8b234aa049229f95bd2293deb7228ca40f21646f5a21427ebe21235ea120e31099208aaf9220544fc71f9f7b951f53417b1edf2e46
  | 5, 2 => 0x63cdf58e61e0841a618636ce61278616608e9310606dbc78601127925ed0ee865d88989c5d2a24b85cb6b81d5ca9c7ac5aab58065a85680759dc2d9659029daf57395e0956cc5e1456a0aefa56524dc656320da854455366543226eb53cd51b5532abcb752fa22df5275278052694ce1524059415221d82d52021f36518247e7516006ec511f9a7650cd4e655045d6bd4fb83edf4e0d77e84e0c75084d96a91b4d75d2834ba629404b23f84b4a5261f249ff9b3f48539a3c481e08fb47d92ed847d57a3247d18c7645b87f4945816c3d44f7b47d44a534b6426cf3df420fef31420da06c41392adb40da7a2340a07bcc3fe561fe3fab61433f7d3bb93f07a5f8
  | 5, 3 => 0x89536797894a162a88eec2e88801feaa8728da64871f64d786c0b41f8686b5c885da19218595b9d984be8e9784b644c88461cac884546dd483ecf85283e6dc26825243387f245a1f7f201e397e8f50c57e51743b7d5789437cbeda347c8fee157c469bcb7bb2bf037b3b56c67b00a1797aeaaa7d79d46dd97902f7f178fb772d7766822176d077ef76b88250762a5d3f75f5e71575759d7e74d87a66747136bd73fa216e73ad0b797339522872695f537248c2b371be5ad371058c8b70f59bda70bb1f54709bb8306f3a756a6e9c86046e59f6666dad82b86b9766d069478a3067f2c08867e1bddc66ad7399669efb9f6622a6ac65f3e7f0651723fa63d88dfa
  | 5, 4 => 0xa79a6ee3a750aa6ba73bbe2ba701bfd4a6f1f9b3a52bd3d5a4cc1102a4869feda46f83b2a44bf0caa427ef35a3ed4012a3e6b599a3e2507da3b341bba326f9a0a2551b0aa1c8e06da1a02c70a0e30c109fc3c33d9f501d439eac57609e58fef09e475f629e0fd67a9e0d82cb9dcf420e9d95b4749d8b64689cd9d4819b5d559f9abbdc7b9ab6674f9a8df09899d9dfd498837da698552f7c97820a6595a2539293b6619392f0ee1f92d5681391bd9fd2915814099102468e908fbf908ff266398fde84458f9bc8388f8176448f5f2f068f0b0f388ed0f6788ea8427b8dd189e58da16b8e8d78fe178c9162d18c58334e8b3300fa8afee9828a290b1589b06c45
  | 5, 5 => 0xc7ad4639c72d0fefc6fd700ec62bfa26c459c992c387b5b5c330a410c2cce36ec26e32b6c234345fc1a3d92bc0cbcd99c09de4c0bfc5ac50bf0432a7be2985d5bdf67f9abdcdc475bdc3ef48bd95a49bbcf4348ebc60b320bbfaae96bb529784ba8fe4bdb9db108bb75f0a0ab7005952b6a1207db666be5fb64744c0b638308bb636dfd9b5e8bb0cb5c89b4ab5b81fccb37fc0f7b36511dbb309da59b2213300af1d9145aee2e241aee12596aeb61176ae95cdc0ae471e91ade27405ad376056abf9f0bbabefb70dabc99746abb14559aac970b1aab386afaa79f45aa9e36657a9928a7fa89a3d87a88419afa87c7d6aa8693be9a7f981b9a7d45a3ba7ab0782
  | 5, 6 => 0xec24d236ebcd152deb9b9be2eb82f204eb4bbe13ea816bb3ea34497de9eea714e8490cdee84604b3e7b62378e4a7dcb4e3f3525be3e339b9e31ae0e6e263fd54e20d216ce0467ee3df413542ddf88c35ddcdc90adcaa7879dca0a585dc41f4cddc1fe8acdb160f19dadac2fed9a22f40d9813583d966c025d910d761d8ddb044d86beb13d85c032fd7ba6109d7728811d769d06bd72a2346d6052bbfd4063ec3d3af844cd31b5b21d2e59790d2b01556d2794313d24c04fcd1c21e45d1b62c11d18accfdcee19504ce6f8f41cdf28575cdceb5a7cd98ca1fcd37041acd167fabccbb0b7bcc962d78cc0141ddcbb852facb148ce2c9fb638bc8c0853fc86458fb
  | 5, 7 => 0xffe0074ffe1d05b6fe0638befdffecddfdb6e1a5fd85cad7fcafe76cfc34ea16fb9e59c8fb19ee34faae0d6dfaa9516efa778897f99701bdf93d336af8356b15f7eba69df75ea2e8f543f1aaf4e6ecfcf4ba5e77f47da22df33d6921f2bc5fc9f2543984f1d67e34f174f2fff15c5c2ef1164247f0f0762aef23fd59ee6614c2ec791f78ec2b8ad1
  | 6, 0 => 0x413a3cf6412fc6e53f0a35413e681cf73e0a75e93d4decc83c4f6d7f3b801f053b158df33848117737a3a9353537f89934d9a28134d6177a343d686b33054d3b2efcc05d2e6acffc2de2902e2d3836de2c9b71eb2c3cc1332c02c2dc2baa31592b9dd52c2af9617429aa03b1296fc6632962e93a283f5fd5270d52a32695ee6a25c08170256e45e72561d0b82527d26123b7f5d720c4ade91a81b71a1a404ce9186b74c0165524d615bc75c7145db8a3144895ee1204503610f606ea107f9fde0fc70a410ef334200dccc3f40d5c65d20ca791a00b8b0e640abea6d0071568b505d65b6e04c36f2003b5e5e9023e0b87018aaa500182928b0165ceae0003e16b
  | 6, 1 => 0x747577fd7430f06f73c8ca2a736bdd5f72b1ae6f705bef6e6fd7d6766ed843656e148ba06b9766d06b3e973e6a00ee9669393e0e67f91058674d25b6672b1cfe6711cf2a66f02108657c412f63d88dfa621a1eac5feb1bbe5f542ded5dcf7d955c2c0a365b87a1f459e07bb9567a3ffc5636ac8655fcae2f54a275ab546d3160532abcb7523d81b0513621b1505750c14f81cdeb4ecd458b4e2f9c214d75d2834d53bf224c77f6af4c65983e4c06e7864bcce92f4a79e72947dcd74c47b36e114779459b470002204637ada7454a6ef144460e5c4441741444265af944099ede43e2c35c43bf601d43bc545e43a8c50542e5c3df42871327424d14d0419231bb
  | 6, 2 => 0xb8c06905b79a6cebb764b8d0b750cc4db6ac893fb67a6c83b61bbbcbb5e1bd74b2546301af7648c1ae1a988cad43d585acbd2288abd57362ab5134f3aae3c236a9550c6ba8c1066ea7b0f6fca7305970a4086f5da11a66dc9ff788ff9f9677639d0094709c25a7509aea8a109a3f766197d0469894dc704694da21819443d43693fa0fbe9380c0119360afdc92bc0a0791d4270d9132a1139130054090f5561d8ed0f6788e58c91a8cba4ab68b84ec7a8b17ec858aec3d6b8ad419c7857113ac856ec4e78511c4a48268ca7381e2378c7f6599de7d366e1d7d0dd7437c198fe07bdf91897bac8feb7b80e0d17aa3c06377e3282076b88250765b7da274dfbd38
  | 6, 3 => 0xf71871dff6b9c127f67fc2d0f5219c1ff4a6a8c5f1cbb8cff0f135e9f09884d1f072417cf05e867aefce870ced448ad2ed04c123eb0c2bfdeaadceb4e822043fe7ad1545e7146636e708ad03e702f0b4e6a9fc4be66f4d47e6427c7ce5b63f85e4f948cde229ff38e2065f60e185b838e0a604e7e0632a72e0457f2cdf95c963de1e5852dcc2a81ddc1fe8acdbfbeeb8db02d8fadaa42842da6a29ebd8d4ca31d83c1b22d5faf238d59c4180d5624329d21a5b9ed150aec3d02f1cc8cf0e756bcd9b1e41cd133ccaccbe6076ccb48c12cc7a8dbbcc003137c9f928a4c94a0ad8c85e8718c7d0788ec7902569c771c7d6c6785629c5ba9f02c1ca31ebc0e48d2f
  | 6, 4 => 0xfffcab18fdf10938fdca179bfd3c3506fcafe76cfbdcfa7dfb7e49c5fb534a36fb48fe7ffb439ac1fa778897
  | 7, 0 => 0xed0bf776e8865fd0e3c1d732dda09adcd3b21256c927feb7c7ac3e4dc57e2f84c2a4578bb9bca21db479dde1a323d1d68cff9f0a788d0285782e51cd77f453766921a5eb6888f6dc433ec291390efd9130ead9672f8f29321944d73e1269e6c3
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc88880003300330033003300c0c0c0c0c0c0c0c1111111133333333cccccccc00000003300330033003333c0c0c0c0c0c0ccce222222222222222
  | 0, 1 => 0x8800880088008800003000300030003ccc0ccc0ccc0ccc111111111111333388888888888800000330033003300338800880088888800000000033333333
  | 0, 2 => 0xcc88cc88cc88cc02222220022222200ccc0c0c0ccc0c0c3333000022220000cc88cc00cc88cc033003300330000008888888888888802222000022220000
  | 0, 3 => 0xccc0ccc000000000000000033330000888888880000000333033303330000044444444444444ce222222200220000cc00cc0088008803330333033303030
  | 0, 4 => 0xcccccccc00cc00000330033000000008888888088880003300330033002200cccc0000cccc0003300330000330033c0c0c0c0cccc0002200220022000000
  | 0, 5 => 0x8888880088880003300003333000033cccccccc88000003230323032303230cccccccc0000cccd11111111111111100cc00cc00cc0002211221122112211
  | 0, 6 => 0xc0c0c0c0cccccccc000000011113333444444cc4444cccf300330022000000888888888888cccd111333311113333ccc0ccc0c0c0c0c1111113311111133
  | 0, 7 => 0xc8c0c8c0c8c0c0c3300330033003322cc00cc00cc44cccf322332233220000ccc0ccc0ccc0cccf300220033002200cccc00000000cccc011003300110033
  | 0, 8 => 0xcccccccc88008802222222222002200cccccccc8888880222222221111111100cc00cc0088000111111112222222200cc00cc00ccccce200220033333333
  | 0, 9 => 0xcccccc00cccc00030303030313131314444440044444400000000000003333cccccccccc00cc033003300000000008888444488884446222220000000000
  | 0, 10 => 0xcccccccccccc0003333222233330000cc88cc88cc88cc8b33300000000000088888888cc88cc8b3332222000000004444444444440000022000000220000
  | 0, 11 => 0xccc8ccc8ccc8ccca220222022202220cc00cccccc00cccf3331111333311110000cccc0000cccf333330033333300ccc0ccc088808883030303030333033
  | 0, 12 => 0xc000c0c0c0c0f322000033220000000044440000cccf3333333222222224400440044004400000003300000033cccccccccccccc03333222233332222
  | 0, 13 => 0xc0c0c0c0ccc0ccc3333333300002222cccccc88cccccc00000222200002222000000000000888a22222202222222000cc000000cc0003333332233333322
  | 0, 14 => 0xcccc4444cccc0002200220022222222888888cc888888cf311331133113311cccccccc44444445111111100000000cccccccc000000cf333333333331111
  | 0, 15 => 0xcc000000cc000003333220033332200cc88cc00888800033333333333322000000cc880000cc8b333333033330000cccccc44cccccc44000111100001111
  | 1, 0 => 0xcccc0000cccc4447333333333303330888888880000888b030303033333030880088888800888b230323000000000cc000000cccc0003330333033333333
  | 1, 1 => 0xcc00cc033333333333322220000cccc00008888003000300000000ccc8ccc800000002222222233333333000000008888888b333330000000000
  | 1, 2 => 0xccccccc000000003333001133330011000044cc000044cc000000000330033cc00cc88cc00cc88000000033333300040c040c040c040f300330033333333
  | 1, 3 => 0x88cc88cc8888888b300330033333300000c000ccccccccf333000033333300cccc00cccccc000002200220022002200cc00cc0088008b333330022222200
  | 1, 4 => 0xccccccc0ccccccc3330000033300000ccc80000ccc800033330000333333330000000044444446222000033330000cccc8888cccc8800003030300030303
  | 1, 5 => 0x4444000044440003333332233330000000000880000008b333330033223300cccccccccc88cc03130313031303130cc00cc00cc44cc44000000000000033
  | 1, 6 => 0x44cc44cc011001100110011000000cc0000cccf0303030323232320000000088880003333333333220000c0c00000cccc0003333110033331100
  | 1, 7 => 0xcc88cc88000000000003300000033000000cccc00000003322332222222222cccccc00cc00cc03333222222222222ccc0c0c000000003030333030303330
  | 1, 8 => 0xcccccccccc000003322222233222222cc88cc88cc00cc03333333333223322
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x319051640318060b4050b0a0840317050f405160a0840315060b403140d0f413050f084030d120b40305110a403100f0e4030d060c403050b0a4060509084070605044030201004
  | 4, 0, 1 => 0x605160841f061d104031f060b40324050b4031f06164232205004030605114030621004030d0b2041f06001e4070d061d4031c060b40306051b403050c0a40306051a40319050b4
  | 4, 0, 2 => 0x3062c0b40306160e40312051640306050c40302052a40306010b42b1f0600406051108406210008403052a294032305284270500264030d0625407051d0a406050b0840318120b4
  | 4, 0, 3 => 0x306053540334050b4030205334030d0029406052f0840706051d4030d0f32412050b0840331060b4030d0630406050c0840312051140306052f4032e050042d06050b403060b0e4
  | 4, 0, 4 => 0x33e050040302050b4033d05004033c050f40d100f08403050b294030d0b0f4033b02004030d3a1040305300a439060500403050f384030d0200407063700406051d3640312050c4
  | 4, 0, 5 => 0x302050040605300844506051d423060544407030d0f40305002940734051d403060530403050043423060542403050b41406051040403170520403063f0b4030d0b0a4031f06254
  | 4, 0, 6 => 0x63716084020500084030605094030d061144b4a05114470605114031f100f4050029084030d060b44b4a050b40306054944506054844706050b40706054640306370b4030637164
  | 4, 0, 7 => 0xd060b0840d061608403051a0a406370b084
  | 5, 0, 0 => 0x57540d06005000305160a4035606051050355060516523541f0600523060553085000313050f403520605105032306055150305000a5054f0605000850323064e005032306054d5070305000a50306052a1e5030d06004c5
  | 5, 0, 1 => 0x5d06050008506050016085035c06052a5031306050050306051004503230605335035a05160a506052a5b0855a06052a0850003050b0a40323590600503230658005571205000855703310600503060500115035506050b5
  | 5, 0, 2 => 0x35606050b50306051063560060510085035a06054d55703052a0a506052a081e50323062a0e50323062c2a5031406051d5036006050b5030d060062561030605005032312052a50605000b0850360060516503235f065e5
  | 5, 0, 3 => 0x3230d066a505000a69085030600100e50306050b4c503062c00105035406050b5036806051652b0306052a5035605000a503540605165032306006750312050010566060500085030d06102a50306050065564230d061d5
  | 5, 0, 4 => 0x61060500085030d06006c5470605005b5031406050f503170605005032331062a5575406050b503140d06005030605000c5030637005b5030612050b5035a06370055c06052a08513060500085030605006b50305000a4c5
  | 5, 0, 5 => 0x57030500295032306050b557030d000f52b0605004c503310600105032306051657003060500503231f000f5030637001e50306051662523066f00085031205000b56e030605005575405000a54b4a05005b5036d0605005
  | 5, 0, 6 => 0xd06005b085030d061d1055a0d0600085570302050050305102a0a5032374056356423051d0a5070306050050637005b0855a063700085035d0500625030605002f50305000a62573230605725030d06001e571030605005
  | 5, 0, 7 => 0x30605165b523060516085032306057650306057562503060500365063700081e5000306050b40334050010561031205005270305000a5035c0d06005000306051640355050f5b52355050f08503230d742a503230605115
  | 5, 0, 8 => 0x3230d0f2a507060500085037906052a503060510785070605001d5037706050050305000a6c557030d000a50d0600081e50306050b5b52306050b085035a06050b5031405000a50323060575503231f000a557030d060b5
  | 5, 0, 9 => 0x5a060516085030d00100f5570305004150006050b084030605007b5000605160840306050b2050305000a1e503560605005035a06051150323000f0e5037a0d060054b070605005000306051142b030d06005035c0605105
  | 5, 0, 10 => 0x5000a5b08503051d100a55a05000a08545030605165037d060500503060516305231506000857c470605005030605004c5642319051d5032306050c5035a0605755645606051d5575206050050605006908523060576085
  | 5, 0, 11 => 0x32306052f5000306050c4031905005b52319050008505000a081e556060500085037e06052a5030605322a55703050b0a5031419050050305000a29503230d2a0a55706052a085035c05000a5032312050b503231c06005
  | 5, 0, 12 => 0x27030605005030605008355703060533503230682005034f06052a506810500085030605102a5000312050b40323800600557030605515035a7f052a52b0305000a5060500084c5030d00100a503067f050b503060500625
  | 5, 0, 13 => 0x2306058a89506050062085030605006c5072306051d5574b4a0500503880605165038706050055747060500586231f06005570312052a5000306052f403060500855030601004c5570306370050305002669523068400085
  | 5, 0, 14 => 0x3230d100f5031205004c5030605107250605102a0850306051d3256406051d5b5645a06051d5031305100f5030605008d5032306008c50306050b2a5238b0d0600523800600085035d06052a5030605162a5641406051d5
  | 5, 0, 15 => 0x570d060008503052a0a6954b231f06005239005008f514060500085031f06005b5231f0600085035a1f0600557541205005000706051d40703340500557063700085036606052a5032306010058e0306050b5231f06001d5
  | 5, 1, 0 => 0x4503060500557030605165610306052a50306050f325472306052a5035c06050050306050092503060500305068400081e5030d060032503064a050b5032306372a5031306052a5570355050f5032306009150605006c085
  | 5, 1, 1 => 0x306050b1d503020605005037e06051054b4a05001050306051d165470605001050306058a1050306370010503960605005035d4a050050306050095500030d100f4234a0500945030605002954b234a052a503930605005
  | 5, 1, 2 => 0x57030d120055c06050008506050008925030605164854b0306050b52306372a0850306050038503230d009a50323050099506051d100850398060500597230d060050306050b0854b0306051655703060511503060516085
  | 5, 1, 3 => 0x306000e5b503062c005b52306000e085035a06000e523062c00085570315060055706050b085031205005b5030d06105e5030d062a5b523120500085230d062a0859c060500085036606051d5035a0d062a5039b05000a5
  | 5, 1, 4 => 0x30500320a5032306009d50306050b0f5037a1f060054b030605115031306051d506058a10085030d06000b5700306052a5063700100857c030605005030d5d0600503063a05105037e06051655705000a085030d0600165
  | 5, 1, 5 => 0x3230600a050323059f0a5039e06050050306050b10503060516105070306052a5030d6606005570319050050605100f085035505100f55703180600503600d06105035a7f05165033c06050052b0605000850d060010085
  | 5, 1, 6 => 0x6403230d0f5570312050b5614b4a050050306052a69557031c06005a40605001e52306051da3503230d74005035c0d062a5030d1306005033106005b523310600085060500a2085570306050c503a1060500557880605005
  | 5, 1, 7 => 0x35566050f503790605005035d05000a5030500160a503a7a606005031305000f5037706052a503052a0a5b523052a0a085035a052a0a5030205004c503a50d060050306050b0a5032315062a50323060530561030d06005
  | 5, 1, 8 => 0x36605000a503ac060500500030605304576406051d5ab030605005032306aa2a5036005100a50323a905005032319052a503060500a85035606052a50500100a08564230605465032305002959e0605000850305000b0a5
  | 5, 1, 9 => 0x575406052a5031305000a557031f06005039b0605005610306051655703240500503190500105037f05006250323020500503130605165070306051d5035c0605af503ae060500503060500ad5035a06053050306052a4c5
  | 5, 1, 10 => 0x7030d0600506050008b35b2030605005030637b100503b006052a5610305000a5030d000f5b5230d000f0855706050008503230d060b557031812005610306050b5032337000a500030500294035c052a0a503230d06165
  | 5, 1, 11 => 0x323050fb6503060500b55035a0d0616564230605045031706050b500030d060b4032306059f50306050b0c500030d0616457030601005032306b400561030605115070306050f5540605004c5000302050040306052a625
  | 5, 1, 12 => 0x306052a6c557030d062a5032313050f57e06050008506050032085031406052a503231f062a56406051d105030d000a5b5640306050b5230d000a0850637b10008564030605165034f06052f52337000a08503060546105
  | 5, 1, 13 => 0x618806050050706051d10523060500b75070306050b5030605000b523060500405031f06001055a7f05000852306b40008503560d06005030605001650323050b0a5030605334c5570306000e55703062c005032305160a5
  | 5, 1, 14 => 0x323b9060050306b8005b5
  | 6, 0, 0 => 0x8e5703060500603235405000a6000323063700500035c06052a500031306050050323067f052a6000305000a69557030605002a6000366060500503602305000a623060500088f664032319050066103230605006000360060510503239006050060006050010085
  | 6, 0, 1 => 0x30d06005b5070323060500600230d060008500035a0d0600503230605004660023063700085032305000a26603230605008965703064a0500603230d06005b6035a230d06006239006050008661035a0605006004b234a0500500610306050050047230605005
  | 6, 0, 2 => 0x35a2306051664b6423060500600032306050b5230605000889664030605005b6642306050008664035a06050060003230605165574b03060500603060500102a603ba230605006570306050008664230605001d6640314060500600032355050f557030605001d6
  | 6, 0, 3 => 0x3231506005032306051d2a6000306050069500035a0605165035623060500600000306050b403064a05001060352230605006000003060516457032306052a657030605000f6032306052a7260007030605005032305000a5b6035a2305000a60323064a052a6
  | 6, 0, 4 => 0x3bb23060500603230605009464b032306052a603a7230d0600603237406052a6000305000a5b50323060500046032306052a086002305000a08503230605004c6036823060500600035a05000a503550605005b62355060500086035a5506050065703060500106
  | 6, 0, 5 => 0x30605004c5032306050f2a657030605000b603230d06002a64b03060500106032306050026600032319050050003560605005030605001008657030605000a603600605005b66023060500086035a600605006030605001d1060323bc060500600570306052a5
  | 6, 0, 6 => 0x32306052a0a65703230d060066157030605006000306050062503235f0d060068603230d060064b03234a05006470323060500603230605102a603060500100f6005754060500503685a06050062354060500086035a5406050060323060500bd60323060500626
  | 6, 0, 7 => 0x32305000a9a600031406050050003231f06005614b03060500603230d060008603060500100a603230d06001d6032305002a0a6032306370008600030605102a50323060500a3600642306051d573032306052a6030605005bbd603230605006c6035a060500626
  | 6, 0, 8 => 0x23060500081e6031306050010657032306050b600030605001e5035c23060500657640306050060323060500786230605005b086035a0605005b6032306051d1065a23060500086030605005b6c6030605005bbe600030605006c50057030d060054b03230d06006
  | 6, 0, 9 => 0x323062c00557035506050064b032305000a60323bf060500600570306050b5032305000a08600032312050050003230d062a500035c0605005032305001d0a603230605100f6000605005b085000306051d105005a06050008503230d060010657032305000a6
  | 6, 0, 10 => 0x3230500100a603230605009a657030605004c657035406050060003233106005640306050010623067f05000860388230605006570360060500600030605100f5002b03060500500030d060010564032306052a600570305000a500060500081e500032306000e5
  | 6, 0, 11 => 0x30500100a503602306052a6035506050010664032306051d60323060500726030605002a5b6230605002a086035a0605002a6035a880605006000323052a0a503235506052a6070306050010657030612050068e03230605006c00323060500603560605001d6
  | 6, 0, 12 => 0x3235506051d657030605005b6035c0605002a6572306050008657035a0605006032306052a6360323c206050060003230d000f564032306050f603064a05005b60323c1060500623064a05000866403230d06006032374060500603235406052a60360060500106
  | 6, 0, 13 => 0x3230d000a503230d5506006005706050008503230d06005e64b030605005b64b230605000864b035a0605006030605005b086035a060500086030605001d5b6230605001d086035a0605001d6037e23060500603230d1f060060355660605006032306058a006
  | 6, 0, 14 => 0x32306052a5b6035a2306052a6030605000f5b6032306052aaf6230605000f08603235505000f60360230d06006570323120500664032305000a603060500081e62306058a0008600037e0605005c303230605006034f230605006000306050032503230da606006
  | 6, 0, 15 => 0x306052a5b5002306052a08500035a06052a500570312050050323060500b6603230d06000e65703067f0500623060500100860323540d06006035a06050010600034f060500503230605000b603a42306050060323060500166730323060500600035a7f05005
  | 6, 1, 0 => 0xa423060500086035c2306052a6035a060500166032313060500600030605000b5030605000a5b6230605000a086032305000a69600035d060500503235505000a60003060500165
  | 7, 0, 0 => 0x3230605001d657032306050060323064a0500603230605002a60323067f0500600030605005b5002306050008500035a060500503230605005b6035a2306050060323540605006036023060500600032305000a5032355060500664032306050060003230d06005
  | 7, 0, 1 => 0x306050010503230605000a600032306052a5032306050010603230605000f600570306050054b032306050060323060500086
  | 8, 0, 0 => 0x3230605005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff26038e38b0a28b8b830fefffff04038e38bfa28b8ffcf098d
  | 0, 1 => 0xe38220071c141e38faf830f67ff3c260071c74fe382200003eff
  | 0, 2 => 0xf3ce6c3ce0980e28fabbf00980f38e6c38e3880f3c2603c00980
  | 0, 3 => 0xe380000003ec0f3c04038e3e800c3d9ffcf0100e3822038e3eae
  | 0, 4 => 0xfff1d0071c100f3826038e3880fc0ff038e064fa28fb038e0880
  | 0, 5 => 0xf38260381f88ffff26038e2eaefff04fc30f6721c71d03becec2
  | 0, 6 => 0xa28fbfc00367f0c7d9ff8e0880f3c26fc3ff67fe38b8b831f67f
  | 0, 7 => 0xe38babb8e38bde38fbffcf3980e38faff8e3880fc004fc31c64f
  | 0, 8 => 0xfff2603cf0980fff2603cf37721c7040030c88d1c71dff8e3eff
  | 0, 9 => 0xff8ff028a3e7e0c0d9c000003ffffe6c38e0000f0326cbce0100
  | 0, 10 => 0xfffff03ff3fc0f3ce6f7f00100f3ce6f7ff01000c3d900400100
  | 0, 11 => 0xf3cfeff8e088ce3fe2fff0fff203f00fffe3ff0e3822328a2e6f
  | 0, 12 => 0x1c74747c0398000300ffffc98d000c0c001c00ffffffc3ff3fcd
  | 0, 13 => 0xa28fafbffc10dffcffc00f000d0000037ce098c1c01d03ff3ffd
  | 0, 14 => 0xfc3ff038e088df3f263fbefef2fffddc830c000fff043ffffff2
  | 0, 15 => 0xe00e203fe3fc0f382603ffffc003c00f7fe3fc0ffbffc800c032
  | 1, 0 => 0xfc0ffcbffffbef3c04368a3eeee3c22378e0000e00fb038e3eff
  | 1, 1 => 0xe2c3ffffcd03f003471c100f3c0403cf3fff0002237fe0100
  | 1, 2 => 0xff80403f0ffc200700fc00064fe3ce2f4003ef01c745478e3eff
  | 1, 3 => 0xfff26378e3ef01c7fffff03ff0fc7ff0041010d1c70437fe0980
  | 1, 4 => 0xff8fffb803e80f00fe03f03fff000d9cbc03fc0ffcff0075c151
  | 1, 5 => 0xc0d903ff3fc00040037fe39b0fffe6c28a3e3ee38fbc800000f
  | 1, 6 => 0xd9fc30c64200700fe8a2eaf0002203fff980a00fb03f03ff0
  | 1, 7 => 0xf3c04000e003003f0003cf098dff8e6c3ff098de2800028e2e3e
  | 1, 8 => 0xfffe603cf398df3ce6c3fff9bd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffff2cb030b6db8bb3cfff7fffd0eb2cb030b6db8b8c30bcd
  | 0, 1 => 0x1c1ffff8fb3cf43230c2f34d34fcf0002f14000bc5
  | 0, 2 => 0xfbeeff4c00bc5fedf8bbf03fc5fb2efd72cb03030c2f34c00bc5
  | 0, 3 => 0xfffd0e8000bc530c0023fffe3ecf3d0c8c30bcdcb2c0c3fffe3e
  | 0, 4 => 0xffffffcd3440a30c2f372cb030fc0ff172cbbf5b6dbfbc000000
  | 0, 5 => 0x3002f1723700afffd0eadb6e2efffd0eb3cf43234d3f3c104402
  | 0, 6 => 0xb6dbfbc000000cffd0eb2cb03030c2f373ff43affff8fb3ff43a
  | 0, 7 => 0xb6db8bb2cb030cb2c0c3efbbfdffff8fb203000fc0d00013440a
  | 0, 8 => 0xfffd0e8c30008ffffffcc3000834d3f3f3cfff734d3f3c000bc5
  | 0, 9 => 0xff2ffd6db6e2ecf2d0c0000000fffd0eb2cb0303332fdcc00000
  | 0, 10 => 0xffffffff33fcdfbeeff7f0340030c2f37f33408cf3d0c8c00bc5
  | 0, 11 => 0xffffffcc30a0ccbfc0ebfcfff703f00ebfcbff5ffff8fadb6fef
  | 0, 12 => 0x707e03bc503300cbffffffcb2c0c003400affffffff33fcd
  | 0, 13 => 0xb6db8bbfff43affefff40300080000000c30bcd3403f17ffbffd
  | 0, 14 => 0xff3ffdc000bc530d2f3f3cf432fffd0eb3cf432fffd0ebffffff
  | 0, 15 => 0xc80c003f03fc5fb2efd7ffffff03e00e3ffffffff3ffdc0cc032
  | 1, 0 => 0xfc0ff17fffe3e30c0022db6fef00c0022db642ac80ef17ffffff
  | 1, 1 => 0x3ffffff03f00e8000000fffd0e8c30bcd0002f17fcb430
  | 1, 2 => 0xfffd0ebf07fc703f00e8000bc5cbec0e0000bc549247472cbbf5
  | 1, 3 => 0x34d3f3f2cbbf50002f17f03fc5fcdff3cc30bcd34d3f3ffcbff5
  | 1, 4 => 0xffffffff03e04fc0ff17f03fc50000000c00bc5fccff340481d1
  | 1, 5 => 0xcc0d003ffbffd00c0023fcbff5ffffffffffe3ecb2c0c0000000
  | 1, 6 => 0x2f1410440200d002adb6fef0002f17ffffffb40bf17fcbff5
  | 1, 7 => 0xfbec0e00c803003f00ebefbbfdff2d0c3f33fcdfedd0aadfee3e
  | 1, 8 => 0xfffd0ebe33bcdfbec0e3ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 196 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 196 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 196 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 196 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 81
  | 5 => 360
  | 6 => 237
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xce4532b8cc0cd3e3c652f637bb4d48c3baa4f3a0b914e9eeb441bd2fb3fd7e6db2095e5ab15939fcaf6ef317aa8803ca9f32ef909f2930f39939602b98c4e94c94bd762f91bd9fd28b09556e8ad6ca1a8701ba5284c95b7d84a61efd8225170c787a62696e889a71685614c36721945b611a3ce15d50674f5b18087a5876bda757661c205586e6fe534e88294db037194d94aa7d4c6eeb3c46997505428efd0940569e343eedc3b73d4decc83d06d7d83b158df33590831e32e962f72d66d00826d144ec26143ed6235c286c206cd1131b960b481b0e91621aea1f7918d6328d138319630e436e980c0b0fc30966cb5206c9ff820425bb11039515d401e86c06
  | 4, 1 => 0xfb299c06f9f62f85f9d41ec5f79bbff0f138ae23ed48b60decb8233ce88d4ba0e85bf127e8490cdee7e37651e746e62be668dfbddfe6d9e7dfdfe015dea7d066d3b09f82
  | 5, 0 => 0x30b7226c2fc0bab02d94900f2d75a4bc2c4e62e42b5546532b032cdc2afe16d02a2f97ce29d0e7162996e8bf2687209324c23bd423cc615d236db0a5233d8b7c2312171622fa426620c4ade91d7e65fd1d517c1d1bc824741a25034b18e9e60b1745607716a39067164498881637172b15c0b01f1531311d12dbcc4112d97d7c129d76131269e6c311e8a1e1107f9fde0fffb7110fd383080f2f613b0e6003f10dccc3f40d0e71fd0ceeae850cd052730c27a51c0bb8a74a0b8311020b176baf0abea6d00ab5ce1e098448750917488008eb996606c3a2cc05d65b6e0575d7f50544f1ac04cd52000452207b03c451b9034cae9302acece401f0f7ad008a0ec0
  | 5, 1 => 0x5ab598c35a1f44a7586bccf85787a9ed55d9794755d0fa8955b4f8105490d7a353f828945370ac6252b6e2c450ed53ee50d657bb503662bb4f08a7674ef1e0614e2f9c214cf47e524aef1ed84aad3c914a2b3b32498284554959263b4923d39d48e9d546476edf564700071a467f058f45995b38444b45824445ac4743a92d384376bc5643039db142f70c7242d29a89428efd094212058040569e34401bcf1e3f5b00bd3f0a35413edf90653e681cf73e63842b3e1d14fc3d06ba2c3ca731903c1c8f8c3b180c243a1ab2c239cb3e413759f7d436bfc5003513348234b483ca347a857333cd96f03323a06f3206cabd31394c6a30f8817130eb419a30ead967
  | 5, 2 => 0x8a5903fc8918941a88be02cb872347cd8703adf585ae30b48486da5783d5b76981e2378c7f81ee867e033d667d6f620e7cd542697bf992917aaf43677aa98199797200b079485a7a788d02857876e492782e51cd77f4537676e92c1f76125c2c7517cdda74b91d22749342de747f1ecb74675d8f7430f06f73c8ca2a73388c677320f81a70d877116fbce0ec6f41fed76f3dd7566df616216dcde3076ba1ae716a7778196a45958b69694f9c69199e3b67da18df6621603a653667d863ffc7dd635594df62dec52561fe419460ed87bf5ffc37d55ff845c55fae814d5f8514335f218bfa5e5daff25e44db275dc787d85cc08eb45baa24265ae893725ab5a799
  | 5, 3 => 0xb2d8fe7cb022a11cae527cb5ad7f809cad3a29c7abe1ec29ab7def33a9a98d54a9922973a9913871a8278f7ea6e8a351a6c43168a6b7fb5ca50cae9ea4b6085fa3edf0dea3a93688a35ca303a27da98aa220e69ea166b791a048092fa02b9a519f44e7bf9eae8cbf9d18b89c9d06c0bb9d0205f79c9c6f6a9aea8a109ae059c79ad5d1619a1d80879a1b31c2989d728c988f7d0c984b564e9830cc5497f6cdfd9715374e9671158195646c7b9555832a94da2181949fda39941206b9926cbd9e91d4270d91863d9b9130054090c5fcbb9058fcc6902d4dac9003ac318f01360a8ef562e58ee847028eb937238e7efbd98dc27df58b5bc1cd8ac13ddc8aa6ed9b
  | 5, 4 => 0xe5868f6de4d46bc6e3c1d732e28d6eb0e2657f99e1d7e9f5e1d08481e185b838e160f8ede09cb756e0457f2cdf852577dc34116ddc2a383fdc07f676d7dfd7b4d7b95473d76d18d9d6b224e1d69e7e59d58d9f71d464e8a1d440d18ed4292597d2d6c1bdd2568aa9d12a18b2d120386acd4e94eecc2ef81ccb752e7ecae94f36c94a0ad8c927feb7c90fcc94c5b2ca0cc5921f83c425d95dc34a13d6c2989c33c240d00fc1e21f57c1a82100bf37cf21be6585ebbe017946bdb31ec9bd09913cbc6778f2bc20f7bdbbc1417abb82f89bbb4d48c3b914e9eeb86c33b2b7f225bbb6c65afbb66224e0b633d4ddb5fe05a8b51b53eeb4f00b48b4e9ced8b4b75902
  | 5, 5 => 0xffe19387ffb898d8fe5d90aefc598220fc2531d9fbfad168fbc0d311fb631b0cfb48fe7ffa62ac60f9972809f978d427f956035af5219c1ff50f974df4eff3a7f4bc1a41f4b7de4bf2e362b7f2304c6af21d98abf0dc43f0f0ab03e2efce870cef80d2ecef222234eef08211eee823ddeeb6ab84ed710b64ed631480ed0bf776ecdbb786ec3db42ce996c2cbe92a793ee8004a91e7fb4921e6c6c879e5aef963
  | 6, 0 => 0x5474130d545cd50b51b16e51500162b64e47719d4e2ffb6d4d74c1dd4cd6c34a4b29f2c94a93dc0f4a751f1f499f19ae494068f649066a9f48cb8ba9487fd2d2473ecbde47275ab245ab9a48444e756c444645a1438ca306437d8b7f4149bbcb40a3b3863f11fd153e500dd23a331df5399ca66b393df5b33903f75c37bbfe18362be9a8358d480d34d03973327c7d04327939dc30901a4e2f9ed8a72e2278742dc3c7bc2d89c9652b1ef9ae28f2ca8b26afe35024a78eaa2329fa6321bc99d521232dd12100ebab1e85e77f1b5fb91f195f74301886e88916d8fd2114d52ea8124c7d47121598db1075c6b00afefb0505cb228a05304ddc0275ba3c01fcf090
  | 6, 1 => 0x99574d219852f4fe9816f0069744333995b9debb93c5bea8928b07269240af4b90b5a53b8e72be008cd8e3ec8c7e9ded8b7f2d768a37a29d8538e25f827b89de81357f02812471ca80e59141802e4f707f346c797efb4a5c7ebd74a67dce12c67d6f620e7d3563b77aca94007a1ea62279bff56a799e70867985f713794d838576ade485761bee367276daf270235e056e66862c6e62b62c6dca071d6cb46a0c6c6881536b5f37666b5a01f66b0b53716921a5eb6903742868c5b7706877815a682a3e606685bbcb653667d864c593d5648c8d7361c1332d61ad5ccc5f3e9b105ee01e1c5cfa4a595cb0fdbf5b9ff6d7595dcf5f58b4109958afb23056955d3e
  | 6, 2 => 0xda226944d8f32297d8b6a7a5d857ce59d7f91da1d7bf1f4ad61d013bd614e71ed5cb093bd5b63666d57c380fd210ff83d1191397d0da2292cf145b7cce690ef8cced4e8ecb14522fcabf3fc5cab9a254c99fd69fc7e567ccc7a5af52c737c97fc72d62cfc57e2f84c25a2d39c13e1e8cc0ca2c5ebefdb25ebe2129a2be1e0e9fb9baee22b70e598cb5810d73b4e69fc1b4d3ee5bb2b79cd3b0b46aecaeea3562ae1b9b5cad8e852dac092051aaff8a01aaf972f6aad4dba4a864e217a6e0c42ea6821376a648151fa5e25b97a4d17b18a3491945a323d1d6a2a16d65a0ffbe86a05639b79fbd8aa89f6683e59ed5c8239dbc80f79ad404d69a3a15e09a220ce5
  | 6, 3 => 0xff343c92fbf13dc3fb444b6efad67edcf908b37af77bc060f68c5e80f66afed4f62dadc8f5f3af71f3ab496ff34c98b7f34be566f3129a60f256cf10f2500e80f24d07b7f21735f1f1fa7d4df18ea2a4f0f73589f0bdfbf4ee9d9b13ee3f4a8eedc77011eca0c8ddebdda1e5eaf3f0ade902e773e8865fd0e7aeb8d4e72101e6e68852d7e6804f56e66ffdf4e5537acfe2e1ab1de23bf65cdff5a6efdff51e1cdf966d64df5c6f0ddea8d90cde4e3a7fdc2a383f
  | 7, 0 => 0xe335c3d3e054aec2cc9e836fc50133acc2be4c71938a29816a77781966c80b75653667d836487f0126460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80a006498050105324c018280192600c1400853006aa006498032500214c01aa0910a600d50400a3006aa004298000080100802804898860055048c930062a006498031500214c002c8010a601502140e300a89804018054480100c02804281c600d040085300a021262980540c9018c020a8019260104400c930068a004298005900324c02806480c60140214063002a9002018000000200405a260100601403240e300
  | 1 => 0x19242900000c13008000003014400000180e200001a205100000c5310800008498a4000034440200001920310000090038800002890040000410c92000000007080000c5200800000000000200244022000020042900000c93208000048082400002400620000208609000000a0388000060100400002140e200001024010000000000008004001c40000048c92000018a01100000000000000080192400001440a200
  | 2 => 0x10a62900001013248000064982400000400a200000040510000002038800004280440000000c4100001000110000091310800000910a400002148420000000030800009110080000091004000034085200001a24290000091300800006280c4000032402200001a02090000085018800006890040000200062000018205100000c1038800004298240000420c12000000403100000411008000064814400003240e200
  | 3 => 0x320400000018a20000000c0100000004088000000104400000010a20000000c9100000006088000000200400000001420000000021000000042080000c1018800006498a4000034006200001a20110000000100400006090040000414c92000018201100000c92008000062814400003140e200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1400682164480f1c080021a0410c042c10214244070c142030408080
  | 4, 1 => 0x3458f0a382820808102040811728585010a105032a20586284c902
  | 4, 2 => 0x1f3c74e15366829404084193018511
  | 5, 0 => 0x6089ab15885a2166c98b05e8972d58ad529509d3264a910a344890a0
  | 5, 1 => 0x88998c384897b18301fbe62f5e3144999a64cc4b3b74099b97089bb6
  | 5, 2 => 0x429913442597b762b10af629932f76c64b14d223c68a090ba04e57bc
  | 5, 3 => 0x4d0125044c67a662ae74d62998c9633014b62f413c940933762b17af
  | 5, 4 => 0x695d8be62beb2145417d505511486209131634d8d25cc68af44998c3
  | 5, 5 => 0x499636bd769ad6c9d2b34d710a6888152f54a18b3b7698d96e9ac31
  | 5, 6 => 0x42ddb2fc32305f42d26316c9982642998aa52a1d4372998b880c1335
  | 5, 7 => 0x92850a6628532fca098e468c612162998af4c5b1bb43890c962c532f
  | 5, 8 => 0xcc9134c4cc41647af253105218ac5ec413142bd0b162897ac6209143
  | 5, 9 => 0xa326d374d5533180c5321634d8ae63a18b8639d8a64cc52214cae702
  | 5, 10 => 0x4cd18b198d2b264d710c44cc57b17af10ca73aaa2562c6be97cc6922
  | 5, 11 => 0x6cbd0db5f6acb1
  | 6, 0 => 0xa68b953b1c136d67c7870e0c7722d88b7eed9b51264db116b62898d3
  | 6, 1 => 0xdd6333162c58eed9b936d67c58f645c3ae6e1b19ece8c79b1dacf8f0
  | 6, 2 => 0xa68937345b78a6d9c18eedac58a6dd4d12663b18d3d9c3b6e4cc5326
  | 6, 3 => 0xd94f8ef634f6eba74d8d34dc113163c58b1dac786d67c786d679b8b1
  | 6, 4 => 0xb1cd8f2d9d59d3ddca9eea7c766d67c77ec45b37224cc58a6448b826
  | 6, 5 => 0x459936d67c536ddecf8a2669b770ea999f063d18b144cd8f645c19ee
  | 6, 6 => 0xe3d116e4d4f5a663b9153629b66ca7d76f1a6c766e4cc76b3e2c5353
  | 6, 7 => 0x2662c58f0e1b5333e3b59b1
  | 7, 0 => 0x448912244891224489122
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 7 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 2 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 116 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 112 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 116 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 z4_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 482 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 480 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 482 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224)))) (range_split (range_split (range_split (range_split z5_240 z5_256) (range_split z5_272 z5_288)) (range_split (range_split z5_304 z5_320) (range_split z5_336 z5_352))) (range_split (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416)) (range_split (range_split z5_432 z5_448) (range_split z5_464 z5_480)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 267 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 256 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 267 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505050505050, 32, 36)] (by decide +kernel) (by decide +kernel) low_58

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 17), (11, 3), (4, 6), (4, 36), (5, 7), (5, 21), (5, 37), (15, 7), (8, 10), (8, 40), (11, 10), (12, 14), (12, 44), (15, 14), (16, 17), (16, 18), (25, 17), (49, 17), (50, 18), (27, 19), (51, 19), (20, 21), (20, 22), (20, 52), (29, 21), (31, 23), (24, 26), (24, 56), (27, 26), (28, 30), (28, 60), (31, 30), (32, 34), (32, 36), (32, 40), (33, 35), (33, 37), (50, 34), (43, 35), (51, 35), (45, 37), (47, 39), (41, 40), (43, 42), (45, 44), (47, 46), (48, 52), (48, 56), (49, 53), (50, 54), (50, 58), (51, 55), (61, 53), (63, 55), (57, 56), (59, 58), (61, 60), (63, 62)]
def r1sG : List Nat := [0, 1, 1, 11, 4, 4, 5, 5, 5, 15, 8, 8, 11, 12, 12, 15, 16, 16, 25, 49, 50, 27, 51, 20, 20, 20, 29, 31, 24, 24, 27, 28, 28, 31, 32, 32, 32, 33, 33, 50, 43, 51, 45, 47, 41, 43, 45, 47, 48, 48, 49, 50, 50, 51, 61, 63, 57, 59, 61, 63]
def r2sG : List Nat := [2, 3, 17, 3, 6, 36, 7, 21, 37, 7, 10, 40, 10, 14, 44, 14, 17, 18, 17, 17, 18, 19, 19, 21, 22, 52, 21, 23, 26, 56, 26, 30, 60, 30, 34, 36, 40, 35, 37, 34, 35, 35, 37, 39, 40, 42, 44, 46, 52, 56, 53, 54, 58, 55, 53, 55, 56, 58, 60, 62]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [69540872585730]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 2
  | 5 => 69
  | 6 => 1028
  | 7 => 1419
  | 8 => 340
  | 9 => 22
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdb65fd1fcf1536fe
  | 5, 0 => 0xe7f68fc6e067d8c0de709c6dde58af98d84c7da4cc6928a1cb9c29d2c0759431bf64bc4bbebbc47dbcc75452af4ce70eac749b1aa9d9b1f0a4a48c6399bd0b2a9532af4a901d87368f4176b68ef6110284d02b1781a8175280639b2d7ea37ca47a065373790e82fe6e0c62d36a0153b265ea5bd164032628625e85cc60ec1a1e584d23c4560dbfab54330968525bd462502713244f8cd8b24def43814da254604d758f634bfc5da349208c15480d52b347e6b21d45ed54be438effe83f2ac79b3db43ca137f4b8173697fb4234fe62fa34af332730c356fc2bcfef962a2a374c26430642210a0e911bc771ce124f6a360ffefa450f6f102307a070a500df2f26
  | 5, 1 => 0xf6874ecaf4e3c551f35fed3fee83ca36ea4c4408
  | 6, 0 => 0x108144271074006610567b970fe8ac180fb4d6910f789f180f4b40d70eaa05820e5ebe5b0e46ee300e2146200d9f1de60d369e9c0d1060240d04addb0cae0d710ca26fb50ca0e4b80c0b05f50bfbd12c0b98ae2c0b6f56da0b51386f0b48c7c60adca4410aca81b30aa9097d0a7f4ee20a7166e00a0cf71909d830e6098f555d094415fe09368fa008a8035c08811ef408707bd2086bd96e086ba10a07ad34b20711348a06f786ca06f34a7b061ec7a90609ac0305ada71c04ab5bb504881040042dd47203ddfe9703ba28a403ad47d9037b456a0206798801d6e9fb0138061f012213f20115a16a00b7d234006e230e0053af17004aa3d6003609f00020eac5
  | 6, 1 => 0x20d921aa20d3e93f202215df2009ce721ff1e3f51f826fa01f3760bb1e8d52c71e6d9eed1e3cd9241cd7e7c41cbb58501c9509321bb9f6c01b986fcd1b843a7a1b663ed11b1503341aeac3831a660f961a5d94531a412a7a1a2acb851a23d4d419504bf51941214118e3578118ddf42c18a99743189b04501880fc83185ae160185a002b18319dc417bba1e4175f472d1734d7dd16cfab5216457cff15add1681557aae514f2abdd14d6b3bc14ccd3a014292831142062d613f75f5e13e5e7c313b78cdb13a5200f134c4c5a133da8ad132d9aa013117ea012faf3b412a3b214128da6e9123931b2121b4f20120aa43d1118987510fd06f810adba6210a0dc67
  | 6, 2 => 0x30dfecad30b4535e30afa3e6309df46930688ded2fe298e42fbd585e2f4c27a32f4a8dc22f3f92682f14e61c2ec6005e2eb429682e0215962dec53ec2d2004452cc73b102c67bcc32c340db32c1fb7682c1e72ca2bf9abf82be577162b5405102b4fd7bb2b49dca02ab3b9702a639d3729cbf41a298d03a4298abd74295bc1bf293c0c3328a847bc28a4832f27f568892785f4342709077926add5422659a406261e5ff5260ebbeb25d3a102259033c32575dc732548056b2537e208252509e92500fdf2249c71b6249b79c9243341ba2424736b23a9c7802393bedf2369c365232b06902324078f22fddaa1222cc2b921e0b40d219e3f7121897f1020ea8b73
  | 6, 3 => 0x40599f6a3fb9c1a73f25fd303f082ffe3ef9bce03e565bb53dd719173d7319cb3d5cbad63d0c34c43cc0b8bf3cbd16513c9188d93c8cc1713c58a0dc3c56e9033c5184be3c46c9e63c07c4dd3be649133bd55c8d3bd2c6a83b73fcfe3b4c13913aeb25d03ae54e813abc37383a9af20438f62a6038e746f3388368c4385b5133385aed21379a7acf37471223373976af3738129b36fdfc9536e6240436e29dfc36c7714036456fbb361af4cf35bd9f7035b422c03575d34f3541caf7352b559b348add3633fcc48d33f32dfa33d1d7f933bf6f82336d23c7335789a4331bed9932eafe2c32dec13332575ea3322895b23209c3cc319b56113188a829312e308e
  | 6, 4 => 0x53e11d725306af2e5302a98252ca54cb52ba3168525f33d451cf084c5153d3da513f3af9511c4bed5108d17e50d3973b4ed25b374ec477954e838fd64e7dc5fb4e4ba9544dff04c14debbefa4cc9953f4c95892d4c3f4afd4c2bdac54c02f4b54be8fc334bcd3e7f4b87a4134b76c6d44ae809124ac5524f4a85b65f4a135e964a10af5b49c80e964968147649504f46490ddc7248b44d2f47e6b21d47795aad4688cade466cddad4655c1c8464349f845fd10c745f1d2d145db73dc459c0cd845187c364516ee5f44fc3573448e9c83448b2b1b44753e7a446b8bc2439b7ac9436677f742919bae4274c4fd41900915414e207e412caaf4406db58d405e71b5
  | 6, 5 => 0x6520151a64b66822649ace456468ee9a6468804963f6288063cec203639cdc1c6376820263515b986350b78e634c384b632fd21562e79575629e7c6560a1bfe56061810c5ff2e5bd5fc518a85ee93e705ec234615e6c35345e13bb055e04f39f5dbb58da5cf7169a5ce28af75cd5b01b5cc42f7e5c63344a5c26cb9e5bc1fb7b5b8e1bb45b8800b45b77bcbf5b7701195b5635325b3fd63d5ad414f15abdb5fc5abc58c35ab50d465aaf90b25aacf5305a786bc55963a6a55946330e5925e9c158afb4c0584db3b1582ea793580dbe8957f2e9d657151ed657082dc75691ddff56882d2e55dbfd1f55be171055970e1f54ef863654c7492e54bd1de654920d2d
  | 6, 6 => 0x736a3f7e72ef6dca72d1249171fae4ea71b5bde57161eee17144ccb570dec194704713e470311ce36fef62296fca799d6fc899086fc1a88e6fbec51a6e89a2ed6e25bf036e22fb586e03c0bc6e009d806dcfec3c6d95014c6ca0588f6c704c846c6027c56c3a40cc6c20aa096b963da06b5825316b331ff66b2822246b130f8a6b11a1c96a66df8e6a57515a6a3f65b16a1490fb6a0d4c996a07b0256a0153b269ff278669d154e669bd2004698e55f2691a935468a8490668938c71688bbc69686fcfa068307b1f67ff094d679cbe18676b512f675ddeb767336aad66f29f0966d6835b66bf861a66b14a6c65eb4b6e65c9cd8465bc40d0655d9d2265513845
  | 6, 7 => 0x8665b59d8659607f8648e30f859817ee8581b8f9856b869a8476c50d8444869b8443793784258cd8841ab2b183f012a683df6ea083dcbe7c83ac7e678267cea081d6d3ab81817d57817f4afb80bc00a480a7c6db7ff33fb47ff330df7f39b0ef7f1673287f03492d7ee1b5137ecd52bf7ec759267e5dc07f7e455e7b7e3e3ae37dcaccc77db6fcdb7cc241187c8d09807c84406a7c686d067c5e56c77bd9e4147bd61e6a7bd3ba4d7bb9e1087b933dfe79dabe1879cf110c78fa52ae78a44247788d8c107862a50a77efbb207763d5ab77274cc175c71a8875531823754036e0752def6274d433ae748cfa437418dbf97408aa8a73f29dbd73a1cf317382772d
  | 6, 8 => 0x9534255694f5f19a94d893f894bddfc394af00809464905b92d616dd92a9604392a4c2c1920ed1ea920d2f59920b0d6391754d699174222991617a9290ca7f908fd91ed38fd8dc358fc335a98f4176b68f38f5ce8f3516578f16af958f01c5668efce0a28ee07a6c8eac17d98e8f081c8dc68c828db02d8d8d818df18ce438a08c88f5dc8c5be1158c46b2778c436b1e8bfce7b68be043108bd405138b762d098b75c0ff8b4b9a2b8b396a198af21be18ad7595b8aa13e2d8a0383b389f5a01189ea70d589c682ed89aa85c289912bea896537288944c8998906319288f29b15889a8a2188753f6b8874d7d5882e9b238825b57d87d1b6a28706aa2e86ef59c1
  | 6, 9 => 0xa4c0e7d1a46b4488a3e292d5a367faeca34c9d5ea30fc94ba3098db9a2f96a56a28e1110a1e93576a151b6bda13545c79fdb38749f8ae0a09e3d84259e3c3eec9e2dbe589d2c0dc79d07088c9cdd57e49cdc76af9cd4c21b9c769c849c422da39c3e18689bfbf9569beb63f39bbdaff39b927b159b8402429b6f6d719b6dd9ec9b3464769b0a77089a5297849a28ef4599de58a399bd0b2a99ad771899a3c1fd99a36235999dbf57998f8834997335e498db010d98b9959b98955eea9891eb5198845ce19881f68d97ca9a6f96e4ac1196e3c84d96875dae968282e69657a52e961c5fde961505e596053d6d95beb3f695b07dad95afcfdd958ee02b957f7d7c
  | 6, 10 => 0xb6f0835ab65b39aeb620d078b5defd8cb59cd610b5966e61b591dd9fb52a7e47b4bb2c37b4259dc7b3d7fc43b34ec3e4b346a801b306b198b2dc6c1bb2d7f537b2a00218b2848c1ab2813036b27fcfc3b27b8611b1a27ac9b162b54ab0819fd5b07759e6b05b1b5daf9016f7aeecfec6aebb92ebae57b51aae55f10fae4cf411ae42fa21ae2a51dbae14d144ad9ea9e0ad99517cad26f9b3ac614bdbac31dcdaabe61769abd477afabb0a0f8aa6e5e96a9ecba0aa98398f3a9820978a8e119c7a7a9eed5a78e6534a7115df1a6e3ee4aa6d18e8ca6aa4a46a6755bdaa6312a79a5f22df3a5b3e515a588de9ea5363430a52fcc88a524353ba4e0dc78a4c80469
  | 6, 11 => 0xc4dc0fe5c4cdd8c2c4acc54ec4651f01c411d2c4c3cf519bc3b8bc8fc3a5fa49c387b24cc2d47b63c2a4d4e0c25e6102c24941d7c1fa7d18c191805dc16f5c4dc0fbef27c0c9406ac0b4c29fc09477dbc076268dc06e26c4c0456a9abfe822e5bf9f8a05bf6d9c54befce039bec685c2bebf4b2fbeb0ee8cbe9bbedabe854de7be1753b4bddd42aabdc89dd1bda8ce86bcdf2d5fbcca9367bc6ed483bbcbcd07bb9bf0b8bb975e1fbb85995bbb50dab7bb018637bac757ecba8810aeba7e9e9fba64b26eba4015f4ba369944ba346190ba170c41ba141e7cb9c4417bb98347cab91acc5db91a75eeb8f0a347b841e606b8326eb4b7ccd644b790eb67b7262f7c
  | 6, 12 => 0xd26b0923d23661d2d1b3ac68d18e0737d14c0bc3d11a300dd114979bd0fb3992d0d25c94d078acc0d04fb503d044f370d00f96a9cfa54707cf4bcb17cf42fb07cf05db60cea0182cce9325dfce849769ce3732a6ce123fa0cd70dbcbcd601f3dcd38baf7cd215fc2cd1f1f5dccbfbd9ccc88d2cdcc4a4c6acc3e2065cc1b0ff5cc12f33bcba49ca0cb5ee6b2cad66a26ca9daa19ca6a5320ca535851ca4fe4b3ca420111ca1e5b65ca05d7a1c99ef486c9694876c93cd8fec9398b9cc9111307c8f7b4fec8ccc4fec82e19a3c77120e8c743236cc6f3f95ec6df2028c672330fc65cfc78c62d2db9c60655a9c5fd5e6bc536acf6c52c5fdac5218dcbc4f47958
  | 6, 13 => 0xdecd531fde9f4633de3fee15dde36ecbddaea2dfdda19bbddd8e95e3dd85e749dcf66c7cdcd02a35dcb712f4dc8dbba2dc066d26dc02a0d6dbba730adb5aaafedb50e494db42a224db2b5be1db145483dae0771bdace871fdaac6b09da6e1f52da19d691d92d2bf3d8c3f120d8b7fcefd8752833d86dd411d8533997d83f9346d80d9f2bd79ebb6bd7852006d761494fd727003cd70ba530d6f81dd1d6d3beaed6a4fc4fd6913e89d6519e6dd61c7646d5ace93ed58eb930d57a701ad4e7cc2ed4bc54ffd4856199d483bf89d41bf76ad41167c0d3f408ccd3db6814d37e4266d36fd207d340ef87d33bd744d32dd03bd3225edfd2f6bc70d2f4e650d2bb7872
  | 6, 14 => 0xefb5967aef365c14ee894bbfee099eebedfe663fedcf18f4edcb9018ed786e66ed6b46b5ecb4ec0fec75bf5bec6603bfec534a6fec1967eeec0dca4fec0790f8ebda0c86ebb20972eb8d6cf8eb6d6717eaddda93e9e2faebe95976dde8ffbe0ae8eaf6cde8d497d8e8c56f10e881fb18e8789f04e81f06c2e80808dae7ee3300e7d32e12e74c990fe707d935e6f309bde6c4c8c8e6018f83e5ce1919e5352a88e4e96eb7e495cde6e47f20c0e45921bde4474ac7e3eb8413e36347ffe2bed833e29890bfe262014ae23dcf5ee2377910e21a3b07e1ce3c1de1b48657e127b622e11d910ae0d11344e0ccf4c2e0a44614e05ebb7bdfb5fbb3df88a49adf45ac71
  | 6, 15 => 0xfefe1ec5fea1eba1fe96ee08fe93793efe7f4015fe4d1684fe24963ffde7e9f9fd9c48a2fd6632a1fcc34916fc7ef4bafbeca1d7fba9c345fb4e554cfb2c7a28fb0f9e05faee7e76fab73a6bfab70f77fa861961fa55e754fa44e2a2fa210620f94acfaef8f6479cf8e94301f87065f3f7b91b0ef77eae92f764d0a8f7576d90f7560a7bf6e4d8eaf64991f0f63c8f65f61688daf5e46565f5851674f552f3d7f4dd4514f4c82c48f4b39367f4998b8ef4426c57f436058cf42c5ba6f421cbc3f41cec82f3e97d14f30c1971f30843bff2839d4ef22c1ba1f2286e64f1f85bc0f1689cc1f122cf13f1165b61f10aaff9f0de5a86f018b816f018b424efca198e
  | 6, 16 => 0xffcc9fc1ffc21017ff7d737eff7b3cef
  | 7, 0 => 0x97e4be1097a53e00953c41209426d5e09193e1a08c04d1d08438de30814753608028ac807e00e0a07df892f0740f164073325e006d1977a06c2272c065bc51e065b88aa064820340644efc8061ec7a905eabb9705ad8c830581b0c605810d2f0573298d056f9218056af0ba0567fa510560aa720558271f0527ddff050cdc2204ec2fca04de96e804d7a42704715e16046f3483042e037c041c8a42040897420400d1a603c8775403bac9c503ad58cf03ac249f0361e5ad034befb9034aa84a0335143e02db817802c7e1c6026929af0265ec620263fddc021a30de01fd268701e1719001dd076b01be086c01bcd516013b4c3e00f889f500bcc8890059d3fb
  | 7, 1 => 0x15214b79151b48d314eee25d1429475b1412e86613c8185b136868e91289117b1255565b123727b51229b7271204e72a11928f611182c6e91149f222112e0729110c69a71100bba210c7913810737b161068fb731055396f1042fee70ffeba3f0fb19ba80fa1b6220f8e1c700f83d7b30f5e8c8c0f3f43df0f27162b0f117fea0ef455fe0eef519d0eec34c30edabba70ed51c0e0eb3ce750ea2d5250e0866650dfa82c30db9ad4e0d4b6ee40d47c3920d152e4a0d0b05da0cf2d6e50cdf040e0cd9171b0c5be1980c0f63d20bd79f820b66943c0b4b37440accc2510ab1ebd10a9cd3050a61674a0a5e03e80a51d1c70a5133e10a2632930a01adfb097f4255
  | 7, 2 => 0x20cb0c8a20b14afe2054612c204cfb9c201f91b42014b88420067cd61facd7a31f90ec081f904b671f8c66fe1f7a48501f7674491f601c511eb85a291e56cbc31e52b2131df000af1de93ccb1d828b091d7fe65b1d66bef21d64beba1d1a31a91d0d8e921d05ad701cf4c6611cf266f11ca1fc5c1c933acc1c711fd81c59b8491c3914211c0377111b96e8611b77905d1b086a1c1ac426e21a8c40601a812e9f1a76b50e1a4ae68b1a1c7a6d1a1c165b1a0a201f19d3606619b9c868196939d2195e4838191c8807190d698218f4e10a18a9974318889a7a18828941185ae16017ebe64817803e9d175df26a15c5698315613a26154ef37815303b88152d86e3
  | 7, 3 => 0x2b0af04f2aff1c0f2ad714aa2aca669f2abf74ef2a876afa2a71ab6e2a71985b2a6a88422a5f79ad2a4db51f2a36f87f2a24bd8729ebfa5729ebd86a29e31ab929d53e9629ba8e80297400f82916daf828d0eb4928ab869328a4832f2841347c281e7a9427ded55727c8333027bcdd6727872db92773e4862752012b2714abfd27018cbd26e2372a26dbc0be269d0485267759e52669301d25f58af92597e26925258aa024fce11724dae08e24927c1123e95a462394185322eebb1f22e36ade2284b33322696ae822670883221f408b21f5914321cd4f7721c06e8b21a80e762161cccc214e16c2214525f5213b8299210f796620ea4c2120e5768320d6bd84
  | 7, 4 => 0x367e8cd636595b00364c80133601f30235da284a35bd9f7035b7831a355a85df353ffe893532e67c35017f8434d3ac5d34c3851934b3dda73491b997348f27bb348ee9a3347b5aa234310db2340e40b133bf6f8233bc2613339627103384501a337098c0332ff082331102a832f1e17832c68dc532c6243132b0148932ac8e81328aacd0324f8518322a4df63228d06731f3ad7630c97941309c69a1308f3f3f308a8d7e3044b910301c9a442fedd83d2ee0625e2ec8fcf32e90327d2e56b2672e4aff5f2e36b4d12e19d2062e0215962d48cd4d2cfd4cb22cc6b4a22ca054372bd487d02bb7e6892bac739c2b7e36a02b6d142c2b641f9a2b3d17b42b117880
  | 7, 5 => 0x43ce55d043a46cb7436960f9435959b443546aa643473b06433fa33f4326826742e4851042cb6874425bc251423d725a4227136541efbc8b41eec1fc41c7939f4183cd8d417ae7e740c01d59409f8ab4406eef12403843f43fbcee743faaa6243f96f1e83f4a96ab3ee60e733e4848ff3e3b7bf63dd5f1363dcbf7773dc651123db3cd263cb7623b3c46c9e63c026b2a3bdd30063bb88a8e3bb2c4ae3b6fd6b23b6c748c3b1437703aefec363a9cdd1a3a8e31643a498e2539f7320a39f5ae2a39991f0b39639f4c395f96ae3946f04e392d42bf38df448338d2815e389b03763889bf7237ec5dff377c24393765c54437495683371fff3136f03f6536cc8187
  | 7, 6 => 0x4d97cfe44d7df7ce4d677ab94d121f5c4d0e53624cfc97b04cd4e6414cd2cb034cc021bd4cacc4fc4c7917654c585a194c36b62c4c25cfc94c1a16784c077a304bef9b8c4bed02054bd03a0b4bce85a34b5abdb94b5a26174b4abf9a4ae934054ad796b84ac954934ac8aedb4a7715c14a15e6ad49ffafd249cba35549b0469e49a0cb7149693c0a4941ca84492c7a694887d501487273a64828eedb480d16eb47989971479808d7478a6e5d475175c6472fea27471022a146f8474e46f78d6b46d6c05b46a527254697f60b464a487a4627e0b845b5059c459be4e14591ff1b44f0fb4f44d0438444ce231c448e9c8344753e7a445623174421a80f43db2003
  | 7, 7 => 0x5a79a54a5a656b815a4eb54a5a1eb2ec59f313b859b750da59a0f1e5590370c558d5755358ab8d105737fc865732b2ed5718f8f75710d06856c28bb956882d2e5679d0435629f485561e2c6955ad9b26559f23945597600d5593c3105543a067550243ad54ac50805454445d53a281e9538c22f4538b28a75375f2bd534bec19533c8eaa5302a98252def36352bc8da352b23514524b30b652475807520ec80551cef2d351ccfdab51bee0f35199ffc250fc017750b9f53e5073a025506f7319503e3f22503561ab5027123950039fe05002eb154fb442e04f7192484f5a6fd74ee8180e4ed4afe64ebdb7684ebaf2674e2ff7f04e1aa7d54e1774d94db9c2c5
  | 7, 8 => 0x6842313067cfd9676796f16a67851a7467833bf86773c1ad6772202d676ea31767287a97662141df65f6238265f614bb65af630c659de7b6659486556555e603652e1b4b651e778564e38e3a63d803d46319f45762d8cb5d62b0a607628562b1627d29de6245d4796241b5f761f0d00c61d10b266158bd6760f2734e6098d66d60140768600783885f7fb7645f3975ba5f1d34eb5ee0352e5ed1d7c75eb51e705e88f3ec5e3900465e2b0c335e1eb9435e161a3b5dcc475b5dbb58da5d93c7dc5d763cfa5d1850095cb2738c5c64fbb55c5b53905c4e9cc05c1281dd5bf2a3ec5bdc44f75bdb091e5bc7cc085bb9c0fe5b212d615abb7be85a8e3dc25a8a7831
  | 7, 9 => 0x7603a2dd75c406ed753745407450cb7a7440dbf173b59d93736c3eab733676a37322a3cc72d87a3472d0c432729b2e077255cf7c723af4ec7228d63e71faf0d171ece1b871c71b6c71afb552719412567161eee171541dde713d5d8970e8ab967084376f7045b5c46fe4a1f76fe1c87b6fc727d96fc2e2136fb38f086f508a4a6e8d7ace6e89a2ed6e83e6036e28915f6deaba066dea05066dcfec3c6dc790936dc5812b6d6197ab6cefd97f6cc810516c5be4026c55ce416c0241676bb6c94b6bab9a0f6b331ff66afb3f026ad542766ac4e77d6ac0678d6a8a1f796a5f38936a4e0fc469efc45d69d71676699d8126698f8f776930df5d68950cfd686734ab
  | 7, 10 => 0x80e3c6c680c6784c80c394d880b0a384803b486080228c8a800599bc7f5109407f348d087f0835e17ef423fe7eeda02d7eed37017ed849657e9f37be7e9e811e7e79a07d7e54dba47de629e77da6eaa77d77b8657d6f894a7d6e9ad67d3455687cfc430d7cd8a32e7c85f1297c355bb07c34289a7c2e85b57bb3936c7bac4d1a7b9e74417b64eb377b5ee8917a9eb29b7a6b9abe7a2c5ad279e9aa4579cc443a79c81d30795752d2794b28bf793d554f7913fea578ebe05e78db4aa878d8d13c78cd0efa789e7b0c78213713781e3110780e15a177e54d0f77d62f1f77c666a7779b7d20776a2b5377540ede7739752877274cc176c5f4a176b71ad476b692d3
  | 7, 11 => 0x8ca1dd548c9fdcc18c9621f18bf682a68be58ad68bc03b8d8b90331e8b16173c8af91e358addff2e8abc62618aaa1a038a6689f98a278efe89dd480289c7447a89008caf88b4281888aee932888b0dc68820d24187f2185f87ba31dd8778745f874a584a874394018738119c8719737286c6514286b551a7869ca76286767c02865f7def862d03eb85c3ded685b1d8b385721f6a8507931584ffc7a184f3169584b4191c847305c0841ff6a483ff89a683ee054e838cae8a8369a809834c2324833e3f8283079e2782c9e5be82b0af5c828ebe0682578df58232e66481cc6ff281c08e9b819b4b08819ab9cc818e7667816d22cc816cf5d78147aab0814109e7
  | 7, 12 => 0x98f5fe4c98f22a209854e576979e7853976c89139752bd699723cc6896e3c84d96d72ef99664d7309663bef395feb81b954a07bc95111d31950fa57494e8795694d7aff3949a11839476218d94726a8694502a659445b554940012bd93a98caf938673f493726da5936eab479340ec70933aba079314969e93141c2b92dc81ee92415073923619c0922628d291f26bdb91f2424191c3067b914d955990cd0e6890ae280090a1dfe690543d38903bd0379007e3a18fd91ed38fcffd1f8fa6d0d78f69047f8f4ddcde8f0596a88ef342fb8ef1cae28eef9f218ee822ed8ed3aa658e8f081c8e6302838e61529c8e4b49138db72a9c8d95a0e98d81b37d8d0b17a9
  | 7, 13 => 0xa26f432ea22c4fd4a21811dba1d72d82a1d18e73a1b636a0a1a59527a19be971a1989d84a168d47aa13bd84ba11a685fa115b150a10849b1a0f982e0a0ed920da0eca533a07e876ea01fd2f5a0195ee59fbed9729fa3366c9f7f2c7f9f2750fc9ecc25ab9ea8900c9e6f30de9e59e0c39e2ffdbd9e2dbe589e04ec509debb0569de788fa9d4e037f9d3df8079d185a189d14bd429d07088c9ce83a339ccba03e9c926e6c9c27b13a9c224ca49c1d89cc9c0635639bea9eb89bd8f2ff9bbb16a49b722fdb9b6f6d719afff91c9ace43989ab4ea379a9d4eb79a4a5fb19a44d5079a35e3a59a2a447c9a030f4099ba47d099b2b20c995d02aa991a12f19905d4b7
  | 7, 14 => 0xaf4ebf52af4c9889af3e8548af2bc6ccaedbeef0ae8e3c58ae45eeb5ae448bcfae08364caddc392fada61f2ead818e10ad7136f2ad4fc582ad0bd023acdda434ac614bdbac5efcdbac5d7629ac0816faabf4e648abe61769abdbb680ab840341ab0dea2baabd1be4aab8de38aa78017daa6a444daa6547cdaa61b361aa0163e3a989a13fa927f774a91c9a54a89c906ba862e3a3a8359e37a82101fba81ce379a7e1d616a7df1306a7aeaa32a7752a14a74ac3dca73369e3a721479da702d24ba6e1f0eda6d18e8ca6c7661ca5ef34eaa5cf2e4da5a24703a54b1580a4f18a74a477f477a411ee8ba3e292d5a3dff36ca3acb0dfa2a0d34ba28a69a4a2785d63
  | 7, 15 => 0xba11dfdbba0bd188b9e14439b9cec865b954389eb8b38436b88af7c5b87a7005b8110090b80f1255b80431b8b802dc33b7dd9f80b7d3b0e4b7acd4f3b790846ab75ab982b72f4b60b72bfc32b6c85317b66e4141b6468ad3b63f02efb6376ec3b6355c70b6187b80b556e661b541d441b533f09fb52bb7ccb52b8dd9b4c0b458b4b93610b4a387b6b49f5dfab47bed3ab464d06fb459f134b4188cf2b4122ae2b3d8daafb3d8769db3c5e788b3aebd22b38787d5b35f22cfb3510a55b32c9660b2f9adb5b2a00218b28e60ebb244fabcb1fc1652b1fc1499b1eb51cbb1a60c98b139df26b1350c96b0544a6cb0458977b00f4313afbef052af81c9c5af4f6175
  | 7, 16 => 0xc62a8d91c6033fdbc5f87b2fc590e812c50fba8ac4cdd8c2c47ed87dc431d6abc42a97ccc3fef898c3e97801c38aa067c3559500c2680f2cc240546fc23643aac21fe4b5c1fd94bec1c5ae3cc1c0d374c1438dfbc108c354c104a4d2c0df4715c0966b8bc0210169bfebd318bfbad280bf8fc338bf7262babf471083bf449ec5bf1f539ebed6f643be42b3c3be1a2a96bdd94bcdbdbafbd6bd7b9c44bd40c60fbd266794bcd077d4bccbccecbca2e28ebc9fcb20bc3e1591bbe6e79bbbdea910bba2f3c3bb9f5d81bb9722d4bb8894a4bb688f1abb0bfe56bb047345bb018637baa1d6c5ba9df7f9ba958e8eba77465cba606b29ba2cb096ba2a892dba11faf3
  | 7, 17 => 0xd21a4668d203e773d1e84d7ad18042d5d176bfb4d1563e9cd10deb0cd0dc1e2fd0b92cb0d0a665b9d0170cb9cfe7880ecf8c86c5cf73c5f6cf6baa89cf38f447cf200b65ceef731ace8a9911ce846d20ce8368cace4e19d9ce47de47ce4058d3ce37bae4ce137925ce0a5812cdebb28ecd4c91c8cd3b7bfbcd3abb51cd2585cccd197cd1ccc52a17ccada8e1cc6f492ecc2a050dcbc145bdcb9f0c58cb275507cae7349fca938aceca5f00a4ca523962ca011952c9c932d0c994fe55c976101fc90c165fc8c9026fc88bdcdec82d62a6c816b9b0c81312a9c7807e31c775e74ec7482359c72fa268c722d832c7052d8fc6967e60c665928ec6552034c64c00a3
  | 7, 18 => 0xdcb0e478dca985b1dc8c6496dc733d9ddc5c95d7dc46d9ccdc054a56daa4db9ada803c01da61dd2cda3fbdddda3011aada2b4f54da1a3f7eda19b2b5d9fa4268d984ba31d97735a8d94804e8d926fbd0d8f3c676d8df48fdd8dd9440d8d7a20ad8b20ce6d8ada960d86b3c77d823951fd801ed6ad7e28531d7a8fe9fd7a58e9fd799fff3d7899138d7702d68d73f0427d734ab98d72b6c0ed72ad921d6fbf4abd69eb6ddd62c5f14d5f72ec6d5f60309d5e245bed58aa3e7d546cc03d5443201d534da56d4f171c4d4d4743ad4cd42abd459f4a4d43ec294d4138bfad3f50a7ad3ebfa71d3cbe778d3627602d3598fafd33cbd10d2f50777d28e4c17d23889eb
  | 7, 19 => 0xe6d5aeade68f2b45e678ec1be649397ae60d4725e5bcef2de574e9d2e550134be54ede62e51820dde50bc1f0e4c24696e4966ad9e48f5f95e486cdb1e4844c2be458c67ce414a759e3ade435e3a24f90e398d376e3682315e301e49ee2e8daabe2d1c9bae2c8a1c0e2b0f429e283c095e2808961e27b5cc0e278fb6ee27552aee26d9beee24ebddfe2385eeae22ed3e8e1e99779e1b9431ae1739e37e16485f3e12ddecce0db269ee0addcd6e0861705e07f22d5e05da8a7e00a998bdfa83d6ddf739b43df63ee55df38302cdf138139dead5b91dea08b8ade8d1472de3eec65ddf77be3ddadcb11dd6aec7fdd5c2e0fdd0fb9f8dd09945fdd076004dcb45465
  | 7, 20 => 0xf100029ef0bfb9bef0ba83bff05897d3f040433defea5e8cefe6400aef7db586ef702739ef57b8faef502352ef0000a9eef7c7d6ee8ca3acee7e9e40ee6efb64ee6b6e04ee2bf35aee2ae944ee10cbb9ee091011edb8917beda65fbaed2d3eceecc8972becc5cb2aecc25631ecbae705ec99ef6dec87d0bfec65e546ec1d97a3ec0790f8eb5983d4eb4ba032eaddda93eadc87a5ead3dda5eace13c6eabefb5eea6a2fdcea4e9f6fea181b8bea0ad032ea04d650e9f1eafae9ed1c0de9a0ee09e97f9331e965f498e94bd022e935373ae89fb0f7e8764198e8538ae5e7deeac6e7bd6f55e77fcae3e76c92fde71c5ce2e71705cde715a04de7079fc2e6f44342
  | 7, 21 => 0xfd74b260fd676c26fcb0afc1fca924f9fc398a20fc019be2fbc33c2ffb8f4419fb6b81eefb555d47fb26bad0fab0dfb1fa5d4e62f9c2e7f7f8f50a85f8ec2452f8eb63a8f8dbc959f8961f61f86d377cf81ff185f7dd5dcff7c43d1bf7813a1af768559bf75b3d8ef75143c9f75095bbf6f4507cf697dcf6f65218f3f643ef68f61cbe91f60c94a5f58ada42f5471d38f545a6acf4e8dec8f4d2a7daf4cc96aaf4b303e2f4a1f9dcf477dc2af467878cf436058cf421cbc3f41c0488f40b158cf3dfa310f3de0afdf3b54d48f3a1c7bcf38d6f6cf37209e4f36d449cf2b77ab3f2a6c099f26c7b8af2389474f1e56bfbf1b0839df19788fcf17420e8f136cbbd
  | 7, 22 => 0xffff0634fffec726ffc21017ffbea528ff5a47f8ff4a5af6ff0a3806fef8a7f1fe7e7e7afe6c20c9fe58fe07
  | 8, 0 => 0x30bf5dbd30b17a1b30a94148301ce7762ff1212a2b384c952aa9504828a5bcb427ded557273fec7027018cbd2595651924c639ab241a19e722f2b39022805bc71f601c511b9b06e31b96e8611b28af1a1a3039c419959b0d196939d218ed5c08189246be186b8f5c16c885cc161ad83315303b88147387c8131d3b5412d88d1712a155e4108d2ef0108a262d106602d20ff3ab090f52f7e70eec34c30eb2ba8a0dbed9ef0db3a33c0d4c5b2b0c11c00d0ae68dfb0a5133e109dedc1809c8d28f08cb2a3507a3890607852a5a06940e5505c078cc05a02dba0544cdf6041be4ce03e572760320d5bf02f5fddb02c7e1c60296fcee01dd076b01737d8800851c91
  | 8, 1 => 0x6091d258604bbc7e603fd0126013f4556001d5a75ebd6c475e4f53365e471a635d6720f55c5597f65bcd8fcd5a910ab55975055f58871ddb57c46348563d6c9d55fdc57d55e7a0d655a8d8d054552b8653fc1e2653e9ff78537f76e652b23514526f455b51a2f1b55111b38450d632f750c1bb7d4f01e97c4cfebf194b8b4c2a499102a1492e513d48be36e948a30f4845c5716344333198417604ab409f8ab4408d44063f1911403d9cd9ed3d88f5423d7b1e3a3d4337b83cc117773c5cd0913c05e1c63aefec363ac228413a9cdd1a3889bf7238495668381d549c375c328c36fa74a8368987d235db239335a8333935895b0434d1c21a34bd92e332c96d1e
  | 8, 2 => 0x8ea1b5b78e3118c78d8425078d452c7b8d29a28188c8f86088c3fb858856a097881c49d687a34c43878ced4e861b4d85861a5c8185cf5b4385a3bc0f857f37778513d73f84fccbd1824f20f681a2fbbd816c4ed88168451380d5b09b801c3ae380067e947ed5e67c7ec979357d57e2b57c3a52057b7c8fb07a98c0657a076bf279fc07f678e4f5a276b73a4776374ac7752fd48173f742fa73eac0f871cfa26f70227bd66fb38f086ea16f056d2e0d196cb455396bf5ec266bf2d3266be3cd786afb3f026ad542766a314b0769a97cd66986998d690b818467e36ec2679b211f67851a7463e033f763e020e463ce02366271ccbe618ad0a1611f665760f5b642
  | 8, 3 => 0xc08ae272c088584ac026c9e4bfb0bb14bed6e330bec4c482bebd2cbbbe620e8cbd880469bd015709bc41653bbbec788eba11faf3b9a45e1db981579cb800f691b0b06ff8b0316723ae08364cadcd0e94ad7136f2acd99b96aa46866fa8aceb64a6ea9da8a5ef21d7a5dd0329a429100fa3bebdf8a304b735a1f4e361a184c90da0bdc985a07a6a939e60f45a9deb9d439ddb52d89dd97e959cee05e09c26fc249bca85189b8406529b0e75849b0132a199d4553f99661cd898fd6fd798a7fe43988b180e97eea95497941ecf96f519d99660873495feb81b95c87007959b5dd294dbd1b4938081be93080b4c9150519690dec3a290943691906c6bd9903af60b
  | 8, 4 => 0xf3c7c4c5f39ec08ff2437e1df1419069f0715766f029aa86ee9a4055ee18b783edb87e68eda65fbaec663512ec4713e2eb6b0ca8eb5f51f7eb406b8feace13c6e95ac8b5e9430aa7e892c0b4e6527f1ce5856fa9e5685c65e5563db7e50d18f3e3bfbaace3a3bb46e34d62e3e3412cc1e27df1c3e1c02f6ee173acfee1120fd1e069de67e03fa7b4db4ac3addafd40e0dab6ff36da067d68d7455584d5f72ec6d58f793dd4034cd6d3f12e28d35f5289d2b37aa2d271ba71d23eabb7d205b6aad118e234cddc3d11cdc8ba32cb5da1a9cad7f953ca65a18ac9ad816cc9983151c92fe007c87c4895c82a4e78c6579413c2d474bfc2621cf6c2157f87c169a7a0
  | 8, 5 => 0xfffdfc59ff7d1322ff0a3806feceb7ccfd76da79fcbe9363fc2e2d00fb1f7172fab21684f9d0f0ddf8ec2452f87f3071f879cc89f8037aa5f6b22f67f6b00b97f63e7977f5b49804f4ed8e48f46969da
  | 9, 0 => 0xf61649e1ee12c54dc708d5a6c43bc065bc1d1430b40748eeb158ad0fb03b1c5fa42346308302b3d64e31041e46d957713e51fe3b3ddfa6723ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d0efe0b3a
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaa0000ffff0000fffffffffff000000000fff0fff0fff0fff0ffff000000000000fff0fff000000000eeeecccceeeeccccaa00aa00aa00aa00
  | 0, 1 => 0xffffffff00000000aaaa5555aaaa5555ff00ff00ff00ff0055555555555555550000ffffffff0000ff00ff0000ff00fff0f0f0f0f0f0f0f0cccccccccccccccc
  | 0, 2 => 0xffff0000aaaa0000fff0fff0aaa0aaa0aaaaaaaa00000000ffff00000000ffff00ff00ff00ff00ffaa55aa55aa55aa55ff00ffffff00ffffaaaaaa00aaaaaa00
  | 0, 3 => 0xfffcfffcccccccccfff0ffff0000fffffff00000fff00000aaaaaaa0aaaaaaa0f0f0f0f0f0f0ffff000f000f000f000fffff0000ffff0000aaaaaaaa55555555
  | 0, 4 => 0xfffffff0fffffff055555555aaaaaaaaff0000ffff0000ffaaaaaaffaaaaaafffff0fff0000f000fffffcccceeeecccc0000ffff5555ffff000000ffffffff00
  | 0, 5 => 0xffffff0000000000ffffff00ffffff00ff00ff00ff55ff55ff00ff00aa00aa00aaaa0000aaaa0000ffffffffaaaa0000111133331111333300000000ffffffff
  | 0, 6 => 0xffff0000ffff5555aaa5aaa5aaa5aaa5f0f0f0f0f0fff0fffff0fff0f0fff0ffffffff00000000fffff0000ffff0000f5555aaaa5555aaaaffffcccccccccccc
  | 0, 7 => 0xf0f0f0f0ffffffffffffaaaaffffaaaaf5f0f5f000000000ffffffffffff0000eecceecceecceeccaaaaaaaaaaaaaa00aaaaaa55aaaaaa55f0f0f0f0f5f5f5f5
  | 0, 8 => 0xff00ff00ff00aa00faf0fff0faf0fff0ffffff00ffaaff00faf0faf000000000ffaaffaaffaaffaafffff000ffffff00ff00ff00ffffffff0000000055ff55ff
  | 0, 9 => 0x1133113311331133faf0faf0faf0faf0f0f0f0f0fffffff0ffccffcceecceeccffff0000ffaa0000ff00ff0000000000ffffffffff00ff00f0f0fff0f0f0fff0
  | 0, 10 => 0xaa00aa00ff00ff00ffffffffaaaaaaaa000000ff000000ffeeeeeecceeeeeeccfff0fff0ffffffff0000ffff0000aaaafaf0faf0fafafafaaa00aa00aaaaaaaa
  | 0, 11 => 0xccffcccccccccccc0000333333333333aaaaaaaaffffffff00000000aaaaaaaaff55ff55ff55ff55ffff5550ffff5550f0f0f0f0aaaaaaaaaaafaaafaaaaaaaa
  | 0, 12 => 0xf0f0f0f0fafaf0f00f0f000f0f0f000ffff0fff0fff00000f0f0f0f0ff00ff0000000000000f000ffff0faf0fff0faf0aaaaaaffaaaaaaaaff00ffffaa00ffff
  | 0, 13 => 0x5555000055550000ffff0000ffff0055000f000f00000000ff00ff00ffaaffaaf5f0f5f0f5f0f5f0555555ff555555ff00ff000000ff0000ff0fff00ff0fff00
  | 0, 14 => 0xffffffffff0f0f0f0f05050505aaff0000aaaa0000fff0fff00000fff0fff0fff0fffffff0ffffaa00aa00aa00ffffffffffffff00ffffaa00ffffaa00
  | 0, 15 => 0xff000000ff0000005555550055555500ff0fff0fff00ff00ffffaaaaff00aa0000ff000000aa00000000555500005555ffff0000ffffffffaaffaaaaaaaaaaaa
  | 1, 0 => 0xaa000000aaff000000ff00ff00000055ff000055ffffffffccccccccccffffffff0000ffff0000ffff00000000cccccccceeeecccc0033003333333333
  | 1, 1 => 0xfff0fff0fff0f0f0ffffff00aaaaaa0000ff00ff00aa00aa000f000f000f0000fff0fff0fff5fff5aaffaaffaaaaaaaaffffffffffffaaaaaaaaaaaaaaaa0000
  | 1, 2 => 0xffff5500ffff5500ffffffaa0000000055555555ffffffffff00ffffaa00aaaa000f000fffffffff000000005555ffffffffaa00aaaaaa00fffffff0ffff0000
  | 1, 3 => 0xfff0f0f0fffff0f0f0f0f0f0fffff0f0fff0fff0f0f0f0f0fff0fff0faf0faf0ffff5555ffff5555aaaaffffaaaaffff000000000000ffff0000000055555555
  | 1, 4 => 0xfff0fff0f0f0fff0fffafffafffafffaaaa0aaa0aaa0aaa0ff00aa00ff00aa00fffffffffff0fff0ffffffaaffffffaaffffff00ffffff55ffffff00ff00ff00
  | 1, 5 => 0xffccffccccccccccff00ffaaff00ffaa000000ff0000ffffffffffffaa00aa00ffffaaaaaaaaaaaa0005000500050005ff00ff00ff00ff55000f0f0f000f0f0f
  | 1, 6 => 0xf0f0f0f0f0f5f0f5ff00ff00ff000000ffffaaaa000000005500550055555555aa00ff00aa00ff005500550055005500ff00ffffff00ff000000000000ff00ff
  | 1, 7 => 0xf0f0f0f0fafafafaaaaaaaafaaaaaaaf00ff00ff00ff0000fffffffcccccccccfaf0faf0fff0fff0ffffeecceecceeccffffffffaaaaaa0000000000ffff0000
  | 1, 8 => 0xff0f0f0f0f00000f0ff0f0f0f0fff0fff0fff0f0f0fff0f0f000f000f000ff00ff0000ff000000ff00ffffff00ffffffffaaa0aaa0aaaaaaaa
  | 1, 9 => 0xf0f0f0f0f0f0f0ffffffff00ffffaa00aa00aa00ffffffff0003000333333333ffffffffffffaa00000f000f000a000affff0000ffffff0000000000ff00ff00
  | 1, 10 => 0x5555555500000000fff0f0f0fff0fff00000000f0000ffffcccccccceecceeccffffffcceeeeeecc000000ff555555ffff55ff55ff00ff00ffffffaaaaaaaaaa
  | 1, 11 => 0xf0f0f0f0faf0faf0ffff0000ff000000f0f0fff0000000001111113311111133ffff000000aa000000ff00ff00ff00aa5550555055505550ffffffff55555555
  | 1, 12 => 0xff00ff55ff55fff0f0f0f0fffffafaff00ffff0000ffffeeee0000eeee00000000aaaa0000aaaaaaaaaaaaaa00aa000000fffffffffffffffffff0fff0fff0
  | 1, 13 => 0xffffffff00ff000000000000ffffff00000f000f0f0f0f0fffff0000fffa00000055005500550055f0f0f0f0fffafffa0000ffff0000ffaaf0f0f0f0f5fff5ff
  | 1, 14 => 0xaa00ffffaa00ffffff00ffffff00ffaacccceecccccceeccfff0fff0fff0ffff050f050f050f050fffffff00ffff000000aa00aa00aa00aa0000003333333333
  | 1, 15 => 0xff00ff55ff00ff555555ffff5555ffff0000ffff000000ff5555555555555500aa00aa00aaaaaa000a0f0a0f0a0f0a0fffffffff0000aaaaddddcccccccccccc
  | 2, 0 => 0xffff0000fff00000f0f0f0f0f0f0f5f5000000ff0000000000ff00aa00ff00aaffff0000aa000000f0f0f0f0f5f5ffffffffffff0000000ff0f0f0f0f0ffffff
  | 2, 1 => 0xff000000aa00000000fff0fff0ffffff00aaaa00005500ffff5500ffffffaaff00ffaaff00ffff0000ffffaa00fff0fff0fffafffa0000aaff0000aaff
  | 2, 2 => 0xffffff00ffff55ff55ff55555555fff0fffffff0ffff0000fff00000fff0000055555555555500000000fffffff0aaaaaaaaaaaaaaffff55ff00ff55ff00
  | 2, 3 => 0x5500000055fff0f0f000000000ffffeecccccccccc000000ff005500fffffffffa000000005555555055555550ffffffff00aa00aa00ff00ff00000000
  | 2, 4 => 0xfffffffffffffaa00ffffff00aaaaaa00aaaaaaaaf0f0faf0f0f0faf0ffffaa00000000000000000f0000000ff0f0f0f0ffff0000ffffffff0000aa00
  | 2, 5 => 0xf0f0f0f000f000faaaaffffaaaaaaaaffee0000eeee0000ffffffff000000ffffffcccceecccccc00ff000000000000ff00ff00ff00ffffff0aff0aff0aff0a
  | 2, 6 => 0xffffffffffaa0000ffffffff0000ff0000000000ffffaaaa00000000aa00aa00ffffffff55550000ffffffffffaaffaaaaaaaaaaffffaaaaffffffffeecceecc
  | 2, 7 => 0xffffffaaffffff00ffeeffeeeeeeeeeeffffffaaffffaaaa0000ffff0000ff00ffffaaaaffff0000000f0000000f0000ffffffff550055005555555555005500
  | 2, 8 => 0xffff555500000000ff00ff00ffffff000000000000ffffffffffffffff000000ffff000055550000fffffffffff0f0f0ffffffffffffffaaffffeeccffffeecc
  | 2, 9 => 0xffffffffaaa0aaa0ffff0000ffffaaaaf000f000ff00ff00ffffffccffccffccaaffaaaaaaffaaaaaaaa0000ffff0000f0f00000ffff0000ffff5555ffff0000
  | 2, 10 => 0xffeeffccffeeffcc00000000aaaa0000ffff00aaffff00aaa0a0a0a0aaaaaaaaaaaaaaaaaaaaffff0000aa000000aa00ff55ff55000000000000000000005555
  | 2, 11 => 0x5555000000000000000a000a000a000afffafffaaaaaaaaafffafffa00000000fffffffafffffffaaaaaaaaa0000aaaaffffffffffaaff00aaaaaaaaffaaffaa
  | 2, 12 => 0xfffffff0fffff0f00000aaaa00000000ffffffccffffccccaaaaaaaaaaffaaffffff00ffffff0000000000ff00ff00ffaa00aaaaaa00aaaaffaaffaaaaaaaaaa
  | 2, 13 => 0xffffaaaaffaaaaaaffaaaaaaffaaaaaaff00ff000000ff00ffaaffaa00000000ffffeeeeeeeeeeeefffffffffaf0faf0fffafffafff0fff0aaaa0000aaaaaaaa
  | 2, 14 => 0xffffaaa0ffffaaa0ff000000ffff00005555555555550000ffffffaaffff0000ffffffffeeeeccccffffffaaff00ff00aaaaffaaaaaaffaaff00ffff00000000
  | 2, 15 => 0xeeeecccccccccccc0000000000550055fffffaf0fffffaf0fffaaaaafffaaaaaffffffffffaaaaaaffaa0000ffaa0000fffafafafffafafaffaaffaaff00ff00
  | 3, 0 => 0xfffffffffffafffa0000ffaa0000ffaa00000000ffaaffaafffafffafafafafafffffffffffffff0fffa0000fffa0000ffffaaaaffffaa00fffafff0fffafff0
  | 3, 1 => 0xaaaa000000000000fffffffffff00000ffff0000ffff00ffffffffff00005555000055550000ffffaaaaffff00000000ffffffaaffaaffaaff550000ff550000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2810020040180802004
  | 5, 0, 0 => 0x78341201072834120803881406020682020a0f0f8781a0750a0101a0803a8143a0d040714280d0d8200ea0f0b820001a50c824101809a85c2c0d04055428090401c26a0f048202406507810220808283c080d0403941a090403016a0a048200e065
  | 5, 0, 1 => 0x28101a0103a80c040815801454030202000a0f0c810002950c824101214285c1a090406141e270200400a0d048204c06507894120812280c040d0081d43223068200ea0f0c804001a50785c080800283c44170200141e040400042a190203410185
  | 5, 0, 2 => 0xc8286a0803a83c4419020014280d048200ea1905024100c50c8d0140803a8cc1a090401d41e32068200ea0d0482062285180501a0903a8bc040d0404145c0d0482030a0f06824100e50c8b412080c28501a090403140a04040ac00a191602410185
  | 5, 0, 3 => 0x783412081ca83412080c01941e250482020a0f0c8080200502034100705a85c0808000a14320d1c02030a0f0b80810005048200e1305a8dc1a090406142e0d048204ca0f018100200507810020003283c320d040d944a090401c50a190682410185
  | 5, 0, 4 => 0xf048201c13507894120806283c2e160400141a090403850a190200400285
  | 6, 0, 0 => 0x28643a0d0401d83247048200e286078348c080381981e45048200e13607834880803819878032182410006079081a3f0401d83241048200e406078581a080381981e11068fc100761f0341208080a18540306824100c6078641a3d040318780306824760760c83412081d0a18320d0480400286
  | 6, 0, 1 => 0x78347e08039558320d04950202860c94c1007000a181e0d0482018526068240207030a18320d28820a02860783412072781981e2f06824103a60c8349c08060a1800190682410265078641a4d0401d81e190686c100760785c980d0481d8924b25024100762486414090401d81a480401c0c286
  | 6, 0, 2 => 0x783412083095581e601602410076078641a090617981e190497c0e136078b81a090397985c0d04820ba5c62b0dc1a09040558060d048040e28607810b6080601981e5a02034100c60c834b208038a181e1916824100c607864080d0416181e2e16824100760c81010072b8a18ac0f0c85810006
  | 6, 0, 3 => 0x783412083515581e090081c26066068fc1007348a181e0306824a80760786408680401d8320d338200e2860783410073301983265068200e2860c834c808038a183202068200e6361e00c12080604d81e62068200e066170241010098a181e0d049500e0660788832040681d81e0d0403034066
  | 6, 0, 4 => 0xc9cc1a08038a18787206824100760780c12010384d8e22f0203410076079c01a09041bd86e0d048200e2860786414090401d81e300c83412106078641a08061b581e6e0682410076078b81a08039b58326c04820002860c834d608060a181e0d04820a0066078bc1a092a04181e2e0203410246
  | 6, 0, 5 => 0x78fc1007099a58ac19068e010156079e41a090404181e09041e0266960792c080d0401d81e0302034101060c834123b060a181e0d04820207760c83410073b0a181e1f020340e066380341208080a181e09041d40e136078b822090409181e74068200e066078101a08080198ac0f0b81010006
  | 6, 0, 6 => 0xc8341208120a181e37048200e1360c8341281038a181e1901034101c6078641a090620185c0d1f82020286078b8040d0404181e2e3f824107e6078641a350403181e193e834100762492812080601981e2e068d4100760784412080395581e7c06824102b6078241007099ed81e0d04820567a6
  | 6, 0, 7 => 0x4480c1a090422181e7f04820205560003c4a090401d41e0d04820488760c8347008038a18600d0481c0c286170341254038a181e0d1f82018066172181208038a181e0d048205685607810580803819892840c8341207607914080d0401d9060d0482018826078643e020683181e300c8b012076
  | 6, 0, 8 => 0x480101a08038a18328f068200e286078f81a090403981e1904000181a61e0c006090384d85c0904030262862b2381a090405581e190482048136068241007428a185c0d04820a02860785c08080380181e090401d1a7b6078641a0803a3181e1945834100760682410242a8a181e090422826066
  | 6, 0, 9 => 0x2b05c1a09042558ac17048202a136078b8600d0481d81e191c0200e136078c01207098198780302034100c607a501a090401d832040682038286170101a08080a181e0d0401d26066078441a09040418060d048200e92641864040d0401d832030f8101a076018081a080381981e910682410106
  | 6, 0, 10 => 0xca7c1a08038a181e020401c000660780c080d0081d81a9e0401c0c286388bc1a090404181e9d068201806607a7058080381991c0d048200e28607a6c1a09042698e00d048201828601824100709a6581e19020200098607a5c1a09041f981e09040902655607a581a090404181e04068040e066
  | 6, 0, 11 => 0xca981a08528a185c0d1f820182860682410070310181e2e01034100c60b8241007098a181e2e0482020696078114808038199461901034100c638a105e0d0481d9440d048202028607a845a090401d81e220c8b0120760784458090401d81e0d0482020556152801a090401d81e790682402076
  | 6, 0, 12 => 0x1e00c1a080386981e370203410076560c0320d0481d9560d04820562860783412080394981e04040ac0006607a3812080384d81e19068214aaa60786552090401d8000d048200e0b52b0648209040018320d0401d502860c83412080c26181ea7068200e066028101a080381981e84068240e556
  | 6, 0, 13 => 0x178341208080a18324a0482018b06079fc1208061558ac190b034101560785d5e0d0481d832530401c2628607ab812080395581e2c048200e556068241007568a181e03020205600607810b6080381981e191682410076078641a9e0403181e450682410106078b81a9e0401d81e172382410076
  | 6, 0, 14 => 0x7864080d0409181e1106824100c63c824100709ae181e2e110341207607aac12081584d81e1906adc10076172d81208038a181eb50682410106078641a09042d181e040401d6606601834360803a658325b04821642860792c58090401d832090404026286078b962090401d80808038000c286
  | 6, 0, 15 => 0x2b03c3208000698320d048212a9860c824101509a618280306824100760c8581a08038a181e4516024100760c9286a0803ac182e0d1f8200e2860785c040d0401d87830018101a07607864045b0403183203010200e006170101a08060a197203068241010607888320d048318320d358200e286
  | 6, 1, 0 => 0x783412080383981abf0401c0c28607864080d042f981e19068d410076078b8120803af581e0d04820185565e01432040681d80604068200e996078341201039558e22f06824100c6078101a08121558ac1702034101560c8357608038a181eba0c83412076078c0080d0381981e2f0482020136
  | 6, 1, 1 => 0x7b041a090404181ea4048200e5561e00c1a1b0401d82e04068200e28602864080803801832042d820182860003c2e04040014320d5f820ba5c60792c1a090403181e090401d1a066078b81208061a58320d0481c9e286078441208121558320d1f8202028607864040d04041832040682180286
  | 6, 1, 2 => 0xc8240207098a18921901034100c606b141007030a181e0d0d8200e066578341207030a181e8e0203410076078b01208060199880d0401c0c286079141a090403181e19068200ec3606824100c348a183262068200e2860c8341254038a181e110482018c260c834100c0d0a185c0d0401c34286
  | 6, 1, 3 => 0x780c1a09041a9882090401c0cc86078641a09041f98321f020340e286010341007030a181e2f06824a80760c8101a08080a181e17020200e1360785c1a380401d85e0d048200ec76078341208350198320d0401d8c2860c8b07e08038a185c7f1f8200e2861f024102b098a181e193e8200e1a6
  | 6, 1, 4 => 0x783412010601981e19218fc100066580c1a090401d83204068202a986078c032040380181e0d04820207a6560b012080381981e19068fc76076380341208038a181e19068200eca6078dc58090401d832350401c262863c8101a0803ae181e0d240201806607aac080d040ad9920d1f8200e286
  | 6, 1, 5 => 0x1f0347e08158a181e0306824020c6078f8040d040ad8320d048219a0c60c8347e01038a181e1901034020761f8200e13030a181e020401c26066078dc5a090401d81e2e12824100760c8105808038a181e19020340ecc6078c01a090395581e0d0482000216078bc080d0404181e0d04820fc556
  | 6, 1, 6 => 0x5606482090401d81e0d048200ed26170349a08038a181e1932834100c60c824108a098a181e1902344100c60793058090381981e2e3f824102460785c1a090400181e0d048202085607b401a0904041832080384d86286078b81acf0401d99c2c048200e286078c0060d0484181e220b83412006
  | 6, 1, 7 => 0x7a381a090404181e9c068200e0665603412080601981e02068200ed56078647e080604d81e2e1f8200e1360c83412d4038a181e1706938100761503c3204040018ac171602410156078dc1a090403181ed31703412076170341208350a181ea106824100760786458380401d8e22f3f82410076
  | 6, 1, 8 => 0xb83412080aa6181e19068240029607864045b0401d81e19168e0100761f0101a08158a181e0d04820208260c8101a01038a181e190216c10d9607a441a090401d9b00d04821ae066020200e13030a1832d6068200e2860003c3204008014ac190682410186180641207098a181e190102056006
  | 6, 1, 9 => 0xb8b01208038a181e0d6e8200e06607ac4120803955832020401c00286078241024098198320a048200eb061500c1a09040018000f06824100e5078b81a09083718329d06820182860ca705808038a181e300481c26696248b012080381981edb048200e13607864120803b6981ebc0c8101a076
  | 6, 1, 10 => 0x7b781a09040418542f06824100762b0641a080a86981e8e1602410076388bc1a090401d83204520200e2860794c1a080381981e0d04821147561e0c0060d0483181e19021f410076418081a080381981e70068fc10076170441208038a181e2e06824102461e00c1a090404183203010200e136
  | 6, 1, 11 => 0x78341208062158060d04820189960785c1a091d81d8329e0401c2628607a101a090381981e0306824101060c810102b000a1878090401c26e160785c2c0d0401d81e19068e0100c670064040d0401d8acb506824102b60c835be08038a181e300682418066078b81a380401d81e0d0482020066
  | 6, 1, 12 => 0x88241007098a181e0d04951c810606824109a718a180a19020200e136079141a090401d81e170682410e2607a105e0d0484181e9002034100c607914440d0481d8320d048200e1860785c86090400181e1916824100061e00c58090401d832042d8200e28607a801a090404185c7f0482020286
  | 6, 1, 13 => 0x6824105d0317180a1902034101c607834120103a0981e090401dce0662b06412080aa3581e2d048200e06648014080d0401d8320d730200e2861e0bc12080384d9ca0d048200e286150641a3f0401d81e8e06824100c62b0341208710198322c048202a986069381007030a182e0d0482018286
  | 6, 1, 14 => 0x783412081d15581e9706824106f607834120803ba5812080384caa2860785c12080604d81e090426826e36388bc1a09040e98325306820182860c835d008039019722f06824101060785c080d042958322d048202a9861714c1a08038a18320d048203015618064080d038a1972030682410076
  | 6, 1, 15 => 0x78644a090401d8840d1f8200e286078c032040384d8220d1f8200e28607808220d0401d8780d048200e0b607834100736819832090401d1a2863c8341208062e181e19298200e006078641a080e06981e1e0203410076078b81a08080699082e068240e2860c835d408038a181e190682018a86
  | 6, 2, 0 => 0x218241000030a187804068200ee160786408d10401d85c2c048200e286078641a08063b581eec020341007607a801a090081d86003068240e9960781010000601981e090401d1a696078641acf0401d81a091d81c0c286078241000758198322c048200eb06078341208062b585c0d048202a986
  | 6, 2, 1 => 0x78941208039558f20d048200eee60783412074001981e2e02044100760785c082c0401d81e84170240e136078347e08039a581e170682410b260c8349a08038a181e0d04820482b6078346a0803819832bf0401c26286078341254081558320d0d8200e2860c8b01208060a185c7f0482018286
  | 6, 2, 2 => 0x5603412080381981e7f0482048556648341208060a1800140682410075078642c0d0403181e193983410076078b81a0903bc18322d048201828607b4c320d0481d8320d04820d42860786412083c04d81e370682410076068fc10072a8a181e02068200e5560787c040d038199de03048200e136
  | 6, 2, 3 => 0x670341208038a184e1d068200e286078441a09040918782f020341007607824be07099a581e0d048211406607bd81a090401d9b01906824105d60786436080384d81e0d04bd40e0660786408084d00181e197a03410076020441a08038a181e0d0401de6066790341208060a181e190482114f16
  | 6, 2, 4 => 0x78641a097c0318928e06824100762b03412080a88581e4c068240e066078641a09040918320d0480418286078641a090613d81e2f06824106a6078200e000d01985c0d048040e286048201813030a181e2e068fc101061f0341201158a181e190682420dc60682410077b8a181a09041400c286
  | 6, 2, 5 => 0x7c834120803a0981e174e0b010076078b81a08060698ac220b834121561e280600d0481d8001906824101850783412083f0198080d0401caa28607a38fe090401d92e0d04820182860785c080d0403181e7206824102b6078101a084d38d81e040401de20660c8081007098a181e300c8349c076
  | 6, 2, 6 => 0x1834120803a65822090401caa2860783412081215581a09040acf42861f8200e13348a181eaf0682418066172901208038a181ec406820180663c8341208080a181e190401c006d60c9305809038a181a090401dfa286078b81a09043f18320d04821f6286078641a380401d81e190682018fa6
  | 6, 2, 7 => 0x2b03c0808000198e2035b024100760b8341208038a181e090401cd25560789c3a0d0407181a3f040300c286078643e040683181e0206820180660ca701a08038a184417068240e28680864080d0401d94602068200e066078641b000401d81a090401c422860786408ff0401d87c0d04821fc286
  | 6, 2, 8 => 0xc834a208038a181e090401c262160785c1a08038698f20d4f0200eb8607a381a090401d81e2f3f8241010607864b6080606999703068241007607888320d0480181e1906c0810076248bc1a0904041912b506824102b607864080803a3581e2e088241010607824102b099e981e84170101a076
  | 6, 2, 9 => 0x783412080841581e190b8101000607864080803c118782f0682410106180641a09060a185c30068240e2860c8341208080a181e2e068fc100c60785c12080384d85c0d04820fc286078b81a0903b71832411602410076078882e090384d894090401c0cb06078c032430480181e0d0482020e16
  | 6, 2, 10 => 0xc83412080aa6181a0904040aa2860cc241a08038a18ac19168241015607864a6080384d8f20d048040e286078341208064218ac0d048202a5261e00c08080380181e8e0682410156078641a08080698080d040300c2860cc1c040d0401d8320d0481c52286078640808001bd81e1906c1810076
  | 6, 2, 11 => 0x7810100c0981981e190481c5213607c341a090401d81e038582410006078c032090604d81e0d04820190c60785c120803a3581e2e180240e136078f81a09040c581e190682018936078b812083f04d8320301034100c62485c94090401d81f0b04820000661700c040d0401da140d048200e286
  | 6, 2, 12 => 0xc8241007738a18322d048200e2860c8353c08060a18001905024100752b03412084a81981e0d04951c8076170353c08038a18ac0904054260660c8101000141718780d0482018e160785c1a3f0401d81a090401ca42861500c12080384d81e0d048200f0f607a1032090384d83253068200f0e6
  | 6, 2, 13 => 0x78102208039558320d240200e286078101a08159e981e8417034121060c8101a0803c4981e303803412076068200e1a030a18320d0481cbc286078b81a090444581e2e08824100c6078662009042c981e1716024100c6648341208038a181e19068240ef060782410100995581e1901020000c6
  | 6, 2, 14 => 0xc83412088b0a18220d04820182865c8bc1a090401d81e0d5f8200e066078101a080388581e37068e0100760782410070994989202068200e06602864080d040318320d04821682861e00c1a09040e98320d048201840607c541a0803c519820d048200eee607834120815c4d81eab0c81010006
  | 6, 2, 15 => 0x4b8341208038a181e170203410076078341208070ada3219048200f1861e0bc1a090403181e190481c265e60682410078b8a18320904174265c60783412084d21581e220b8101a0761e00c8e090401d81e0d04820740660783412010001981ede06824103a60783412084d04181e19068fc10106
  | 6, 3, 0 => 0x6824100c2a8a181e1104820181360792c1a090438981e190482168136078641a09043f181e4b218241000607864080d044698320404000182860785d3a0d0401d9581716024100760791c1208038198320904001d62860780c1a09040e981e3e06820561a60780c1a090080181e19068040e1a6
  | 6, 3, 1 => 0x7b941a09040318000f0c824101250783412540801981e27020340207607864040803bc5a3619020341007638b7894090401d81e19160fc10076078b8fe3f0401d8320d0481d002860783412081204181e1902440100c6078358a080381981e2f0682402076078349c08060198320d1a8200e286
  | 6, 3, 2 => 0x7864102b0006981f1d3803412076608341208080a181e300c8101a0c60780c1a092a04181e2e180101a0761e00cca0d0401d81a090401d9a0660785c982c0481d80a19068200e1a6078b9fe090401d81e2e02034107e60783412540395581e0d048200f1c607b4d1c0d0481d9360d04820de286
  | 6, 3, 3 => 0x2b0101a080a81981e198f034100c607864b608038699121706824101560686c1007030a1854030203410076078646a080384d81e090403026556079941a080381981e840c8101a0760c8341007618a181e1906824100e607b241a3f0401d8e20d048200e7760c8341007798a181e19020340e296
  | 6, 3, 4 => 0xc9301a09038a185c0d04820742860786412080623581e8417034120c6078b8120803a358320803800342860785d380d0401d906090401c26826078101a080815581e0d358201806607864040d03b318320d5f820182860a034120803a658ac190682410266018081a08038ad85c0d5f8200e286
  | 6, 3, 5 => 0x48201813348a186e0d048202a9860c83412083f0a181e19068240edc61e014080d0401d81e3e068fc102b60784412080815581e19068fc020762b03c320204001832040401de2286078fc1007098198e00d048205628606824100770a65a400d048200e0660783412080847d81e270202056006
  | 6, 3, 6 => 0xcb78040d0401d81e2e069341007607864082d0401d8320d1f8ec0e286078641a1b0403181e2e06824106160cabc1a09060a181e2e0686c100760cb101a08060a181e04068200e5260c8364208038a181e0404268000662486494350401d81e0d048ec1806607864100709b0d892171602410076
  | 6, 3, 7 => 0x1e00c08080384d83202068200eb06560641ae80401d81e1d068200f2260785c1a090404183202068200eb860783412081201985c0d0495020286078b8120803c11832431f8200028607864080d039798320406820ba5c6078c0320d038698320d62820182864e8341007030a1832090414026286
  | 6, 3, 8 => 0x2b0640808000a181e0d920200e0660b8341208000a181e2c048200e2160783470080381987814068241007607810220d040318320332834100760c90412080632183202068201828650064040d0401d85e0d048200e996170081a08038a19972306824100760786412083f04d80a04068200e2b6
  | 6, 3, 9 => 0x1b8341208060a181e1906824111163f82410072a8a181e2e180341210607a3c1a0803819a4c0d048200e2860783412087b83181e270e834100c6170341208928a181e220b8b0120760c83470080aa618ac220c834121562b0441a090405581e1904821148d61e00d1e0d0401d95819068fc10076
  | 6, 3, 10 => 0x78101a0803b5581e17048200ee760785c5a090401d8ac03068241088602864080d0401d81e04068201855607a10320d048418ac170682410e260c8fc100c098a181e19010201813607ad812080395581e040682038066170fc1007098a181e19940200e1a6078501a090401d83204068200f276
  | 6, 3, 11 => 0x170341208120a181e11068200e1a62b12c1a090405581eab0682410106078ba52090401d81e9001034100c607865162d0401d81e194f0200e1360784412080615581e1906820b01a62b03412080a95590604068200e826138143a0d0401d84419068240e286078341201159e98220d048200e286
  | 6, 3, 12 => 0x788832090384d8ac450682410156068241010030a181ea6068214a066078641a090406181e84171fc12076078882e0d0483181e19340200e1a677824100709ca98a60d0401c0c2861e00c1a4e0401d8928417034120760cc2c1208000a181e171602410156380347e08038a181e0d0482018216
  | 6, 3, 13 => 0x419e41a090401d81e7006824109a6258341208038a19592b0c83412076170241007348a18060d04820202860c8501a090401d85c2f01034100760786409100401d8320404030262860c8347008060a181e0d04821fc7a60c8101a08280a181a090401caa2862b0b012080a81981e1706824100c6
  | 6, 3, 14 => 0x782410100981981e2c048200e52607864a60d04031a580d048200f056088241007610a18e22f048200e136078b8a60d0401d8000f06824103150682410150326181e0904228ea13607c8c1a090404181e1902034107e6078b812081204d9200302034100760783410070d15581e1906b9810076
  | 6, 3, 15 => 0x5605c1a090401d81e1906ba010076078641a09060a58320d0401e5e28607834d6080381981e4b048200e136078b81a09038a581e0304820201360783412089738d81e2e18034120c60796c12085901981e1e0103410076160241007030a188a0d048200e2860783410077681981f2d5783412076
  | 6, 4, 0 => 0x7a10320d0483181e19048200e8d60c83412087126181e0d048201c7a6
  | 7, 0, 0 => 0x9903c32430482000e0f0c8341208061f9c780f06824100703383c5c0d048200e7e72b0642e0d048202ae3c07b781a090401dc1e1906824113103bcc01e1906824760772b03c32090401dcee0f0c834120803a61ce20f171fc120803b9581e191682410077078bc3204068200ee0f170641a092a01dcac0d048200e061438f01e190693810077
  | 7, 0, 1 => 0x78641a090401d0ae0f170bc1a0904031c1ed00c834120803b864060d048200e9979903c320d04821c4e0f180641a0903831cac0f79034120803b83c320d048200f3570785c1a090401c2aeac1f0641a090401dc1e0d048200e2b4138641a090401c513470003c1a091d81c0cd33078641a090401dc00090401c266914303c320d0482048557
  | 7, 0, 2 => 0x79e41a090401c0ce5607864580904055e6c0f0682410070338001e190686c10076000655e0d0481c50c8307864080d0401dc1e04068200e0c0338001e1916024100c60003c5c7f0482018c0f018101a0803819c1e2e0c824100c09b8001e4304820000660c8350c090401c50e000cb101a08038a181e1906824101014383c1a090401dd6067
  | 7, 0, 3 => 0x1e03c5cb6048200ee56078f81a09040adc1e7091834120803b9581e19068240207707834120803840aae5607824100709819c1e190482114138c39581a090401c2a06707824100709819c6e3c07a801a090401dc1e2e0c8101a08083800320d628200e2862083412080381850e43068241007030a1c1e900c8101a0803b83d40300c83412077
  | 7, 0, 4 => 0x248b81a090401c50e000c904120803b21800190103410071434dc1e190682410077078641a090405530e0f0c8103a0d04031cac190682410078c383c331006824100770c83412080604c50e0f0c824100709ca9c000f0c83412083530641a090401cde2872b03c320d0482018e190b8341208038a1c320d0482018b21438001a09040300c286
  | 7, 0, 5 => 0x7864080d042680ee0f180f8320d0481dce20f17034120803b8a81e3e06824102b70790c12080384c0cf39078641a0904031c540f0c834120103b83c322c048200e287078b8fe090401c50e0f0c834120803ce1c921906824100c14383c220d048200e82707a38320d048200ee0f380641a0904031c000f020441a0803b0001ef206824100c6
  | 7, 0, 6 => 0x3c1a090401deec0f510641a0904041c1e192083412080638001e270e834100764483c3204068200ee0f171041a090401dc1e3e02034100703383d400d048200e2b71503c320d0482018eef078641a090401dc780f0c834123b03ba8c1e1902034100c73883c320d0482018e2a078b81a090401dc1e0d04820ba07033a8c1e2e0203410077
  | 7, 0, 7 => 0x3c080d0401caac0007a5c1a09040318782e068241007143800323f0401c262860003c32020401c26c0f648341208038a1cac0f1703412080ab83c3204068200f3a7078641208039bc26e1906824105d03971c1e190b824100709b8001e1906824020c60003c5c0d048040ec0007824100c098198780f0c90c12080038001e3e06824022b6
  | 7, 0, 8 => 0x682410070a81850e0d048200e0614321c000f480081a0803b1e4320d04820182870003c22090401caac0f0c834120803ab5c5c790682410071438001e0d04820567a607cf4320d048200ee0f0c834120803cf1c1e110682410070639e4320d048200eb871e0641a090403050e490786412080604dc1f3b0c834120803b95958190682410077
  | 7, 0, 9 => 0x2b03c324c068240ee0d048200ee1030a1c1ea00c834120803b8b8327f048200e2870003c1a090401c42c0f1f0341208158a1c1e19068240207143aac320d048200e28707834120806018f4e19020081a08038a1c1e19020200e0003383c5e1906824101070782410070981850e0f510b8fe090401dc000f1f03412087f303c320d048200eb07
  | 7, 0, 10 => 0x78b832040682018e00560641a090403181e1906824100763b83c333e57834120770c83412081583050e00078882e0d0481d8780f0c824100c09b86412080384c505c7170341208038ac50ea3078641a0803869c1e190181010070038f01e2e048200e13707834120803818aae0f0c8347e0803801c320d048040e2b143924320d0482018d77
  | 7, 0, 11 => 0x4483c2e0d048200ee0f2d834120806019cac0f180641a0903b8641a4a04820182875c83c5c0d0482020e006c0641a090435d80019020200e131430641a090401cae2870c834120803b8850e0f9f8641a090401dc1e0d048200e0c2ab83c060d048200e55707865620d048200ee000785c1a090401d83241048200e0014386486090401c00287
  | 7, 0, 12 => 0x7aac32090401c26eac0c834120803901c320d5b024100714383c7c11068241007707834120803a540ce49170bc1a090401dc320d04820ba0c1439581e04068200e0670782410070a84c0ce2e06824105d038a1d9219068241007143d041e1906824100773883c5c0d0482074e0f0203410070338dcac2e0c83412080ab83e80190682476077
  | 7, 0, 13 => 0x7a885c0d048200ee0f0cd0c1a0904031c1e370682410074c383d443e06824102b7560641a090401c50e0f18064860d0481dc000f0c94c1a0803b03c320d0482018e17078b81a090401dc2e190682410077f0a1dde0f048200e1334b8f01e700682410077078641a0904268f4f4207865880d0401dc1e2e179fc120803bbc8320d048200e287
  | 7, 0, 14 => 0x3c320d0481c52c560785c1a0904001c32090401c26285c38001e300c834120c6078641a09042280ee19020341007528a1c000f170c01a0903b0f8320d0482056287a203c1a090401c0ce00078641a090404181e3e0c810100700383c0843068200e0670c82410070981850e0f510641a0904031c000f1703412083f303c1a3f0401c0c287
  | 7, 0, 15 => 0x3d0819068240ec4907864940904031c1e19020341007913cc8ac1906824101570783412080601904e0f17034120803c15c32090401c2628583864120803830262870003c080d040300cc19018241007098a1c1e3e0682410072ab83c5c0d048200ed770c8347e08038a0b8e0f5a834120803819c320d048200e501438f05c2f0682410077
  | 7, 1, 0 => 0x78641a0803868dae4907864080d04031c1e190682410073f38001e0d0482020556078641a0904030d2e002b03412080a81981ea20ca90120803b92454190682410077078b8320d0401c34e0f048200e1334819c002a01834120803b03c320d048200ebd74183412080381850e0f0c834120803d15c1e1902034100737b83c32170203410077
  | 7, 1, 1 => 0x990641a090401c50e000c8349c08038a19120f0c8b0120803b83c4e1902034100c70c8341208038a132e492b0641a0904055c1e1920824100758383c5e1906824100c70cd181a090401c50e0f1f06412081584dd120f0c834120844383e160d048200e067078b81a0904030dee2e0682410072a8a1c1e03048200e1334b83c32af068240e067
  | 7, 1, 2 => 0xc83412084a83050e0f0c8081a0803819c1e19298101a0803b83e8e1906824100c70003c1a090401ca4c0f0c834700803a61cac0f110641a0903b9581e1106824100774183c12080384c0ce002b0641a090438981e0d3f824100c03383c080d0401c0c287078441a090401dc6e0f01c2c1a090401dc1eae06824100703383c1a2c048200e067
  | 7, 1, 3 => 0xc8347e08038a170e0f0c8101a0806365c780f0c8101a08063864080d0401c505c71e03c5c04068200ee00078645a090401d8320d3f8fc100714383e901906824100c70c834120803ac850e3e0c8241007098a1d060f0c834120806383c320d048200e9270780c1a09040300ce0d048213407030a1c320d1f8200e06143a0c1e2e0682410077
  | 7, 1, 4 => 0x790c220d048200ee0f1f0241007099a5c003c01824100709b09c0a1902034100772b03c32040401c00e3c2b0641a0904055c1e170682410070039e41a090401c56287248641a090401c50e000783410070d0198320d1f8200e0c14383c3202068200e0c70003c320d0481cbcc000c83412082e971a320f0c824100709b83c5c090401c26557
  | 7, 1, 5 => 0x78b8320d1f8200ee0f04821340709819c000f08834120806303c7c1957834120770c8347f490401c50e49078641a0803869cac0f0682410072ab83c7c19620341007707aac3204068200ee0f048200e1378819c540f0c834120803b9c41e1906824100779903c32090401c26e0f0203410070a819c1e19048200e134cb83c7c192382410077
  | 7, 1, 6 => 0x641a091d81c50c00078641208003ad8e20f0682410072ab8f0320d048200e2870c8101a080381850e0f0c834120800261d120f0c834120806383c4e19068200e1a7078f81a09040300ce89078b81a090401dd120f1f034120815b83c320d04821340c7078641a9e0401c50e0f1703412084d01dc000f0c834100736b1581e4b0682410077
  | 7, 1, 7 => 0x1e03c320d0401c34e0f02864080d0401dcac0f160241007033864080d0401c182870c834120803d2850e19018101a08038a1c00192182410001431581e4506824100770c834120803bac50e0f0c834120803901c3204068200e285c38f8320d1f8200e287078f83202068200ee0007864080800031a64490c928120803b83c860d048200e557
  | 7, 1, 8 => 0x3c321f010340ec49078b81a0904041cac19048200e1314383c5c0d0482048077078101a08038680ce0f068241007031e9c000f0c834120740303c1aa4048200e067078b8320d04820d4e3c078341208039a5c1e110682410071438001e19068d4100760003c1a0904030aac0f06824114b039a5c004925024100703303c96430682410077
  | 7, 1, 9 => 0x78341208038400ce0fa70641a090401dc1e0d04820560003383c7c1902034102b70783412080381930e0f0c810100709819c1e1904822960709b8641a3fa68200e2870003d360d04820dec490c834120803b5dc1e19048200e1346b83e98300c8341207707a98080d0401c0cecb560641a090401dc00830682410074132b033030682410077
  | 7, 1, 10 => 0x796c1a090401c0ce0f0c834100715869d720f0c834120808383d561706824100772b03c3247048200ee830c834120803a65c1e1901810100709b83c320d1f8200e137608b81a090401c50e00078641a0803bcd8ac0f048200e1334b83c32040401c00287a783c3204068200ee0f0c834360803a65c000f068fc10070330f01e270203410077
  | 7, 1, 11 => 0x2483c320d1f8200ee49178641a090401dcac0f0cabc1a0903b8f0060d048200e8870c90412080384c50e0f0682410072a8a1cac0f0cb101a0803b83c321716024100773883c320d0482074e19218241007098a1c1e03068241007083a0c1e04068200e067079e432090401c26e0f08834120803855c1e0306824102b00383c3204068200e6d7
  | 7, 1, 12 => 0x7834120806019c6e0f178341208038adc1ee00c8101a0803b8f0921925024100770003c5c0d0482074c0f170101a0803955c000f0c8200e000d300032090403026286000b812080384c50c000c8341208280a181e0d0482018066138f01e2e06824101070682410070001850e3e0c8101a08038a1c5c0d048200e287738001e1906824108a6
  | 7, 1, 13 => 0x78b822090401caae00078641a09041f981e190203410074cb83c1a090401c0c5c707a88320d048200ee19088341208038a1c003c018101a0803b0001e19020200ef160789c080d0401c56e0f0c834120803d41c1e2e0682410078fb8001e7006824102b62b03c1a09040300ce0f06824100759819c1e0d048200e8803383c32090401c27047
  | 7, 1, 14 => 0x2b2d4320d048200ee00078655e0d0483181e3e0c810100709b8f01e19068fc10077078101a084d01c0ce0007865880d040318782f0c834120803b83c5c193f824101070786412082e81c26f442b0641a090401dc1e0d048200e152ab958320d1f8200e2872b03c3202068200ee0007824100c099a5a640f0c8101a0803b83c060d048200e887
  | 7, 1, 15 => 0xc83412080395450e0f0c85c1a0904031c1e1908824100709b83c5c0d048200e6f7078b82e0d048200ee19218347e08038a1c1e190110c1a0803b8001e2e06824a810607a881a090401caae3c078641a1b0401dc000f4e834100703303c320d5f8200e2870783412080381aa4e0f21834120806019c1e19a88341208063800e00d048200e286
  | 7, 2, 0 => 0xc8347e0803d5050e49078b81a0904031c7803068241007063800320d1f82018286078341208039560ae0007864040d0403181e090401c26691438005c0d1f8200e2860003c5c02068200ec0f9d834120803819c5c0d048200e1014383c320d04822a60770c8341208060a130e0f0c8349c0803819cac0f1b834120803b80146190103410076
  | 7, 2, 1 => 0x783412080381960e0f0c8358a08038a1cac1902034100714386412080385426287078341208039550ee3c5000c1a090401dc320d048200e28ab383c32a6020200e0070c96c1a090403050e0faa8641a090401dc1e0d048200e069e383c32c4068200e287001581e190202000c0f0c8347e08038adc000f0b834120800303c32030693810077
  | 7, 2, 2 => 0x1e03c5c0d0482018e0f3c864080d0401dc5c0d048200e282e3cc81e1706824100771e03c329d068200ee000c928120803ac18320d04822b0071438001e7f048200e5560786412080384caae0f06824100c030a1c1ea006824100703383c5e0d048200e5575c83c5c0d048200ee0f0cd5c1a090081dc000f0c8353c0803b03e90190682410077
  | 7, 2, 3 => 0x64080d0403050c00170101a08038a18000f110641a0903b0001e1106824100762b03c32040401c26e3c1f00c1a090401dd960f0c834120803b9581e19068e0100770785c1a090401c26e0f58834120803819e88190682410071438640841068200e287ac83c320d048200ee0f420b8320d0481dc32042183410071438641a0904030505c7
  | 7, 2, 4 => 0x78648609040000ce00078b81a09040919120f0c834120803b83c7c0d048200e06707824100709c600ce0f558641a0904031c1e19020081a0806383eb6190203410077078b9560d048200ee0f0c834123b03819c920f0b834120803b83c1a0904054180670c8241007099a450e0f068241007ad019c1e2e0682410102ab83c7c190693810077
  | 7, 2, 5 => 0x7866ba04068200ee000783412080801981e190190c120800383c335c0203410077249581a090401c0ce0f0c8101a082e81dc007117834120803b03c6019068240e0070cc2c1a090401c50e0f38034120803a15c1e191f8200e1314383c320306824760770003c330b0482000c0f0c834120806461c320d1f8200e2864383c5c193f824100c7
  | 7, 2, 6 => 0x1e03c2e0d048200ee000792c1a090401d8320d0482018285c38001e2e048200e6960003c060d0482020c0f06824100c6b819c5c0d048200e285c38641a7f04820182870c83458090401c50e000786408080604d81e19068200e1aaf39582e0d048200e28707ad432090401c26e1906824100c030a1c000f0682410072ab0b81a090401c0c287
  | 7, 2, 7 => 0x3c22090401d84c000c83410070d0a1a640f0c8b0120803b83c1a090401d04e3707865a20d0482018e0f0c83412089701dc00560c83412084ab03c3204088341007707bc8320d0482018e002b06412080a84d8ac0f47034120803b864060d04820182872483c320d0482020e2e068241007060a1c5c0306824100714383c320d0482048077
  | 7, 2, 8 => 0x786408080384c50e0d048200e0614265c3204068200e1514383c1a09040900e557078b87c0d0482056e560785c12080384dc1e2e0c834120103b83c32090403026067078f8320d048ec0ee00078b012080381981e2e048200e130339582e0d048200e1570003c8a0d048200ec00068241007348a181e270c8741a0803bab01e1906824100c7
  | 7, 2, 9 => 0x3c320d0480400c0f0c8101a0803955c1e970c834120806383c320304820181371e03c320d0482020e0f1700c12080384dc000f0c8357e0803b1581e1906938100770c8341208038a1dce0f1f064860904001c540f0c834120800380092190103410076078654c02068200ee19048200e13788a1db00f0c83412086bb8f0ac030682410077
  | 7, 2, 10 => 0x78441a090401ec2e0f01834120803b8dce23c01834120803b924ac190682410e270c8101a08038a21ce0f0c834120803c7dc7c1906824100c14383c081d068200e067170f81a090401c50e0f0b83494090401dc1a090401c26061438001e3e068241010607d801a090401c0ce0f0c83412080657dc000f0c83412081d320c1e0d0482018067
  | 7, 2, 11 => 0x3883dbc0d048200ee89078648e090401dc1e30558641a0903b8005c0d048202028607d8c32090401c26e0f390641a090401dc000f06920100703303d201901034100772483412080381850e0f17034120806155c1e700682410070338f0064306824100770786422090401caae0f0c834120803d89cac190682410154c383c320d04820567a7
  | 7, 2, 12 => 0x1e03c5c7f048200eed807834120806019e640f0c834120806383c820d048200e0670003c320d2702018d32078b81a090401dc1e1906824100c4cb83ce0030682410077078b81a090401d32e001e00c1a09040318540f06824100703383c7c193103410077078641a09045900eea3078101a0803819ce20f068241007033958322c048200e287
  | 7, 2, 13 => 0xc8341208038a130e0fb28655e0d0481dcac0f06824101503383c320d04820ba987078f832090403026e19530101a08038a1c1e2e1f024100709b83c1a0904268180670003c320d0495020c2a0780c1a090401dce20f01834120803b864080d0401c342870003c1a090081c0cc190682410073d0a1c320d5202410071438f01e191602410077
  | 7, 2, 14 => 0x2b03c320d048ec0ee00078b812080804d81eb50c8101a0803b8641a090401c5135707a6c1a09040300ce49078f81a09040adc920f0c834120103b8641a090401c202871e03412080381850e0f0c8101a0803aa9c920f048200e130338641a09040ac002870003c060d048040ec000c834120803b358320d0482262071439581e190b03410077
  | 7, 2, 15 => 0x2b0641a090401d60e0f1f1c01a090401dc000f0c834d6080631581e190682410e2744ad4320d048200ee002b064080d0405581e19048200e133d383c320d270200e28707a6c060d0482018e79068241007030a1cac0f0c90c12080038f01ef2068241007707aac1a090401c56e0007864ca0d0401d81e0d048200e06b33864b60d048200e287
  | 7, 3, 0 => 0x682410071581850e3c07824100709819c920f0c8346a0803b83c330702034100770c9b01a090401c50e0f17834120803841c1e2e180641a0903b958320d04820182870003c6e0d048200ec0f0c824100709a61cac2e0682410071438641a090401d102870c83412080385530e0f170641a09041f9d720f0c834120803b83c32a6020200e137
  | 7, 3, 1 => 0x18341208038ac50e0d250241007030a1c780f01824100709b95a76190682410157078b81a090401ceee00078641a091d83181f670ca741a0803b9581e17020341007707864080d040300ce0f1806406090384dc000f38034120808303c5c04068200e0671e03c7c0d0482056e00560341208038198780f0c834120103b8001e191f8200e136
  | 7, 3, 2 => 0x171041a090401c50e0f06824100703321c5c4306824100714383cf21906824100c70c8353c08038a170e0f0c834120808155c1e2e3c834120803b83412082e81c0c2870786406040682018e0f0cda4080d0401dce22e068241007143958320d048202a067079142e0d048200ee0f048200e1334ca9c1e2e018101a0803b8641a090401ed0287
  | 7, 3, 3 => 0x883412080381850ea307864080803801dde0f06824100734b800783001834120760782410071584c0ce560c824100709c61c002e06824100c1430001e1906824102462b03c32090403026e56078b812080384ded40f0c8349c0803b83d561906824100770c9041a090403050e5607864080d04295c00194e8341007143064860d0482018287
  | 7, 3, 4 => 0x3883c5c090401c26e00078641a380401d8000f18034120703303ede1906824100770003c5c0d049500ec196f0341208038a1c1e1906824760714383c06090401c561370786482090401c00e0fb7034120803819c1e1906824100729383c1b6d048200e0679d8641a090401c50e0f51034120803819c1f6c06824100703383ed6300c83412077
  | 7, 3, 5 => 0x78b87c04068200ee0f3c834120803a65c1e1906824105d06383c5c7f048200e5571f0341208038ac50e00078341208121558920f25024100703383c5c0d04820ba07707834120803b5c0ceef0786412080384dc00560b83412080ab03c6019068240e1370786486090400050e0f4d8341208039e9c1e19048200e134138f158190682410077
  | 7, 3, 6 => 0x2b0f8320d048202ae0007a40080d0401d8920f020341007033a80320d048200e2874183c1a090401d04e3c0c80c12080384dc1e1968834120803b8001e2e04820181362483c6019068240ee0007834120803a1581e0d04820000c03383c7c1902034100c7078641a08038680ce0001834120803a658ac0f38034120803b8641a090401c50b07
  | 7, 3, 7 => 0x78341208b881c0ce5607864082c0401dc1e2e08834120803b8001e1902034101c60785c1a2c048200ee0f9d86412080384dcac0f0c83412085938001e2e020341010607846e00d048200ef2c078b81a090401dc1e0d04820186f03383c320d0401c181a70c8347e080380050e0f0c80c1a0803869c1e11048200e130338641abf0401c505c7
  | 7, 3, 8 => 0x1e03c6019068240ee0007a381a090401d8000f38034120806303c32090401c26b0707a585c0d048200ee0f0c8347e0803971c1e1906824100789b83c32090401c26b8707864080d0401cf4e0f138101a0803819c00170682410071431581ece1602410077078f83204520200ee0f0cb7812080384dc1e1908834120806383c5e0d048200e067
  | 7, 3, 9 => 0x78c03203020340ee0f048200e1303155c1e2e06824101003386412080384e30287388b85e0d048200ee3c078101a0803819c1e1904820181314383d4019048200e137078641a090426800e0f51064860904001c1e2e048200e131438641a09040541828707864080d0401d30e1906824100c14321db0190682410074c38b81a090401c2a287
  | 7, 3, 10 => 0x641a090404050d73078641a090081dc000f0ca981a0852b03c33460682410077078b8060d0482020e000785c12080384d81e3e0c83410070d3a885c0d048200e2871e03c0604068200ee0007a881a090404181e1906824100c2ab8003253068200e2868c83c320d048200ee490c928120803819c1f720c834120803b92432de2502410077
  | 7, 3, 11 => 0x79c01a090401c50e56078b8080d0401dcac1920834120803b8641a0904031ae287078641a0904032eae0f06824100778819db00f068241007033a24780306824100779903c320d048200ee0f4d8641a09041bdc000f0c8341007543000ac191602410156078641a090401d32e490c928120803ac1c1f740c834120803b83c7c0d048200e697
  | 7, 3, 12 => 0x78641a3f0401c18e000c83412080aa618ac0f0b8b0120803b8001e0d048200ead6078641a3f0401d70e49078441a090401dc1e198a8101a0803ba241e0d048200e0672b03c329c160200ee0f0c834fe3f0401dc1e04068200e2b0338641b76048200e287078641a3f0401c0ce5607864080d04031c00790682410075c30001eab06824102b6
  | 7, 3, 13 => 0x78b81a3f0401c50e00078641a0803bb585c2f068241007143be41e1906824100770003c32090404026c71078b8080d0401dc1e7906824100715b83c32ff06824100770003c0808038000cc00078bc1a0904041892560c824100709b9c41e195b0241007707a885c090401c26e0f4d834120803819d460f0c8081a0803b83c0604068200e2b7
  | 7, 3, 14 => 0x78641a3fa48200ee0f0c824100c6b84dc1e3e5a834120815b83c5c3e068241010707ddc3204068200ee0f170641a09040e9e640f25834120803b83d36030682410077a203c320d0482018e0007864b609042c981e1904821140709b800322c048200e286000b8fe090401c50c2e0c8241007098a1c1e19068fc100c14383c3204068200e827
  | 7, 3, 15 => 0x1e03c220d048200ee19b00341208038a1c1e0408834100703383c320904030266970c834120803b8c50e19298101a08038a1c7819018101a0803b83ef00d048200e067248f8324a048200ee00078b8080d0403181e19048200e135eb83d6a1906824100c7079c0320d0482056e19068241007610a1c1e170682410074c383c5cb50682410077
  | 7, 4, 0 => 0x78641a090452c0ee0f0c928120803ac1c1e270c810100700383c32de020341007707866f2c4068200ee19020741a08038a1c1e1906824100746b801920d048200e286001585c0d048202ac0f9d864080d0401dcac0f0682410000338001e190b034100760783412089701c0ce490c83412082e81dc920f0682410072ab958320d048200e287
  | 7, 4, 1 => 0x388641a090401c50e0f0c8101a0803ac1cac0f06824100734b83c337c020341007707864080d0401d70e0f1f0641a3f0401dc1e194e83410070339581e19068200e1a7bd83c320d048200ee00078641a440401d8e01906824100714383c5c2f048200e137003c81a090401c50c490792c1a090401dc1e0d04821fc0c033866f40d048200e287
  | 7, 4, 2 => 0x78b83202068200ee001f0341208158a1800190682402071430001e19068240e4f60002410070981850c0f0c8101a08060a1c1ea00c8101a0803bb60320d0482018287078b8080d0401c50e560785c1a0904031c1f7d0c8349c0803b8f01e19020200e007078b81a09040300ce2a0c8341208038a1c1e2e0c8341254083a8c3204068200e287
  | 7, 4, 3 => 0x2483c320d0482074e00078641a08060699361906824100c1438001e2e068200e1a62486412080384c50e000785c080d0401d81e19068241007bf38001e190216c100c6078641a0904000dee0f0c85c1a0904001c1e1906824100782383c320d1fd341007707864860d0401c34e0f1700c1a0904031c780f0682410072ab8b8320d1f8200e287
  | 7, 4, 4 => 0x786458090401d30e0f0c9fc120803955c1e1920824100709b9581e2e06824101070003c320d04dfc0ec0007abc1a09038198000f6203410070330a81e19048200e1375183c32040401c26e0f068241007b0819ce20f0c824100709b8001e0d04820186963883c5e0d048200ee00078641a092a01d81ec117034120803b8f0060d048200e007
  | 7, 4, 5 => 0x9603c320d048200ee0f06824100c09819c92560c8101a0803b83d442e0203410077078341208062c80ce5607864120803a35cac0f0c824101509b83c7c194e83410077078b8e00d0482020e0f0ce00080d0401dc1e0d048200e2b2ab8001e1906824105060003c7c09040ac26c000786412010384d81e2e068241007773924ac192502410077
  | 7, 4, 6 => 0x2b03c320d1f8200ee1906824100014171c1e19068200e1a14383c1a09042680ee3738924324a048200ee00068fc1007030a18000f0c87c080d03b0f01e1906824103a70003c040d0401c0cc2e0c8101a08038a1c1e191682410074c3d38320d048200e2870003c32040682020c0f170f81a0904031ce20f1703412080838f032090401c26287
  | 7, 4, 7 => 0x248641a3f0401c50e4907864040d0401dc780f0c91c120803b9581e1916024100c7078b8320d0482048e3c078241007099a5cac0f170b0120803b83c1208a581c266973c86412080384c50e0fc08641a090401dc1e1902034100c6bbb2c1e700682410077078341208039a450e4907834120806019c320d1f8200e1314383c2e0d048200e0c7
  | 7, 4, 8 => 0x7864860d1f8200ee0f0cca41a090401dc1e2e530101a0803b83c320d048202006707aac320d0482000e0f0c8101a0806069ce22f0c834120803b8f01e195783412077078441a090401caae0f0c8341208061e9c780f0cb101a0803b83c5c0d048200e7a79603c1a090401caae0f1f0341208159e9c1e2e1f290120803b800921925024100c6
  | 7, 4, 9 => 0x78b81a0904090aae3c07834120806019c000f170347e0803b034120803818505c7510641a090401c50e0f0ce08080d0401dc1e2e06824100c3f383c080d0401c0d147078641a090403130e0f17034120803a61c1e190682410072ab83c4e190103410077078641a080385434e0f170bc080d0401dc1e19530101a080638641208038ac26287
  | 7, 4, 10 => 0xc824105d0384c50e0f170341208080a1c78ab01834120803b83da02e0682410077078641a3f0401ea8e1906824100714615c1e300c80c1a090638006019068240e28607867089d068200ef8307864080d0401dc1e2e1800c1a0903bccc1e1906824100c70cdb81a090401c50e00078641a3f0403181eb506824100715b83c32030682410107
  | 7, 4, 11 => 0x2b03d9c0d048200ee0f55834120803819cac0f0ca741a0803b83c0802068200e0672b2b0322c048200ee19068241000060a1c1e0d048200e06c3383c32090401e30f170682410070320850e3c0780c1a0904031c000f0c824108a09b0f0320d1f8200e287000101a080381850c0f0c834120803dd5c780f0c8081a0803b83c7c170682410077
  | 7, 4, 12 => 0x7866200d0482018e00078641a0803a4d81ea20c824100709b8641a0904030de2870003c5c0d04820d4c56078b81a0904031c0019018081a0803b03c1a090401e3006724864080d0401c50e0f0c8b0120803819c1e450c834120803b83c32090401c26e17249582e0d048200ee19068241007348a1c78b50c834120803b8f01e193283410077
  | 7, 4, 13 => 0x7864120803b5c26e19068fc1007158a1c1e1901034100715b8001e040401c2606613864080d0401c50e0f06824100771019c1e19021041a0803b83c5c8e06824100771e00c1ab6048200ee00078c032090384d81e0d048200e0629383c320316024100770790c1208038000ce2a07864080d0401dce20f0c8101a0803b83c1a09040ac18067
  | 7, 4, 14 => 0xf01a090401dc2c0f0c834120806209ce20f17034120806383c5c0d048200e827068241007030a170e5607864982c0481dc1e11048200e1334b8001e3e02034102b6069fc12080381850e0f0ca981a0803869c000f0c8101a0103b03c12080384c0c8270780c1a09040ac18e0f0c8341208064e1c1e3e0c834120808383c1a4a0482018067
  | 7, 4, 15 => 0x3c5c11048200ec000785c58090401d81f3d79034120803b83c320d240200e0671e064080d0401c50e00078640408038018001906a78100714303d442e06824101070003c329d0682018d8707864080d0401dc1ef2068241007033a0c320d048200e2870682410070601850e0f06ad8120803819cac0f0c8101a080ab80c1a090401c0c287
  | 7, 5, 0 => 0x78ba760d048200ee56078882e0d0481dc1e3e0c834120844383c220d04820180675603c1a090401c0ce0f0ce201a0904031c1e2f0c824100709b8f0320306824100c744958320d048202ae0f0c8347e0803b21c782e01834120803b83c335d0103410077078641208061bc26e0f79034120803ab5cac0f06824100710b8b8320d0482020287
  | 7, 5, 1 => 0x441a090401c50c0f1f06458090401dc1e2e1f1fc120803b8000a19020341007607865bc0d0482018e0f02034100752819c1e2e06824100703383eaa19048200e137078b9bc0d048200ee0fb8034120803819c1f890c834120803b9581e194e03410077000641a090401c80c0f9d8641a0904031c1e270c810100709b9e43204068200e287
  | 7, 5, 2 => 0x78b85e0d0482020e19020341007158a1c1e1906824100c5838f01e19020200e1370c83412084d01c50e0f17034120803ac1c1e2e01834120803b83c320d0482018b870c80c0802068200ee830786412080384dc000f0c810102b00303c5c0d048200eb870782410070604c0ce0f01824100709819c320d048200ef1143b60320d048200e287
  | 7, 5, 3 => 0x78645a0d048200ee2a0785c1a090401dc78030682410074cb83d401906824100c70789c32040682038e0f170341208060a1c1e2e50034120803ba24320d048200e2870003c32042d8200ec3e068241007030a1c003c17834120803b0001e2e3f82410106078b832090404026e0f06824109a00019c1e1902034100731b924ac191602410077
  | 7, 5, 4 => 0x7cfc5c0d048200ee56078641a0904041c1f630c834120803b83c1a09046280e067248641a090401d30e0f068241007159e9c000f06824109a71b03de43e06824100771e03c328f068200ee1902034105d038a1c1e2e06824100763b83c320d04820deb270006408080380050c0f420b85e0d0481dc1e1721834120803ba6c320d048200e287
  | 7, 5, 5 => 0x560641a090401c0ce0f0c824109a0384de820f17034120803b83c320d048200f8b7078641a090401ddce560785c1a0904055c1e370c834120803b83c320d0401c353a79903c1a090401c0ce3c0183412080384dc000f06938100703303c320d1a8200eb070003412080395450c000785c1a090403181e0d048200e064cb8001e11048200e136
  | 7, 5, 6 => 0x3883c320d0482020e0f0c824100c09c61c1f15020341007033958320d048200028707a883204068200ee0f1f0641a090081df180f0c834120803ba241e19048200e13707834120803ac80ce0f1f024100709819c000f72834120803b0f0920306824100770780c1a090401d32e0f380641a0904041c337806824100714383c3204068200ee17
  | 7, 5, 7 => 0x3c331e068200ec2e0c8341208060a1cac0f171fc120803b83c2e0d048200e2870003c12080384caac492b0641a0904031c1ea2170341208063924ac2e0682410077078101a080381904e0f0c8101a0803b5ddf20f0682410070339581e19068241088707e34320d048200ee00078c032040681d9581901834120803b83c7c1906824100c7
  | 7, 5, 8 => 0xd048200e06718a1c1e1902034100c37b8001e19048200e8d62b03c1a090401ca4e0007a105c0d0481d81e7c0c834120803b83c320d048200e7a7078b81a0904031aee0d048200e06610a1c001906afc10071436381e190203410077
  | 8, 0, 0 => 0x78f8320d048200e1582b03c32430682410078000641a090401c002871e1241e190682410078078641a090401c18d78000f01e0306824100770003c325b06824100770003c601901834120771e03c320d048200e138000001e19068fc100760003c320d048200e107000f01e0d048200e0670003c320d04820560070003c320d048200e987078f8320d048200e2880003c32a60203410077
  | 8, 0, 1 => 0x1e2e06824100c6000001e194e83410076078b8320d048200e5580003c324306824100c70003c5c4306824100770003c320d048200e827001c41e2e06824100772483c320d048200e2b80003c060d048200e2b70003c1a4a048200e06707a887c1906824100780003c320d048200e5c70003c1a090401c56067001581e1906824100c7001581e2e06824100770003c320d048200e887
  | 8, 0, 2 => 0x1e1706824100760003c320d04820182870003d401906824100770003c5c0d048200e2872b03c320d048200e1581e03c320d25024100780003c320d048200eb0707864860d048200e2880003c7c0d048200e2b70003c320d048200eb871e03c320d048200e2b80003c32de06824100770003e761906824100770003c220d048200e067000f0320306824100772b03c320d048200e288
  | 8, 0, 3 => 0x1e191602410076000001e2e3f824100760003c5c19048200e1370003c5c2f0682410077078641a090401c00068078641a090401c50c880003c320d0482018d77000b8320d048200e287000001e19068241010600124ac1906824100770003d442e06824100774483c7c19068241007807a88324306824100780003c32090401c271870003c320d048202a0c70003c5c0d048200e157
  | 8, 0, 4 => 0x3c32410682410077000a81e1906824100770028c1e190203410077001c41e19068241007700124320d048200e2870003ce0190682410077000001ef206824100760003c337a0682410077449581e1906824100780003c32040e83410077000641a090401c26287078641a090401c186f80003c336006824100770003c320d048200ee37000001a090401c0c28607864060d048200e008
  | 8, 0, 5 => 0x3c5c1902034100770000158190682410076000641a090401c56287000f01e19048200e13707aac32030682410078001e4320d048200e2870003d361906824100c7000f0320d048200e287001241e19048200e137001581e190682410157078f8320d048200e008078b8320d048200e108000001e3e06824102b6000001e190682402076000001e090401c26066003601e1906824100c7
  | 8, 0, 6 => 0x3c1a090401c0c8270003c320d048200ed77000001e04068200e066000001e300c83412076078b8320d048200e0c8078b8320306824100780003c336e06824100770003d441906824100770003c336c06824100772b03c32170682410078078b8320d048200e0680003c320d048200ee170003c32090401c561372b03c320d048200e008000641a09041740e287000641a4a048200e287
  | 8, 0, 7 => 0x2483c32de0682410078078641a090401c002880020c1e1906824100770003c1a090401c180670003c060d048200e067078b87c1906824100780003c1a7f048200e067078641a090401c260680003c4e1902034100771e03c320d048200e8880003c5e1906824100770003c320d04820186f7001241e1902034100770003c320d048200e6970003c320d04820000c7001241e192502410077
  | 8, 0, 8 => 0x2241e1906824100770003c7c0d048200e0671e03c320d3f824100780003c3204068200e2b70003c320d04821340771e03c320d048200e0680003c320d048200ef17003601e190682410077000001e1106824100762483c320d048200eb082483c320d048200e0c82483c320306824100780003c5c190682410107000f01e19020341007707864060d048200e1382483c320d048200e068
  | 8, 0, 9 => 0x3c1a090401c0cc270003c5c1906824100c71e03c7c190682410078078b8324306824100783883c5c190682410078078641a4a048200e068001581e1906824100070003c337806824100772b03c5c190682410078000001e0d048200e5562483c7c190682410078000001e19020200e0060003d361906824100771e03c320d048200e0c8078f8320d048200e1381e03c32030682410078
  | 8, 0, 10 => 0x389241e190682410078000001e0d04820180660003c860d048200e067078f8320d2502410078078b8320d048200e288000001e195783412076000001e1962034100769903c32430682410078249581e190682410078078f8320d048200e2b8000001e090401c266962b03c320d048200e138001581e0d048200e0670003c1a090401c0ce370000032090401c26286991581e190682410078
  | 8, 0, 11 => 0x78641a090401c262881e03c324306824100780003c1a090401c0c28707a885c190682410078388f01e190682410078001241e1906824100c7078b8320d048200e158001241e2e06824100771e1581e19068241007800000320d1f8200e286000001e1901034100762483c324306824100780003c320d04820181370003c320d048200e6f70003c321706824100770003c320d0482018b27
  | 8, 0, 12 => 0x3c5c0d048200e2b70003c320d048040e2b70003c320d048200f1870003c5c193f82410077078b85e1906824100780003d561906824100770003c320401034100771503c320d048200e2b80003c1a090401c2a067000003204068200e2862b03c320d25024100782483c320d048200e288000f01e1906824100c7000641a090401c505c7000f01e2e06824100772b03c320d048200e2b8
  | 8, 0, 13 => 0x1e03c320d048200e1580003c320d048200efe70003de4190682410077000641a090401c18287078f96a19068241007800064060d048200e287000641a090401c50b87000641a7f048200e2870003c320d25024100c7000001e19020200e1360003c320d048200ee27000641a090401c0c2870003c3243048200e0071e03c320d048200e2880003c320d04820560c72483c320d048200e158
  | 8, 0, 14 => 0x3c7c19048200e1370003c1a09042680e067004c81e190682410077000001e1906938100760003c320d048200e99700000780306824100760003c5c0d048200e557000f8320d048200e2870020c1e0d048200e0670003c32090401c181370003c3203048200e1370003c3204068200ea570003c7c1906824102b70003c32090401c26067002b01e190682410077078641a090401c56288
  | 8, 0, 15 => 0x3c320d048200f8f700064820d048200e28700064860d048200e2870003cf21906824100770003c3204068200e0c70003c32030203410077000001e1921824100060003c320d048200eeb7448f01e190682410078000001e190682476076078641a090401c0c8280003c3204068200e06700158320d048200e287078f8320d048200e7a8078f8320d52024100782b03c320d1602410078
  | 8, 1, 0 => 0x78f8320d048200e0682b03c320d048200e9880003c3211068241007707a8032030682410078000001e190482018136000001e2e048200e1360003c1a090401c000670003c7c19020341007707864060d048200e0c80003c320d04820ba0770003c3243048200e137078641a090401c1806800000320d0482018286000005c0d048200e286001581e19048200e13700158320d048200e157
  | 8, 1, 1 => 0x3c320d1f8200e287078641a090401c0cc280003c320d048200e957001581e1902034100770003c32090401c2a1370003c325b06824100c70003c5c0d048200e1070003c320d048200e5571e03c320d048200e008078f8320d048200e0c8078f8320306824100780003c32090401c26287000641a090401c2a287000641a090401c50c87078f8320d3f82410078000001e700682410076
  | 8, 1, 2 => 0x78641a090401c505c80003c330b068241007707864860d048200e06800000ac1906824101562483c320d048200ee282b03c320d048200e0c82b03c320306824100780003c32090401c26697000001e1902034100c62b03c320d3f82410078000001e2e02034100760003d6a1906824100772b03c320d048200e068078641a090401c0ce38005101e1906824100770003c32042183410077
  | 8, 1, 3 => 0x78641a090401c0c2880003c3204068200e157000001e0d048200e696000001e19068200e1a61e03c320d5b024100782b03c7c1906824100782483c5c1906824100780003c320306824100c70003c5c0d048200e0c70003c5c0306824100770003c320d3f824100c70003c3204068200e2870786406430682410078001581e1706824100770003c320d04820180670003c5c0d048200e067
  | 8, 1, 4 => 0x92192502410076001581e191602410077000001e2e0682410106078641a090401c2a068001241e0d048200e06707cec320d048200e1580003c7c1906824100c7991241e1906824100780003c5c3e06824100770003c1a090401c26067078641a090401c182881e03c5c190682410078078f832430682410078078641a090401c50b88078641a7f048200e2880003c32090401c26f17
  | 8, 1, 5 => 0x1e03c320d048200e9980003c3204068200e1a70003c320d048200e7a7078b8320d048200e2b8
  | 9, 0, 0 => 0x78641a090401c26e000783412080381981e2e0c834120803b83c320d048200e007078641a090401c2ae0f0c8341208038a1c000f0c83412080630001e2e068241007607864860d048200ee56078641a090401dc1e3e0c834120803b83c320d048200e0c707864060d048200ee0f0c834fe090401dc1e190682410070338001e190203410076
  | 9, 0, 1 => 0xf0c824100709b000320d048200e286078641a4a048200ee0f0c8341208038adc780f0c834120803b9241e190682410077
  | 10, 0, 0 => 0x1e190682410076
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe4ff624c6c93ce000fd7c0000fffffffff8000580000fc0fd03ffa4fff8fff028000580000fc0fd0000000000ffcab824c7c9208fc0fd024c249208
  | 0, 1 => 0xffffffc00580000fe4021e4c6c6c31fc0fd03fc24fe0801b009db3936c31000fd7fffa70000fc0fd00038301f7cc0cc038f80e3f0ab8ab8248709208
  | 0, 2 => 0xfff02824c7c0000fc0fd024c2493c8fe4ff6000480000fff02800058ffff03f02fc03db01f7fdbfd9e4fb79239fc0fd7ffc24fffffe4ff024c6c9208
  | 0, 3 => 0xff8ff8248709208fc0fd7c0000fffffc00003ffa40000fe4ff024c6c93c8cc0cc038f80ffff03f02fc005b0007fff0283ffff0000fe4ff61b3cb6c31
  | 0, 4 => 0xfffff83fffffff801b009e4c3493cefc0007ffc2401f7fe4ff7e4c6c93fffc0fd0000030007fffab824c7c9208000fd7db383ffff000007fffa7fe08
  | 0, 5 => 0xfffff8000580000fffff83fffffe08fc0fd03ffa7fe39fc0fd024c249208fe402024c6c0000ffffffe4c7c0000003547db3836df70000003ffa7ffff
  | 0, 6 => 0xfff0283ffff6c31fdbfd9e4c3793c9cc0cc038f83e3f7fc0fd038f83e3f7fffff80005801f7fc0007fffa4000701bfde1b39393cefffab8248789208
  | 0, 7 => 0xcc0cc03ffa7fffffffffe3ffff93cecc0cc0000000000fffffffffff0000ff8ff824c749208fe4ff624c6c9208fe4ff1e4c6c9239cc0cc03bf83eff1
  | 0, 8 => 0xfc0fd03fc249208fc0fd03cfa4fff8fffff83fc7cfe08fc0fd0000000000fe4ff63fc6cffcefffce83fffffe08fc0fd03ffa7ffff0000001b3836df7
  | 0, 9 => 0x7007db38b6df7fc0fd03cfa4f3f8cc0cc03ffa7fff8ff8ff824c749208fff0283fc7c0000fc0fd0000000000ffffffffc7cfe08cc0fd038f80fff8
  | 0, 10 => 0xfc0fd03fc24fe08ffffffe4c7c93ce000007c000001f7ffcff824c7c9208fc0fd03ffa7ffff000fd7c000093cefc0fd03cfa4f3fefc0fd024c2493ce
  | 0, 11 => 0xabfab8248789208000547db7876df7fe4ff63ffefffff00000024c2493cefdbfd9fffb7fe39fff0283ffff6c30cc0cc024c2493ceffffffe4c7c93ce
  | 0, 12 => 0xcc0cc03cfa4e3f033f02fc707f0007fc0fd03ffa40000cc0cc03fc24fe08000000000030007fc0fd03ffa4f3f8fe4ff7e4c6c93cefc0fd7e4c24ffff
  | 0, 13 => 0x1b0081b3930000fff0283ffff003103f02fc00580000fc0fd03fc24ffcecc0cc03bf80eff001b00fdb3936df703f028003db0000fffff83fc7ffe08
  | 0, 14 => 0x7fffa7ffff33f33fc305b0c01fff02824c7c0000fc0fd000000fff8fc0fd03ffa7fff8fffff824c7c9208ffffffffffffe08fffff83ffff9208
  | 0, 15 => 0xfc00003fc24000001b0081b3936c00ffffffffc7cfe08fffffe3fc7c920803f028000580000000001c00006c31fff0283fffffffffffffe24c7c93ce
  | 1, 0 => 0x60000001c6fc00003fc24fe08000007c00006df7fffff8248789208ffffffc0058ffff000fd7c00000000ab8ab824c749208007007db78f6df7
  | 1, 1 => 0xfc0fd03ffa4e3f0fffff824c7c920803f02fc005801c603f02fc005b0000fc0fd03ffa7fff9ffffffe4c7c93cefffffffffff93cefe4ff624c6c0000
  | 1, 2 => 0xfff0283ffff6c00fffffe00058000001b009fffb7fffffc0fd7e4c2493ce03f02ffffffffff0000001b383fffffffff824c7c9208fffff83ffff0000
  | 1, 3 => 0xfc0cc03ffa7e3f0cc0cc03ffa7e3f0fc0fd038f80e3f0fc0fd03cfa4f3f8fff029fffff6c31fe4ff7e4c6cffff00000000000ffff0000001b3836c31
  | 1, 4 => 0xfc0fd038f80fff8fe4ff63ffecfffefc0fd024c2493c8fc0fd03fc249208ffffffffffcfff8fffffe3ffffffcefffff83fffffe39fffff83fc7cfe08
  | 1, 5 => 0xff8ff8248709208fc0fd63fc24ffce000007c0000ffffffffffe4c7c9208fffffe24c7c93ce01b009c00130001fc0fd03fc24fe3903f33fc005b1c0f
  | 1, 6 => 0xcc0cc038f83e3f1fc0fd03fc240000fffffe0005800000000001b3836c31fc0fd024c24fe080000001b0006c00fc0fd7ffc24fe080000000038301f7
  | 1, 7 => 0xcc0cc03cfa4f3fefe4ff7e4c6c93cf03f02fc03db0000fffff8248789208fc0fd03ffa4fff8fffff824c7c9208ffffffe4c7c92080000003ffa70000
  | 1, 8 => 0x1f733f33fc00581c0fcc0cc03ffa4fff8fc0cc03ffa4e3f00000000038301f7000fd000000fe08fffff83fffffffffc0fd024c2493ce
  | 1, 9 => 0xcc0cc038f80e3f7fffff83ffff9208fc0fd03ffa7ffff007007db78f6df7fffffffffff920803f02fc00580006fff0283fffffe080000003fc24fe08
  | 1, 10 => 0x1b009c00100000fc0cc03ffa4fff8000007c0000ffffab8ab824c749208fffff824c7c9208000007db3836df7fdbfd9ffc34fe08fffffe24c7c93ce
  | 1, 11 => 0xcc0cc03cfa4f3f8fff0283fc7c0000cc0fd0000000000003007db3836df7fff02800058000003f02fc03db01c60000001b3806c30ffffffdb3db6c31
  | 1, 12 => 0x3f02fdb3db6df7cc0cc03ffa7f3fefc0fd7c0000ffffffc02824c7c0000000fd60000093cefe4ff624c6c9208000fd7fffa7fffffffff83fffcfff8
  | 1, 13 => 0xffffffc03db00000000003ffa7fe0803f02fc707f1c0ffff0283fffc000001b009c03930031cc0cc03ffa4fffe000fd7c0000ffcecc0cc03bf83eff7
  | 1, 14 => 0xfc0fd7e4c24fffffc0fd7ffc24ffceab8ff8248709208fc0fd03ffa4ffff03f02fc305b0c07fffff83ffff00000240260004801c6000007db7876df7
  | 1, 15 => 0xfc0fd1ffc24fe3901bfdfdb393ffff000fd7c000001f701b009db3936c00fc0fd024c24920833f33fc407f100fffffffc005893ceabbab8248709208
  | 2, 0 => 0xfff0283fffc0000cc0cc038f80eff1000007c0000000003f02e003db01c6fff02824c7c0000cc0cc03bf83ffffffffffc00580007cc0cc038f83ffff
  | 2, 1 => 0x7c000001c60000003ffa4fff8fffff824c7c0000000fd7db000fffffe4ff03fc6cfe08fff0283ffff9208fc0fd03ffa4fffe000fd7c000093ff
  | 2, 2 => 0xfd7ffc24ffff03f02fdb3db6c31fc0fd7fffa4ffff000fd000000fff8000001db3836c310000003ffa7fff8fe4ff624c6c93fffdbfd83ffb7fe08
  | 2, 3 => 0x1c00000031fc0cc0000000000fffff8248789208000007c038301f7fffffe00058000001b0081b3936c30ffffffc005801c603f02fc00580000
  | 2, 4 => 0x7fffa7fffffffff83fffffe08fe4ff024c6c93cecc0fd038f80f3f8fffff8000580000000007c00000007cc0cc03ffa70000ffffffc00589208
  | 2, 5 => 0x33f33fc005b0007fe4ff7e4c6c93ceffc02824c7c0000ffffffc005801f7fffab824c7c920803f028000580000fc0fd03fc24fffffe4ff63fc6cfe0e
  | 2, 6 => 0xffffffffc7c0000ffffffc0058fe080000003ffa793ce00000024c249208ffffffdb3db0000ffffffffc7cffcefe4ff63ffef93ceffffffe4c7c9208
  | 2, 7 => 0xfffffe3fffffe08ffcffe24c7c93cefffffe3ffff93ce000fd7c0000fe08fffffe3ffff000003f0280005b0000ffffffdb0586c0001b009db0106c00
  | 2, 8 => 0xfff029c00580000fc0fd03ffa7fe0800000000383ffffffffffffc7c0000fff0281b3db0000ffffffffffce3f0fffffffffffffcefffff83ffff9208
  | 2, 9 => 0xffffffe4c7c93c8fff0283ffff93cecc0cc03fc24fe08fffff83fc7cfe08fffffe24fff93cefe40203ffef0000cc00003ffa70000fff029fffff0000
  | 2, 10 => 0xffcff83fc7cfe0800000024c240000fff02e3ffff01c6cc0cc024c2493cefe4ff624c6cffff000fd0000009208fdbfd9c00100000000000000006c31
  | 2, 11 => 0x1b008000100000024026000480006fe4ff624c6c93cefe4ff6000480000fffffe3fffffffefe4ff60004893ceffffffffc7cfe08fe4ff63fc6cffce
  | 2, 12 => 0xfffff83ffffe3f0000fd6000000000fffff83ffff9208fe4ff624fef93fffff02ffffff0000000007c038301f7fc0fd624c2493cefe4ff624c6c93ce
  | 2, 13 => 0xfffffe3fc7c93cefe4ff63fc6c93cefc0fd000000fe08fe4ff6000480000fffffe24c7c93cefffffffcffcf3f8fe4ff63ffecfff8fe402024c6c93ce
  | 2, 14 => 0xfffff83ffff93c8fc00003ffa7000001b009db3930000fffffe3ffff0000ffffffe4c7c9208fffffe3fc7cfe08fe4ff624c6cffcefc0fd7c00000000
  | 2, 15 => 0xffcab8248789208000000003830031fffff83fffff3f8fe4ff63ffec93ceffffffffc7c93cefe40203fc6c0000fe4ff63ffecf3fefe4ff63fc6cfe08
  | 3, 0 => 0xffffffffffcfffe000fd600000ffce0000003fc24ffcefe4ff63cfecf3feffffffffffffff8fe40203ffec0000fffffe3ffff9208fe4ff03ffecfff8
  | 3, 1 => 0xfe4020000480000ffffffffffc0000fff0283ffff01f7ffffffc00586c31000001c0000fffffe4ff7c00480000fffffe3fc7cffcefdb0083ffb70000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe40f600ced03ce000fffc0000ff7bffffc5922004920ffffc5bff80fff0fff000122000000ffffc5922004920afcaba6ddffb6df000000000000000
  | 0, 1 => 0xffffffd220049200e4f09c0cedfcb5f12f013f000fc00f1bf09ff312fc31000fffeddff49a4f12f0112dff4adfcedcc4b8f80e3f0ab8aba6d972b65b
  | 0, 2 => 0xfff00012eed0084ffffc592e804be00e40f6000000100fff00012200b65b0ed0fec0fff03ff009008c03120031f12fffff000ff7b0e400000ced0084
  | 0, 3 => 0xffffffffb72ff7bffffffd2200ff7bfff0003ff8000800e40c400ced03c4cedcc4b8f80f7fb00003a4007f000ffff0003ffff00840e40f62d112b511
  | 0, 4 => 0xffffc5bfffffff4f1bf09d2eed4aeef120feff000037b0e40fec0ced03ffffffc59227f492ffffaba7ffffb6df000fffed112ff7b0000feeddffb5a4
  | 0, 5 => 0xffff01122004800ffff013fffffc84f12f013f112fc11f12f011200048000e400000ced0084ffffffd2eed49a45035459220049200000002ddffb6df
  | 0, 6 => 0xfff0003ffffb4950e40cc40c9203c1cedcc4b8fffe3ffffffc5bafffebffffff01122004a5bfff03a7ff80008bf1b0f63f312034afffaba7fb72b65b
  | 0, 7 => 0xcedcc4bdffff7fffff0f63ffff03ceffffc5922004920fffffffffff49a4ab8aba6d972b65b0e40f600ced01840e4008c0ced00b5cedcc4bdf92f7f1
  | 0, 8 => 0xf12f013f0004800cedfc5b8f80fff0ffff013feedfc84cedcc4902004120ff6ff73fcedffcefffc003fffff484f12f013fdfffedf0000002ddffb6df
  | 0, 9 => 0x5475459268d49a4cedcc4b8f80e3f0cedcc4bdffff7f4fbafbb7f972fe5bfff0003feed0084f12f01120004800ffffffff200fd20cedfc5b8f80fff0
  | 0, 10 => 0x2d000b400ffffffd2eed4bee0000fec0000037bafcaba6ddffb6dfffffc5bffffffff000fffc00004b6acedcc4b8fede3fe00000000ced02ce
  | 0, 11 => 0xafdaba6db72b65b0005458048d49a40e40f62ddffb7df00000000ced02cef1bf09ff312fc31ffff01bfffffcb4cedcc490eed43ee0e40fe40ced03ce
  | 0, 12 => 0xcedcc4b8fede3f431203a4707f000fffffc5bff8049a0cedcc4bd200f5200000000007f000ffffcc4bff80e3f00e40fec0ced03eef12fffd2000ff7b
  | 0, 13 => 0xf1b0003f3120000fff0003ffff009500003a400000000f12f013fcedfeceffffc5bff80fff0f1bfffff312ff7b0ed00000fff0084f12f013f07ffc04
  | 0, 14 => 0xfeeddffb7ff31233b470121c010ed00000eed0084ffffc592200ff70ffffc5bfffffff4fff000122000000ffffffffffffda4fff0003ffff0084
  | 0, 15 => 0xf120003f0000000f1bf013f312fc00f12f3b7f000fc00fff0f63f20001000ed00000eed0084000f09c0000fc31fff0003ffffb6df0ed0f600eed03ce
  | 1, 0 => 0xf600000034af120003f000b400000fffc0000ff7bffffbb7fb72fe5bffffffd2200ff7b000fffc00004920ab8aba6ddffb6df0450448068d01a4
  | 1, 1 => 0xffffc5bff80ebf0ffff0112eed48840ed0fec0eed03ee00003a4007f0004ffffc5bff92fff10ed0fec0eed03eefffffffffff4bee0e40f600ced0184
  | 1, 2 => 0xffff013fffffc84fffff7122004900f1bf09ffffffefff12fffd20004b6a00003a6ddffb6df0000002d112b65bfff00012eed0084ffffc5bffff49a4
  | 1, 3 => 0xfffcc4bffffe3f4cedcc4bdfffe3f4ffffc5baf80ebf0ffffc5baf80ebf0ffff09ffffffcb50e4fffc0cedffff00000000000b65b0000002d112b411
  | 1, 4 => 0xffffc5baf80fff0fffff7bffedfffe0e40c400c8003c0f120003f0000000fffffffff80fff0fffff73ffffffceffff013fffffc95ffff013f200fc00
  | 1, 5 => 0xfbafbb7f972fe5bf12ff73f000ff4a0000fec0000b77bffffffd22004920fff0f612eed03ce000008400120001f12f013f000fc1100033b4007f1c0f
  | 1, 6 => 0xcedcc4b8f92e3f1f12f013f0004800fff0f6122000100f12f013f112fc11000f0100000fc00f12f013f000fc00f12fffff000fd2000000000dff02df
  | 1, 7 => 0xcedcc4b8fede3fe0e40fe40ced03cf0ed0fec0fff01a4ffffffffb72ff7bcedcc4bdf80f7f0fffaba7fb72b65bffffffd2eed49a40000002ddff0084
  | 1, 8 => 0x25b31233b420001c0bcedcc4bdf80f7f0fffcc4bff80e3f00ed0c480fff03ff000f0100000fc00ffff013fffffedf0e40c400ced03ce
  | 1, 9 => 0xcedcc4b8f80e3fbffff013ffff48840000002ddffb6df0000000048d0084fffffffffff49a400003a4006d000efff0003ffffb4840000002d000b400
  | 1, 10 => 0xf1bf09d22004820fffcc4bff80f7f000003a40000b65bab8aba6d972b65bffffbb7fffffedf0000feed112b77bf1bf09ff200fc20fffff712eed4bce
  | 1, 11 => 0xcedcc4b8f80e3f0fff0003f2000000cedfc5902004920503545922004920fff00012eed00840ed0fec0fff03eef1bf01bf300fc30ffffffff312fd31
  | 1, 12 => 0xed0feedfffb7ffcedcc4bdfffe3fef12fffd2000ff7bafc0002ddff00840000f600000034a0e40f6000000100000fffeddffffffffffc5bff80fff0
  | 1, 13 => 0xffffffd2fff49a40000002ddffb48400003a4507f140ffff0003ffed0084009008c03120031cedcc4bdfedf7fe000fffc0000ff6acedcc4bdffff7ff
  | 1, 14 => 0xfffc0000ff7bf12fffff000ff6aab8aba6d972b65bffffc5bff80fffb31233b4707f1c0fffff013ffff48840e40f600ced03ce0000448048d01a4
  | 1, 15 => 0xf12f09ff000fc31f1bfffff312ff7b000fffc00004b7bf1bf09ff312fc2000000000ced008400003a4007f000fffffffd22004b6afbbaba7fb72b65b
  | 2, 0 => 0xfff0003ff800080cedcc4b8f80f7f10000fec000001200ed0f600fff03cefff000122000000cedcc4bdf92f7fbffffffd2200492bcedcc4b8ffff7ff
  | 2, 1 => 0xfec0000036a0000002dd80b6d0ffff0112eed4884f12fffff000ff7bff6f013fcedfc84fff0003ffff0084ffffc5bffedfffe0000fec0000037b
  | 2, 2 => 0xfffed000ff7bffffffff312fd31fffffffff80fffb000fc580000ff70000f09ed112fc310000002ddffb6d40e40f600ced03dff1bf013f312fc00
  | 2, 3 => 0x8c00000031fffcc4922004120fffaba7fb72b65b0000fec0112037bfffff7922004920f1bf01bf312fc30ffffffd2eed4bee0ed0fec02000120
  | 2, 4 => 0x3a6ddffb6dffff0003ffffb4840e400000ced02cecedcc4b8f80e3f0fff00012200000000003a40000000bcedcc4bdfff41a4ffffffd22004920
  | 2, 5 => 0x31233b4207f080f0e4fffc0ced4beeffe0003fdff0084ffffffd22004b7bfffaba7fb72b65b0ed000002000000f12f013f000fe5bf12f333f06dfc0e
  | 2, 6 => 0xffffffffeed49a4ffffffd2200fd200000002ddff02ce000000000000000ffffffff3124920ffffffffeedffee0e40f62ddff03ceffffffffb72ff7b
  | 2, 7 => 0xfffff73fffffd84ffefff7fdffffdffffff73ffff4bce000fffc0000fd20fff0f63ffff01840000000007f0004ffffffff200fd20f1bf09ff200fc20
  | 2, 8 => 0xffff09d22004820f12f013fdfffc8400000000dffb6dfffffffff2004920fff0003f3120000fffffffff80ebf0fffffffffffffeefffaba7ffffb6df
  | 2, 9 => 0xffffffd2e804be0fff0003ffff02cec00c003d000f400ffffbb7fb72fe5b0ed0f600fff03ce0e40002ddff0084ced0003dfff0084ffff09fffff48a4
  | 2, 10 => 0xffefbb7fdfffedf00000000ced0084fff0f63ffff03ce0e40c400ced03ce0e40f600cedb7df000000000000000f1bf09d2200482000000000000b411
  | 2, 11 => 0xf1b0001220000000000320006d000efffff792eed4beefffff7922004920fffff7bfffffffe0e40f600000034affffffffeedfda40e40f62dcedb7ce
  | 2, 12 => 0xffffc5bffffebf40000f6000000100ffffbb7fffffedf0e40f600dff03dffff0fefffff01a40000fec0dff03ff0000f600000034aff6ff712ced4bce
  | 2, 13 => 0xfff0f63feed03ceff60f63fced03cef12f0112000fc00ff6ff7120004900fffafe7ffffb7dffffffffaf80ebf0fffff7bff80fff00e400000ced02ce
  | 2, 14 => 0xfff0c43ffff03c4f120003fdff0084f1bf09ff3124820fffff73ffff4984ffffffffffffffffffff73f200fd000e4ff700cedffcef12fffd20004920
  | 2, 15 => 0xafcaba6d972b65b000000001120011fffcc4bffffe3f4fff0f63ffed03ceffffffffeed4beeff60003fced0084fffcf6bffede3feff6ff73f000fd00
  | 3, 0 => 0xfffffffffedfffe000ff700000ff4a0000002dcedb6cefffff7bafedebfeffffffffffffff4fff0003ffed0084fff0f63ffff0184ffffc5bffedfff4
  | 3, 1 => 0xe4000000000000fffffffff8049a0fff0003ffff02dfffffffd2200fd31000f09c0000fe7b0e4fffc00004920fffff73feedffcef1b0003f3120000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 400 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 400 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 400 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 400 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 80
  | 6 => 1957
  | 7 => 3816
  | 8 => 798
  | 9 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xce2695bec5f610cbc38b2b93bbbfa51bbb7a7c57b7bad9f3b5a82bdcac65433ba7fed1d99fade28d9f8ec2919d88f9099caf4c7b9b57ba5d9a4db138963a595395a0385e94a70303937d81e28f5d19278c78cbe28c0290bc8acc4db586a7013883e0891f83cd8eda809847747a1cbdc371a1bea06ddb9c206b5f000969ca18ab64cb3df6607770c6597859725803f6a256f4416f54b10d0b4e85297b4c5b1b804c1a44434ba9d3944975d5d348c58ba047da8c614567cff844d9749938444d80364ed47632dec1332ef321a72784b49126f65932265a0bc125d1a75124de996624be0c08195e22e1178a41f413d0e5320c5ca78a07ede7d106f786ca04674300
  | 5, 1 => 0xfd8b9eb3fcfd30f1fa210620f9ebae8cf7dda241eeec285ae92044e5e776916be66d6731e4202ddfdcfafcf7db46de73db1fa82fd4ab8b88cf582458ce3f3565
  | 6, 0 => 0x8246f5907f5c40707f31f2207b1406207925fa90780b42e077f482b0749e2ef072745c906ef5f4706cc847a069edcc1069d73710694e7020678c37e066fa55d066d3f06066087300645627b05fc9b9f05c8989605c3506705b3731805aa30f205810d2f055f220d050f60c6050eb5660501fccc04c0cf1704aa2d2e047246ac0464630a045c9f36044f1da10401b2bc03d201c1039f7bd2039a1ab8034befb90329154b0320d5bf02fb5a8202ed76e002dc66c602d61efd025d0df702596a81024a02050248b029021e56b00207ae4701ce043e0193b94d019260f00191fcde018e0023013bee27011a8e4400c206860070b0dc005e3d880059885900072f61
  | 6, 1 => 0x11eb5cec119b9a3e117bc66211719df2113a1434112e072911289871110c69a710f7781810b1aed2108d2ef0105d60310fb71aff0fb606520f9a1f1c0f4f35650f14b91e0efd143c0ee7643e0ec187460e98ea110e8ccaab0e81fa9b0e4fac7f0dcdcf9e0d72ecc90d5b38fa0d142c3f0d0e31250cf2d6e50cdf040e0c938d620c8b94d40c7b48900c2a23330c22a4560c0c8d450c0a09030bf47eda0ae661320abdd1830aa7510e0aa3eb5c0a9ed8df0a8d78080a89fe150a5e03e80a5951610a24f90e09e90d2709d5ab8409d188d20952c7e2091d49d708d7f62e08c0c19e08bb56c808bb0c78086c89f6085c73e4085b5d06084687ce08398e840830cc9d
  | 6, 2 => 0x1a4bcaee1a47f31a1a2c019b1a2b50c51a29c1ed1a24a5611a0d20d419f9994b19eb3c8a19d44b3e19b9c868191c1d09190f0cbd190d698218de295518d9fb1c18b71c4c18a7483b189f4eba184636a518409699183358ae182bc5e61823fdfb180bbfa31806e23117ba9f9317ace86d178efae81768ed6f170b83b117018bbe16ad8a1616a23af016904f3f167150591643af1b163ddbf1160c3f5815fed43d15d32536156753ba153a047215214b79151b48d314c27d3214beb3d014aa27f71429475b1422bef613bcc61c13b0672d13810b82137f0c11134a6e53133b4cbf130eb44e12d3899512c830e612a155e4129405d312875f031283772b1231d42a
  | 6, 3 => 0x2216ae9922091a6e21a318212195a08c218dbeff21214fdd2118ea5b210c30b221039c2e20ff63a020c5424620c2b356208a8efc20765c63206f0b2d205ad1642045d89d20441b2d1ff2102c1fec0c171fde28751fa64a3d1f8b04051f601c511f18ac3c1f0f08451f0b41cb1edd18f21eda63d71ecc9f471e82ae731e586d1a1e4901931e214df71e0153151df000af1dd497f01d7da8e61d7b264e1d66bef21d4a39ee1d1920ae1cfc62f21cef32921cddf2ef1cda38501cb88b5f1c5f19eb1c5f0fbb1c4d38c51c33b1121c07a01a1bf141251ba9c3f91ba80b321b93220b1b7656d81b7378fe1b715f4e1b39064a1b2618041b086a1c1b0618091a65d466
  | 6, 4 => 0x2bfb15b82bf573242bef6b122bedc5d12bc3159c2baf016a2bac739c2b934d992b7c93a72b487e4b2b2e8b242b1cf2732b160da12aaee2cb2a8f3ee72a794c2e2a516f3b2a4849b72a21d58d29e6b7b629cea7ef298719612979049a28728fc1287043be283ffaf728345cfc2830dacc27f9441e27e4d59527ded55727a098852752012b274a02f6273ae54f26d0777726aec941268f39bd2618eeb52608ac4425fa3fed25f58af925abbe0d259c0b72258a0daf25715e522568adb5254ce8b1254c0e9b2529b3a924ea67ce24c9448424c5a89e247bad592470566623f5c1e923c0e9f123a7d5282393999a238a496a22e8d00c22c34837224f4f82224f4a54
  | 6, 5 => 0x34524d343448b1863423a66433e5ce0d33df5cd233b41686339197863376756e3370f6a1334d6134333c7658332ff082332e7013330864a332c0f18632bd4a7f326571e4324f685b32124cbd320f42823204226431ba12d031af656531ac2f2e31a0fff23173bc373165d13031314203310fca64310b21ea3101646e30bf5dbd30b17a1b30a260ec3072394f2fe85a292fe52a402f84f55a2f60deb62f1607bd2f0f94bc2eee73662ed9cfda2eaac7592ea773e12e81395d2e5d289a2e21e4892dfeb9b22dd8a9f02dcb63c22d4461a42d1d74962d0482862ca7cc942c84f2ec2c77e0262c6fe6122c6b0b4a2c66e1d22c469ab32c3249a42c2bec832c230e18
  | 6, 6 => 0x3d595b4e3d5352743d456f483d4337b83d29ad7a3d25c1503d24aae33d17ffc33d09a9933ce2c1c13ccaffef3cc117773cb986ea3c7978a33b829f563b7342fb3b3803633ac215453a9b4d9f3a7bdc723a2c1a463a231f3039c4ea2239c3875c39c11739395fb697395acc26393f531d392df76d3925fe3a391809af38e37141389760d4389058493887285c382bf0e7381d549c37c0834f37be5c91377a77ba374f97d1374c4ce2374316fc3730c2ec3728230636a57e2336970989367f0fb336641579363063643624ea0a3617066835e23bea35c1f9a935b847f6356343893546db4434fc713834bd92e334ab5128349855d9348f34ee34736aa63460efb6
  | 6, 7 => 0x45b153a74571d5c4455fbafb45218bdd450f69eb450aca0a44e9f5b344e29ce444950d6d4493e701447ce35544710aff4444e7f4441f7ff6441babea44164c7d440f21f2438693be4381d9e04357266d42ec560042e0aa8742d4bebe42a8c4054231626b4226a3c441ef8bcd41db520441c49bcd41544e744152ee58412982ce4126cadd4118dc8a40e0f60840c1691740b0edf240ab3bab40a630dc4059996140335e714022a6a83f6a09de3f6033ba3f36460b3f2057543ee48ff33ecaf5d43ec522fb3e7ce8623e44ae2a3e3deccb3e30768e3e1d4ca03ddfa6723dcbf7773dcb95023dbbcc8a3db41caf3d93f0343d8adce43d82e0e93d7b1e3a3d670cca
  | 6, 8 => 0x4e46ce8c4e3b60b84e3901ee4e32570e4e1f9a674de88de64ddec60e4db9c2c54dabef1b4d983b184d8cacf84d7b96584cc190254ca0960f4c9930344c4dbe254c35228d4c25a70a4c0545e54bf9e6764bd5446e4b9921f24b855e744b6b8b174b32e1e84b2e38a14b1796b24aefda944a84e19d4a2906504a1b698049f3106149cba35549a4ba1c499fc49349579367495672ec492e513d4925c638491250bb48c0c23848975407487ef9fc4804bf8f47da5c8647bb965447a913194787814f476c87f4476a7b6047416fbd4727d1dd47231ce846fd417446e8148746d6c05b46856ecf466e6e5b466a228c46341cd246175dfc45f62df145f2ce0945ce203a
  | 6, 9 => 0x55fba6e955f1208455a8d8d055531484554fe0995537be1254fa77a554dd88d054dbc89154c0800c54af0e2654a2ee19549cb4c854990dc154552b8654417a9c541d37855417daf85406794953f95da253d84dea53d67bbd53aadfbc538b28a7538b06cc53465784533a9370532cafce532180925311ad6052ef4a8152eb8da652893af35281d93e527c62245249f7315216e32a520ec80551b0b28a5199ffc2517fe683517c944b51602e41514f9f955139631b51257e1d510575fa50ea6af5502ad8555002eb154fedcbea4fdc29ce4fc6823c4f02fe524ed4afe64ec7e6fd4ebbfc424eae18a04eab59b74ea8f3604e93dd8a4e8315014e7f18cd4e76537f
  | 6, 10 => 0x5eb48a415ea4847e5e8bb1c25e7c28965e76e6a75e4950de5e2d01575e177c725e161a3b5dff2b7d5db225b75cb067595c938c975c64fbb55c5f42eb5c4e9cc05bf99e595bf95b3c5bf2a3ec5b99acdd5b7cc4a15b7027a85b5d19185b5195e05b3f1ae05b3c76b55b04a9505acdd95f5aae1b565aac5d265aa1ad105a988a4f5a7593e15a3b1b375a2cc3f45a25eb7e5a1567d959fcb53c59fa5b2859d28ce059c8ea1359bab7d359aa387f5996feca59816ce759365253590f151e590370c558d9029158aab1265884663f58178a2957eb74c157e5793d57b2b72d5743f5f05738c89657036e0756de15af56d8347a56b1c8ce568e36fc56305216560e4437
  | 6, 11 => 0x6750ad88673d4fec673347ad672e8fe5670e256766e3c1f666c6efc366631d8466394799661dad33661467a166125e2465989c4f6564b5be652d9b2064e2a1a964b59159640a38e763f097a363e664d963d9ae0363d9096963825c24636e35ef636cbca7632b9e8262fed3dd62f2ed3162dad1ba62d8cb5d62d4cf14628562b16262129e6249ac61623b2cfa620d879161fcd9d361fb7b9f61f6a51161e2cd9c61cc6ea761abb19661a1b9e761a16cdc6179983561489d506136b10660f6988460f2734e60e5799a60c4593d60ae35ba606f42a86066f833600f93365ff875235fa53df15f68f6235f3c4d2a5ef98a875ee03d625ecc03995ec5efe85eb54d62
  | 6, 12 => 0x6fbff5d36fb38f086f78a8e06f7699a96f6ed5c36f69f5166f4d287c6f4d002f6f36ef416f05ae706ef5db166ea37cf56e565c756df6278f6dce3ec56dc003176dbcd32e6db3ed886d8476216d80cf1a6d3b22586d2e0d196d23a98d6d1dcc316d19a2926d083df06ceaa6c16cd98f196cca69576cb379da6c72ea006c0816c36bf2f7986be9e96d6bd34eff6bcfca206ba986f06b3356a96b22d8c46abfb2ba6abced8f6a8b03dc6a6c47ed6a39af3e6a35363d6a18ac136a09f2926a047fce69f9206a69de369d69904ec9696ec71c695efd1d6951f91168e217c768c1f05d68c17c2f68a6d3e068a3e767687fcf8767ea1ea167851a7467734ea967682069
  | 6, 13 => 0x785c355e78240e8377a6465c779d5ec9779c9310779b323777893be47773731b776a2b5377632503773d6b61772a3b477706196e76c5f4a176acffb1768ad1687685c325766be4667626852b75ead0e075985b9875982c3d755220a875400d0875191b55751747f5750b876c75089c7375083bbe74fc1d8874db47f774297a2b73d19f1273af113a73854b0c736c3eab7359bb707358582073514d5873314cef72d36bc9728d2395726829007259cf007251ca0b724d04fb72376f74721acbcc71d4ea8271d4d97a71c9755a71c71b6c719412567161fbfe70e46a8970ae441b7094f36d70800c2c705aadb0702b4505701d616370123227700d90a66fc0271d
  | 6, 14 => 0x82435b52823edf5381f728e481f576d781d0e5b981b7de0581a655508178f5c3816845138138538981191fb980fdd74280e976c380dbdf5c80d5b09b80b0a38480accdd280a66663808c8485800d924a80090b597ffe4cb27fe306127fc580a97fc42e487fa017a47f5d10be7f5b88137f5540ab7f3baf237f2dbfdb7f23c9167eda7a717eca7c467ec979357df424197dd305637d55a53c7cff77447cd453517caf1f007c55f7487c3cc7377c3bf0b67c355bb07c2cfebf7bd83eff7bbb9bd77bb6a17d7bb3936c7b9375787b3298737b211daf7ab6d2f37ab0c1a77a98c0657a92a35079f2c86679e9aa4579cac4837965f9dd7941a1ca79356a1278b1fbae
  | 6, 15 => 0x89f45e7b89dc47d789a612ac899723968910f5f788f2df5f889a388588621f928846d88888272ad88810f6c887ee60b787d8ac4e87a34c43878ced4e878526c2877c630a875eb21c874aea1a8748fded87191cef8700d75586ddff0586cdd4fb86cdd16086b551a7867a076d862692f98624b8d6860bdd1a8602913c85c25d3885b7a7b285b2a1f285a5e440856a29a68555ba62853c76668534d07985281c1984ff447384fccbd184d9857284c1146084bfbd7584bd5b5584b4191c8464003e843065fd842f0582841b180283e962ea83d73ee183c1925e838a2164837725b18353cf198305193683024a6482c20c9d82c132cf82be7ae08274d5bd8262fa26
  | 6, 16 => 0x93aa35ef938081be9376dd23934ebb05932b8eee92e881c492db252892b9372592890d2d9270b6af924822c4922ec4bb91fc390191fa602491de223791db2e5091c49528919aa82a91922746911fcf7d91148b2290f9298090ec267a90d5346190600f1f90543d3890321fb79021b6eb9015560b9014b8b08fe5001f8fa942cc8fa6d0d78f7292c18f346e288f23c8e18f11d0fe8ec69e058ebe68528de6c6338de59bac8d86bde08d73df258d4f5f438d3c4a758ce1c6188ca8dc178c809c4e8c7501948c3af9ff8c0e44858bfb016b8bcbbfcd8bb335ec8b8e0ba38b857db88b37cf798abef05a8a62581e8a530ff78a278efe8a0a54278a00502789faad78
  | 6, 17 => 0x9be4b17a9bd1d8019bbf56469b8406529b7349069b721ad69b5749969b2742009b082d099adf1fc19acdcadf9ac2a88e9ab4ea379a63a6d49a143e329a08f1dd99eb28699978d1fd9964ff269934c59e98be32ea98ac4d6c98a83f599894e9a39882dad498812e5497b13a8e97a78488979e785397886f1897852996976c2597972711ec9707616f96e3ff0096b0ab7f967355c09659110a9656ab7296102b1d9600fdf795dd3cec95d1e69895c9546a95c1e2b795b528259560c4cb95521fb29546bcb694efa0aa94ebf02794b1cd8f949d61c59486c1d8948420e2947f766c946dbd1a944fd743942b1dc293cff70b93ceb2cd93c6ec7c93c112ce93be2015
  | 6, 18 => 0xa1f818a5a1f38e59a1d72d82a1ca3707a1a74691a1a143eba19be971a145692aa144aee8a1027ce1a0f0b55fa0d7918aa0d67ccba0c58fbea0bc2fc3a0a39d02a09dbec3a08bf04ea07e876ea067d746a000de489fc84e469f7b428d9f5386039f117fd59f0e7ff69eadc7499eadc1629ea7e73a9ea1910b9e8ae2429e69a7589e2195569e188a799e08aa719e00210d9dda28589dd6e77f9dcd17f79dbc71569db402419d9af4829d9264bf9d8fe0069d8eef8d9d2b18899d1b84419d13f6189d0771d29d0404a09cf9762e9cefb1359cd869229cc617ba9cc4d07a9cbf003a9cb5cf329ca19e4f9c8e36279c8a466c9c6611599c50647e9c224ca49bec94a9
  | 6, 19 => 0xaa939139aa8b22c8aa7c71d7aa78017daa75fbc7aa65246caa5b7f38aa1e81f6aa082301a9f04fc8a9ac2a2da995cb38a984038aa9594870a94e4e0ca919e110a8e9ea14a8b9ac2aa8b3a965a8a0602ca8773922a87131bda86e6151a843fe72a7ec990da7d779e2a79d40e4a70b9c6ea6f101bca6e340caa6d1c606a6c7661ca6af308da69f77aca699251da687e194a63fc380a63adfd7a5ec688ea5c8880ea593649aa564b6c5a563ffd6a534ec56a531bfe4a506c23aa4fc1fe6a4f182c7a4b953c6a441b36fa409ce84a3a330f4a3934aa5a3605262a35ff641a35cda5ba350e64ea2fefa42a2e29a88a2dae39ea29735f0a23ca87ea21979b7a2157ef1
  | 6, 20 => 0xb1a27f24b1993bcdb187227bb133e544b12c611ab11a0af4b0fb773db0f64b51b0ed1ebdb0cc0973b0cac4d8b0c94cdab0b47865b098a3cdb092519eb08b6376b0461cb7b03ee8f2b03177eeb0270aefb02257f5b01994b2affea6abafea3f44afcbc059af9f68f7af8d66d3af4f6175af1f7650aeffe2ecaecbdfe5aec9beecaeabf98fae8b088bae41bf00ae257e14ae0546b8ade9db15add450a9adcd0e94ad73aa6eacf145b3ace9a925acd99b96aca26d38ac9ab39cac7eedeaac2e0563ac27ae5dac251fbdabe9c4a4abcfa07cabc1da3fabb50b20abafcf23aba9ea49ab74df1bab587808ab379280ab37729faaeec9a0aae0e5feaad5b6c2aabd1be4
  | 6, 21 => 0xb9d6d3b7b9ce814db9c37aaab99e360bb9924fe4b97ee7bcb9728d11b8eca637b8c458a2b8ba7a10b8a68a7bb8a2345fb8709f5db863fa9bb862bbbbb834fc82b7e6fa29b7d4727fb7beecdcb772a39bb734dde3b70098a6b7004bd2b6ba15e5b69bc39ab67a2618b60d1479b60769bbb5fbb771b5a0a8acb5895fa8b582894ab5743a2ab57207c5b567fe65b560255bb541d441b53ea0b5b4ed2db9b4df84efb48a2e68b464d06fb43b6dffb42fd091b41eecf2b3f88a82b3d8daafb3b345feb3ab063bb3972acdb2ff56e3b2ebcef7b2a46c3db28ea75cb2634b90b2617938b24cc07fb242d147b23ef8cab21a3193b21250a0b2067d76b1c99e09b1aa7b76
  | 6, 22 => 0xc1326504c125c4ecc1199654c0d42c5bc0a0295dc0920075c0753f20c05970a4c026245ec01e6571bff84648bff6f1b9bfdb340cbfccec42bfb5eb9abf958d1abf8eb4d8bf80a1adbf7f5b24bf4d9897bf2d323cbf2784d9bf1b7522bf0ffc77bed58030bebd2cbbbe8bcd7fbe542df9be457c28be35607dbdff3c05bdfc0c1cbdd43a3abdace158bd77bebebd6d1549bd61e271bd015709bcfd5a39bcb1f866bc9fcb20bc8d42d9bc5712c7bc443798bc43292ebc1262b4bc122474bbc5fe62bbc56107bb95a876bb89727dbaf622b4bac80dbdbaad22ebba890544ba77465cba492b80ba1db627ba156a43ba0c46d6ba05680bba04a7adb9fc58f2b9ef37f4
  | 6, 23 => 0xc951f12fc9400e2dc901005fc8ff73bbc8c11dc8c8b81a29c86590b0c85b5245c83a010cc7dd822fc7c7a943c7a33086c7697435c738febdc7052d8fc6f6db90c6edefd8c68b821cc5ffdb46c5fed3c6c5da548fc5c0fa61c5915996c58274f5c579cd23c55af1a1c5257e82c523b194c51f01cdc511bc33c509fc79c4e0d302c4e06cfac4cc9642c4ba7995c4b191e0c4a34fb4c48b5772c4829313c47f7ae2c47e3480c4725917c431d6abc422b908c41efd68c3bd291ec3ada89bc3a6cb27c37d8d2ec35dbd20c35d3bf4c35cd209c34a7f1dc33aba45c31ccdeec2d474bfc266e356c2621cf6c24e6dfbc249666dc2403145c2192e1cc1dde181c1397415
  | 6, 24 => 0xd1c63222d1c40a09d17f2f3ad1793065d161a9ead129c368d1175bd9d1145656d0c02ab2d0b08627d077a10ad0484447d03d85a0d01b9876cfe115efcfd186c3cfd0886dcfcb2dd7cfbeea9bcf54d149cf1da339cf19b35fce992e4dce9793ccce6a29c5ce4e19d9ce37bae4ce364cb6ce09c8a5cdbf1ffdcd830333cd759540cd5745d0cd55cd22cd4c91c8cd2f9a87ccffac12ccfc0ececcfb71cfccb32538cc795271cc6058a5cc5120b7cc310bc0cbfa1866cbe70a9ccbd1fd46cb6a8b0bcb60569dcb5936dfcb560ff7cae195adcad7f953cad63a1bca66c3f9ca65a18aca588f91ca523962ca51f28fc9f3dcfbc9eee1f1c9a2b7efc96d19adc9689b52
  | 6, 25 => 0xd9ba93b1d9a77ec8d99ed88bd979c1ced96fb1f8d94aa282d933dac3d91026c0d90a9f75d90294ccd89dacf3d89bc379d89a517cd87a2412d87695dbd8573c8fd8510a65d8296bb0d81f1d0ad8111613d7e28531d7e1153fd7e0bdc6d7bc3de4d7702d68d76d572ed76b42f7d74f4fabd737e40fd7061bd8d6f62185d68ecc18d66ef226d66dae59d65f8017d642ac8ed62d1a2ed5e2a4c5d5dd57ccd5b44c55d58b2c51d5661431d4fef663d4f39d1dd4d14be3d46ed7e8d448677bd4281662d41e9489d3f02fe0d3b9fa1dd35cbb73d31fcf2ad30b69e7d30a942dd3006bbdd2f24057d2d87002d2412940d23c3949d22f524ad22edd43d221dff9d205b6aa
  | 6, 26 => 0xe2b435e5e2afef9de2518121e21d5b25e2146329e1d18497e1c56b03e17ecef2e17ad9e2e1702c77e16cf640e16081a6e15b8b8ee0d4beefe0addab3e0ab3941e09dd610e05960ace0117c3edf63ee55df47e70fdf393ae7deddbc76ded907b9dead5b91de7e005dde1ffadade167681de0dc379de028f63dde62959ddda4213ddb8b676dd92a514dd8b110ddd82b20add71a4dadd605718dd2b3eeedd201725dd085adadcbbe19fdcb9cb40dca6f3a8dc88e62ddc742200dc715342dc6779cfdc4d7d73dc488e5ddc3e4a2cdc224deedc0c26b7dbe22f99db90490ddb886716db492140dae2f6e7da5dc6deda4fa832da3fbdddda3a1340d9d65c84d9d064d8
  | 6, 27 => 0xea4153f2ea108035e9f70f13e9f03d6ce9dbd2e5e9be52c9e98f6480e985b134e95b28bee9502648e93807dde928f3b2e9128ac8e90c43e0e907b487e8ad5fb0e8878dd3e86536dce862400fe85790dde83bb736e7f80ed3e7d0eff4e79fac02e797d826e7773c40e74e6a98e74469afe73a8bd8e7107349e6f189fee6df9386e6dadc66e6d5aeade65dcb42e6543ed3e6527f1ce648ac17e5896bdde579986ce574e9d2e568bd0ae53aa980e52ccb15e51f0fa3e51701ade505fcc5e4dd52a9e49d4e8ee477fe61e477a166e47641b9e466baede458c67ce45732d2e428fb4de413dc22e3bfbaace3bdf79ee34d62e3e33a2c05e3311f07e30e2846e2c92bb5
  | 6, 28 => 0xf29e982ff28379e5f27ac64cf2437e1df2433c8bf23f5858f20b5609f1b0839df1a65429f19c1916f18afce6f18935c8f1708918f15f897df1419069f0cfaa24f09033fff044dc4df018b062efe31034ef90b3c3ef702739ef5e50f2ef556fb2ef502352ef0de44bef0d7a60eebc25c2ee9c0daeee9b2297ee983d24ee380dafee369a5fedfeb3ddedf9d915edf13da0ed8e89d8ed7c939ced6cb157ed29d796ed2980fded0655e2ece572edece0d73decb5d572ec6cfe49ec62164dec4582deec2a9ce1ec0af465ebe74499ebb80b69eb6474eceb5adb5aeb1e8836eb09a152eb0223aeeacc368deac08ecdeab7ba79eaaa5a3beaa1ae7eea85bdc1ea455382
  | 6, 29 => 0xfbf5e99ffb9d11b2fb97b0f6fb91be46fb8ba988fb6ba624fb5fa56ffb3b1451fb1745ecfafe750efadc1e7cfaca5bb6fab2873ffa8356a9fa5eff76fa5803edfa3b7d01fa1ad21cfa16fc6af99f9daaf9393ff2f923ff01f8f8e518f876a225f837603df83187bef7a90a6af75143c9f745add2f7317530f707bc33f6d85e0bf6cdeab2f6bf1d67f68b3f03f66bdb2af6660642f6612e9cf63a1ef3f6023871f5e0b8fff570a786f4ed38dbf4dbffacf4c57374f4b5af9ff48b14cdf480ec5df464102df455d47ff450ecc4f44fbf51f44c184af43a80ebf40b158cf3b49f14f378519af35e5feef33fa753f33e3330f3277f36f31a1c8cf3130540f2de105e
  | 6, 30 => 0xfffe80fdfffe5913fff6cd5ffff239c3fff17c89ffd85ad2ffcbeb50ff96f8aeff6f0a86ff5f5c8bff5a47f8ff4d01f5ff4c6390ff240698feae894dfe718f8cfe712d36fe6c20c9fe69ba72fe32129cfe2a7566fdf66f8efdc00e07fdba7997fd97e0eefd76da79fd3b5006fd08e7b6fce17a64fcdc1811fc9426e8fc803275fc6d3e51fc523e52fc398a20fc2e2d00fc1db866
  | 7, 0 => 0x4ba5af1047e8d1504623bb2044904a9043d33b904375bdb04297839041be4ce03fe5f7803f28e3f03e863b503ddb4b703da140703d42f3f03bd0fa703afd08103ab96e403a7a7ad038f5af3037e5b250371beab033e93a1033e358403354fe40320d5bf02f9ec8602f9226f02f5fddb02e65fec02d9ded002d3625402c57eb20298e12a028c367e02828f6e027dd2a40269625d0260ba9d025911ee0249bd2002470215023e56a50235e70102303467022a77b50229321f02210919020a349501f9a20601b6da5601b60d1501b3c5c5019f51af0188bf72015f40100143b54c014398da00f903a300a8eff100851c91007f00d60070bc10003d46f100252651
  | 7, 1 => 0x993718c09691cef0956ef76093426e0092119c3090b2c3008d2a61808cb9ce108c73dae08c012b308b0deb90895d5190883b66b087d45640878803008485be908359101082d6e13082b9e3d0812e9d2081030a6080df7c007fe25ca07dd5f7707cb813407a0920907983db6078f4498078bce0107850d320783c94e0778512e074a9e190749dc20073f35800735b00806f004d706e0c14b06d133fa06a947f106a471e5068e9b860682030e0674bcee063f83090621d8240620bd3c0613f4820612866c05f81c9c05e72f7305b8ad5a05b329cf05ab6a7705aa94bf0584bedf05507aef0544cdf605406a460514ad12050eb56604fa6d9d04e6013d04c9b54f
  | 7, 2 => 0xcfdf2310cf8593e0cbb9b490c9f1b370c98ae110c952ada0c9328990c9069710c7f8aac0c7e4ac30c7d955a0c76b2fc0c7515ce0c684c340c4eb6810c4d96010c4a18d00c2d1daa0c1ebdea0c1de1fe0c1b94cd0c11c00d0c10da480bfacb4f0bba67360bb9a7120bb5e32a0bb355150bac83940bab8a350ba8a9e60b9552ba0b7770420b7680840b4d58720b4595710b24a2690b05ba070aec9c0a0ad8df7b0ab3f5760a82aa110a7261050a6f545e0a69afb90a668a080a5db90d0a5222730a4b0a760a396b950a3643350a3159330a2a7b3c0a200d4a0a1992710a0f27a809d8b2ad09d41c9d09c8d28f09baeccb09acb38409a5fecf09a5801e09980d66
  | 7, 3 => 0x110fc782110addc810f945ef10f31c5810d730f710cb32b110bb35d610ae9f6f10ac283a109aa943109959ad108dfb0010873aff10857f00106e2b61105d60311056c74b10391595101cf310101ba33710044b540fe46f820fcf05c80fcdb3e10fb89c5c0f9f8c4e0f8f22d10f7a32620f747f2a0f573c4f0f52f7e70f2e5edc0f232de10efe0b3a0ee9a55c0ecd8bd50eabbbcd0e8e71dd0e78c9aa0e68f5ce0e68bc0a0e66fc050e61175a0e5a0b6a0e4719060e4468b30e41de8b0e1170b10dee402b0dea41370de4b7ee0de050250dde4b6f0db8a9780daeef0b0dacb29f0d7fcf030d6a41550d5babb30d512b330d4c96070d4180e80d16ec7b0d08dd90
  | 7, 4 => 0x1635ced61620e4a716202697161ad8331609134215f03c1c15e3d4b915c55c5415b8d2ee15a0920d159b4cde1599514b15930133158342ca157c104815665d441560131215554fd015522f70154ed0c314fbddd214f0be4514dc9baf14c1c47914a47329149a4ea1147387c8146907d9145290401405c61e13d0451e13c54b9e13b4922613ac2e7a13997a1e138eec7e138bc72e137cb4c91357233a1345c7c513196f6513185e1512f5bc5712e4a74a12dd98a112d14cd912c4639112b6212112a5b21f128b84bd12724f811231c29f122e34fb122391de122211aa1205328f1204974311e2234011b80c611194d57e1174330311461e94113fcc38112b6c90
  | 7, 5 => 0x19dee4d419d6e25419ce14f019c939fa19a909b8197b0f9f19729319196c97d4196926bf1968ee0f19689e5719587d6919570811193d834c1924cda4190ce7aa18fa400b18f5929718f4153718da7e6718ceb74518cd0d0118b26e2218ac9a4a189f3ab318917f941882c7a118786d7f187627b3186b8f5c183e9502183358ae182077a4181f27cb181b6ec817fc1a5217f4260017e17fa417dd2bad17bee38a17bc20f017acc8a517a485a0179857981783d36c177971301768ed6f176844eb176707ad1751e5f61751b792174bd3bc173d5ee01718532a1707196716b5a5a316b0e23816936a431682538b1681bb43167ebc1d1674e95d166f10fc165a2db3
  | 7, 6 => 0x1e6e6ef41e1b2e8b1e108f861e0c97d61dd645d51dc7c5df1da3b7e81d7da8e61d4831531d3526381d2535041d1e89ac1d0a11ed1d06e50f1cea44f01cbe09f11cbc6c011cb7f2231caa182c1ca711891ca6a0f71ca64f5b1c9385c61c92106b1c7cb0cf1c703f311c6b1b891c54452b1c5406471c34b9c01c1695531c166f5f1be4486a1be1ed621bc15bcf1b9b06e31b8f4bc21b8240731b5aa7ce1b5005df1b47721f1b4255d41b28af1a1b23c71b1b1cf3f91b10f3781b0cee2b1af7262a1adb9ef91acbd2a21aa2be9c1aa0a2381a9e9baf1a79dde61a5ed89d1a51bd241a4bcaee1a1851fd1a1046591a0397ba19fbd81019f1840919ed676819df655b
  | 7, 7 => 0x22b0f35f22afc1f52297492d228611c722804cc5227a492c226fc5be224e6b1f2245a645223e9b9622340de7222943e5221bd38f2216ae9922034eb621f0ebfc21e3ed0d21da66e821883b5721701c6821677a51215c2f81214d3e85214a42e3212934402118d8ca20fdc49f20fb4f1320f7268520dcd89d20b6d82820b45b6820a5b92d20a37ff720a26f7b20977a6d208cb324206d00e3205608c22051b98a202d9691202b40b22016bee31fe9942c1fdaa3d31fcef5c61fce16b31fc35d531fc1b3651fbf3ceb1fa9b9161fa4671a1f6d4c5a1f69c4671f5c9dfd1f114d591eceb30c1ec8b1a91ebc945e1eaefdcf1e90cba41e85d81f1e82e74f1e7c83be
  | 7, 8 => 0x2730f4cd26fd3f2e26eb1c2526d6018426d4f3d326c8b5c626be9d0426bbad5026b85e482659f496264b5eef2619a1e426144d362608ac4425f197ff25ee678e25e5b38a25a1f56d259918d0258b998625836aef25613c1525271dcb252645712525ce5d252529f32511132624fedbc524eee44c24ca727024c4815c24bff09524bc32c924b2d22a249b166e248db16a2474a46c243c8046243735a624308e45242a74e024295ab62422aaa3241a19e72405f5cc23dff6a623d4e82323c4c63823bebf2123bd592723b0b50723a12dde237e0521237396c42371f15e236bcd4e23457a662343ced9232fdfb723013efb22f2103122c2531722bd091922b7fe0e
  | 7, 9 => 0x2aecf3e82ae9294e2ae6ef722ada82fe2ad101ba2ac5b9242aa950482a8cc4462a898de02a7eceb42a77a1e52a6a8d172a5af2ea2a5a95a029ff93fd29f45a9a29d7aeeb29c9cb4929b7a5ed29afe01a2994b6e92990012d296764912959a0af293c0fd5293af780292cb8d4291ea953290c4662290449ee28f7990428e07b2128d0b9a828c3c87b28b7dffc28b6c72128b2df4928acf73c289dd9bf289b7f932892c935289037b82870857728707047286732a1285eafc82853d8372850803028412658282ec36b281da14c27d27a5a27cece8f27cd29a427c003a927b96f1f27b0b5e327ab8edf279e47302794709c2748ec3b2739c3052737a5c42732949c
  | 7, 10 => 0x2ecf95bd2ecb96122ebebfd22ea2512b2ea07b222e7ade792e6894a02e5171f02e43c3c12e4116f72e2364a82e1add622e160d0c2dfd8d012df7aa6c2de3d37c2de39f2b2dd5e4112dcf06922dc45d082dc41def2db947482d9b9f0a2d97bb0f2d9502332d7eac952d4becc22d494c552d1928f62d0c54cc2d0065ab2cff9cf32ce31b062cd675842cca49c02cbfb75d2cbb319d2cb128462ca651be2ca5acfa2c9c3fd02c7756c52c3a514c2c1855d82c13df762c13baf12bc312f32baf016a2b8e85242b8818f22b48fefa2b446f8d2b433da72b411ce62b351a482b3290202b2a190d2b1a13992b18b8892b15c1292b0b53372afe093c2afbe5a92af16071
  | 7, 11 => 0x32c69f3432c20687324bda943247800a323ebd3332251c2f31d9335b31ceea5331ca880231c5019c31b6789e31b52cbf31b0b551319e342e317dd397317940ed316e3c873146060b31411d093135a5ca312efe5b3107d3ae3106e9243102705630fab30230f40e0b30f1c3a630ec4ec230bf5dbd30af0b2730ae889130a3e249309c69e3307c5741306461c73054ea6f305231523051d11d304e44793039d3cb303247ff301ce7763012e4092ff0c8502fd90f922f7e3d872f7c7bea2f775b232f66b7c92f4cd03b2f40034a2f2f037c2f2d333f2f2664432f05035a2f00e7672f0037b12ef590472ef501342ef0ffff2eee210f2eed69452ee9e7722ed0028f
  | 7, 12 => 0x3809d1e03805db1037cad227379e351a376d3853376a058b376265bc375c328c3753a69637460a90371f939c371be021371bd7623709d18b36fc90e836f1a5a336d40a5d36936f68368a398236817d7636607174361a58103617e1b93601d83035e23bea35db239335db1d2535d968a535cdfdea35ccf2f835a4da9635a12425358f846f35895b0435823129354c0f9d35265444350fd9603502d30834d9b7d434d1c21a34d0c55034c8134534c730bd348f1b31347b363134770d1b3465f32b3457b942341a9949340c055d3404b55233c0d8fd33be2ffb33b9b7a933addc96337f65cc33513a60334a2b793344a17a333fecef3326806b32f5b1f632d4864e
  | 7, 13 => 0x3c62d64a3c5cd0913c32c66b3c2cb0aa3c05e1c63bea78c83be714b83bd58c493bd23dc43ba453603b9b0fb43b94ff863b8bfd883b7204a93b5fe5fb3b27d3a13b253a643b1fa0fa3b19cfec3b02a7df3afd18923af510bc3ad8ad553ad03e583aca73853ac456db3ac40a993ac228413a9deb413a9050163a8d85f33a720e8b3a6bda603a66558c3a581bbc3a5309ac3a46f6ad3a1fbb533a0bdc633a009a2339ff7d7539fdabc839f7df9039eca8dd399560453963cb483948e7e53946c7173923edbb3918d8383912ba40390a72113909eeaf38f9f1d038f7929f38f5e0db389c6cc93893beba38879a073873d4223872f208384ac5ae38495668381d549c
  | 7, 14 => 0x403df3b040026967400220a33ffd045e3fe1dd833fc6f07c3fbce14f3fb6817f3faa646c3f9fabee3f6527fd3f610f843f5640f53f4dab573f4211b03f36e8fe3f25e83c3f12e7d53efb16aa3eda5b853ec491353ebf5c103eb194723e6b2c483e51fe3b3e2548743e245d843e209aba3e19f81b3e098a5f3df8d47f3de6cc3b3ddfa6723dccbcab3db10c603da7b1ee3d9991003d92073c3d6b71c53d5db2783d5c65c53d5a64e23d4d12c53d481cb73d4499333d21d1683d1f58a03d1bf2473d01db403cf600ea3ceaa2313ce794db3ce213743cbf200e3cba78423cafee803ca51e343c9f81c53c9f08733c9e943e3c7eb0e93c7bdb083c771e663c6977bf
  | 7, 15 => 0x44841ad0447f5f9c446609b644333198442b0710441fad5c43f8662a43f68b4643ceb0cb43cb05f943bdd24743b78a8843a00a7f43860e6143524e70434d0023434532bf43327a6c432b8d2643174d5442fd434042fad08c42f9159c42f8136942e47aa142c7653f429786a6429087804288fb3a428023ed4253ddd44246a26b422b496e4222f01b42147a2d41f8e2d841ef8d5a41ece84641e0677f41bf15a941953c0c4194b8954183d824417d64c2417c5d42417604ab4169412941588a44415846d041513a644138418941163ed44109dfad4103ace240fdf0b840e6327b40c5e9c040b7d67f40b04b7940ac8d6940a1669c4087a18d407c31f540677ecd
  | 7, 16 => 0x491357a74909972048dba13248a98b8848a0c9da489ad180488b4d574878fb4b486b9cc54860daab485e935b485a8312483a18a14833548e4829169248240f184816b57647fba7ea47f6dbed47de67bc47d40c8447cfee0247c65c0e47b9f59247730c8647629fd24761b4bb473a9da3473a6d92471a06f246e8148746d9577146d3bcb946cfadf846c815c946a5aa93469151e1466217a9465ec4094658d755463352ca461efa184613b5244605170145f4fb8345e8270445de9edc45c9387e45bd00e645b6924c45a23f734561370c455b33364559b20f453e04d5451cb28d451733524516de6e4516096f450d58f644e281d044cb4c5f44b0b53e44a494fd
  | 7, 17 => 0x4d3699634d2037214d1a63024d194e6b4d10dd8a4d09c6d74cfebf194cefaf374ceeefb94ce57f6f4cd1a6274ccc0f8d4cc68be54cc3be474ca53e9f4c8b8f134c87034d4c56410d4c3ee3be4c3db42e4c1de4d44bfbeabe4bce73ae4bc1ea254bb6a0f34b9921f24b7eba714b7cf24e4b7b1bc04b5cde484b3060ba4b2026574b12ef354afcfe734afc9a304aee95694ae809a44ac6b2644ab441164aae98814a9c663a4a9742bb4a7819a44a6cfc964a4cd7ba4a4cbebc4a31c2ca4a1749a94a06e3244a058ddf4a04c69849f28eb049f1948249e7b34149c68553498aeb9049875221496d74f5495c70c6494f19304949f5b54949db1c492e513d491a0958
  | 7, 18 => 0x523ac82c5227159e5226ff28522087b852084b2c520822f25205fd8a5202c82651ff9fc651cec26e518fb9a951602e41515565325100548150fcb6f250f4e59f50dd7dcc50da5c0050d632f750af841c509453695081680750531f885050832f5013ea854ffb3acc4fe884164fd966fc4fbcef414fbc04fa4fb750c94f968dac4f961a4d4f3dff244f2bb9314f1775264f1338b14f09552f4ef8dc934ec129fe4eba17464eb961684eaa1ddc4e83672f4e8225634e682ae94e5aaf8b4e5542564e4ee7924e47f1844e42b01a4e3ea2d24e31041e4e2e2ce84e1ca4aa4e10be834e089b954e086fc84defa2b84def43ed4deb64974dd9ec3c4d7c1ea04d541587
  | 7, 19 => 0x5608052e55fdc57d55f8209255f262bd55eaa36555e7a0d655d9162255b79cbc5593c9de55901c7955784b9c553eb09b5539a68b5529dc49552508445512431454f477b654e0433154dec25554c9caa654c74ec254b57d0354617bf9545e5daa545cd27954566bc6542bf39c5417daf8540efd8e53ed427d53d8282e53c3f8a45396906b5388c36c537f76e6537cb1a6537c49aa5378f2115359b3fb53471fa9533d603a533a925e5329a815532862f0531ea7f45315d082530f7a3a52fe543752fa680d52f219fd52e9b53252ca0c5852c6501552bf5a8352996d67528cf08452859c2a5277ab6152751fef5271f78f5270ec6c526f455b5250435052417753
  | 7, 20 => 0x5a0603555a03245a59e37c0159ce8f2059cb464e59c808ea59c482ae59b0e45a59a6b3dd599d706c596f62e65941420a5928ae0758f9f4ac58eb648158e3a88858c7437a58c2ef5958a7c81058a0143c58871ddb5874c9ef5868b5295862b63e58558d3658509790583ded8158224c15580cf400580aba2257db40a857986259578258d05769d3f65768e8df57520b7f574c8434574a3c07572879ea571af9ba571a964857106ce856f0d13556ed834756e255e956d99e9c56cd3b8556cabbf056c6698056ba74a256b838e556b59cc556b1551d56ac9100567be9865675d74f5668364256382b025638135156337c84562b44765618d88a5618d38c560989cd
  | 7, 21 => 0x5dfc82eb5dee6b6b5dad314a5dad15015da5e68a5d995c535d94e3875d6720f55d45a2725d37922c5d1815015d0c7e285d08d8905d05c6aa5d05a0265cf8635e5cef67b55cedb5f35cea7fbc5ce246e95cc5a5c95cb20cc55ca5bb045ca0a62b5c8c99095c55ed175c48820f5c46243c5c4617e25c2749f15bf745775be7e2d45be1456b5bd0ba145bcfb5ce5bcd8fcd5b96d7675b7860305b758b0b5b6d297d5b6624905b5840ee5b357ea15b26af105b0429155af64afc5af6329a5aedd26d5ae8b88d5ab8a9c85a9fbe915a9cf1fb5a910ab55a7e49e55a757c235a69b42a5a64b4d15a5f46385a55be6c5a39c8685a2cc3f45a2a9a325a28d9625a18df40
  | 7, 22 => 0x6271ccbe626f137a622d0e0962142934620ccf8b61eea8e661caaf5261c260a561bfce0461a3397a6197ab8e6178d6cc6144815f610ac7bb610a6b9f610788a560f6988460dd8b7660d6c195609f3da1609d6ba2609ba3ab60995c9c605c2bfe605adc256051f21a603fd012602bde88601d50b96013f4555ff7d54a5fef18d95fdec53c5fcd3a315fcb41a05fb986bf5f6c6d735f6459b65f4dc09b5f4c913f5f300e235f165cf25f161abd5f13a1b05f105a035f0fe0325f084a655ef8a6be5ef7b5895eb355125eb14dbb5e8bce515e8bb1c25e86d97f5e8670c95e7b8a525e531b045e46b5315e349bbd5e31bf615e26fa185e1f89135e186b815e053f7f
  | 7, 23 => 0x66465e47662e53226625159d6620cb606608fa686607f87a6602245b65f89ee365f1537665b0193b659b28f965819eda657665f0655c4e5a655258d6652273bc65033ab064e3ac1764d5f5f664c2c51364ba9d1364b7656c6493563e64825c096471544e6471452064565a3d64499c76642ae92c641fc32a641e360463fe5a4f63e43a6763d45e7463d1e19963cfcafd63cb509c63b72ebb63ac53e5639a5bfb63965c286395382d6376351f636a2e8a636342746358a853633e4e9d633cbe4b6336422f632a33a46325ca356324bf906324045f62fec6b962e9c1c962d0549d62c41b6f62bc2e5c62b4f35b62adb27b62a0b64a629e55bc6290ae3f6287f6c7
  | 7, 24 => 0x69ba488d69b46fdc69b423db69a3c3796990686169904ec96986998d697e6e45697c5b60697c3d596977216c696ec71c69548d2469506ea2693978f96923f25568fa1d1868e2fc2568e2355b68cf673f68cbe03668c5faea68c3f13e68a3fc9b6895d632687ddba6685576ae683ee7676821e50d6821124f681096896802b2e767f8c41b67e9fe8b67e36ec267d0bec567c3a34567ac52be67a62199679b211f677b6538677670876768cb396767de4a675c996667598af76746487b6742a7d36739e7116728f1d76722c013670c829366fc2b5266d864d666d7641166d5e2bb66c18c7966ae5133668c78806678e44966531f0b664bccff664bb3f966484c30
  | 7, 25 => 0x6df9a8166de2735a6dcf6dbf6dbdca856db7b10a6daf0a4c6da035b16d980ae96d72199c6d4cc7806d4134c46d2e0d196d2479296d19a2926cfd717f6cfba4ef6cda2eff6cd890556ccddb9f6cca26066cc649a76cb455396cb058c66c8da8be6c894d266c873f416c7692176c7197d26c5d213b6c4760526c4401986c3e00fd6c2da2a36c24c4ee6c2278c76c0ecbaf6bfde0466be3a51b6be376786bd9db566bc7b2ce6b9b9cb66b6f4ef26b6b65bc6b5255246b5216e16b38a08c6b158de06b0c64cf6afd64966af75d956ad963c86abaf32d6aa9d6126a698cb76a5db3226a578aeb6a231f4f6a20e39e6a18a62f6a17c7b06a161b4269dafde769d2fab1
  | 7, 26 => 0x722f62307224683271ebea7c71d3a02871cfa26f71c45d7b71686d2e715adeae71347e7f7124adf070f6156570f3945670efc72470e680b970e5328170ddc82b70cd5ae470cbec1270ac39d170813c8d707fa669707653cd7060cb4f70599449704a65907039e2087026e8ed7019dcc170176ec0700eb7ac7002bb1370025fa86ffa923b6fef05cc6fde315f6fd35dfb6fd024f66fc2e55f6fb2fb396fa7339d6f9bd6eb6f976d6a6f8f93f16f6e8d686f5dcd2d6f2968226f1b3ddd6eec8df16edf7c9c6edb83966eda19446ec61ca46ebd30cf6ea5f25c6e9f61156e9f0d0f6e9604b16e7b8b376e550da16e25ed676e23ace86e1562e76e09f0ed6e05b5cd
  | 7, 27 => 0x765f42f57647eb1276443b0a7631c5f17625fb8f761777c4760c4d2f75f83f6675f7d78c75f001ec75c905bf75c09d2d75b76f1575985b987594b5087590c5d1756756de753c1a057527fdbd751e1d4c74fb6bb774f972b174f73c8a74dc14e974d9759b74cc570674c9c23c74bb12fe74a7de20748913ee74730a6574653a04744d33b17446e12374381a62743129e8742d53827412504373f750a373eac0f873e7dc1673e4978d73e47c1573d9220e73d5181073b11193739d6ef27384b3547375849d7371dd9673676f88734d3476733abf777318ad1473125d1273125b8b72c7a5f272b04c0372a641717293407a726581d4723f8fd3723aa9bd7233e9a8
  | 7, 28 => 0x7a9de2df7a6bf5b27a5931837a50426b7a4314677a3e79807a372d217a0b8ded79fd2fbd79fc07f679ef6f1079ee01c979e743ee79d94eb879d5350479a6a93479966c99798c309f797257b3796d3e7d796200be7903deb678ec302a78eabf8178e3fc5478d0df7878ae1181789de8b6789627c6789571ab7890a13f7887bc0378823c8a7881ab04787867b8786dfc59786911c57862d689785ddb12784485a6783581f4782b90ed78130aa3780bf5367806e96477e1ca6377df76e277c708b577b45ddb778f2233778b3aad7773731b7771a6e77750096577496a09771e700576fe0e0e76e3013076dd9dd876bbf7e376883f0f767f0fcb76790efa766a83c4
  | 7, 29 => 0x7eeb3ab57ee8c2977ede64a67ec979357ebb02347eb5102b7ea84afc7e9f7f6b7e84a2407e7b7a9d7e78e3fe7e76f86c7e71d2907e6b005c7e62c7897e37c5be7e1ef2e07e151cff7e0700227def11c17debcb257ddb6c327dd66db77dc78b817dc7732a7daf3cfa7d87da7a7d87c3987d521e6b7d4b8dba7d2554457d1c992e7d0f38987cfac11e7cf70da37cf4097c7cee56067ced947a7cb311f57c821d547c7e1f537c5a9d587c3ca1177c1ebfe47c1e4b627be0e8de7bd6da417bd0f3f77bbd92cb7baf134d7b8055d47b7c8fb07b77e79b7b594b057b3657e27b2874407b147ccb7b103aa87b0dfe0b7afe1dd67aec94027acabd817abe47b37aac77f8
  | 7, 30 => 0x83b647ca83b377ea83aa5eb08394a9d48342e145833c7e94832f88fb8315c7328302b3d682944ec1828b485b828a46f3827719248276723e824705c4823fe56f823c15fd8236cb1e8220a677821c663d820876c58200dc4781e100ed81de8ea081957b358176b02c8168cc8a814c09da813346f98106891180f77f8180df4c1680de33ee80c69aef80c5100980bb9d7180b8801e80a53e7c808e31278084d4d2807f8a09805199b4802a692c8024bba78019ed817ffd68267fe5b2e27fe3ecab7fe1132b7fda735e7fb87c877f8e9d3a7f7439d97f5b88137f4a638f7f4922517f34c9357f2ae24b7f21f4997f1dbf9e7f1a8fd67efbf2597ef7c8007eef988d
  | 7, 31 => 0x8856635b8850fe1e88432cab8838fbc38806956e87db306f87d4a50f87c93d7087a34c43878ced4e8778d80887749ead87693cd5875780d2874a4a0687499d30870c485c86f1b24686e1696f86ca10568687ba56866c953e8657e53886453eb9864345b386412037861a5c81860c2be68602dca985d6dadd85d4446885d2e6f085cf5b4385c93bbf85a804b885a3bc0f8599d41d85940efa857f37778574e5528568cd8f85575c3485437c808539b2dc8521cc8f8515b8cd850cdfae850b95fe84f2d5e084d9565e84cdc56e84c8f40284c0237c84bfbd7584a52c198480b0328444c72a84430e1384366cf78432d450841371a883fd68e983facee083c148a4
  | 7, 32 => 0x8d0895508cfa119c8cefa32f8cd297818ccad26d8cbb13f68ca1c75b8c98d2ec8c8d50fe8c89107e8c78d5b38c7501948c4cf9f68c3adb488c39f18b8c13567c8c030e3a8bf325a88bd6858c8bcbafd08bc200e88bb2b8e58b9d35428b6d2c9d8b6acf598b6a2f168b5cebb78b55b5f88b37c86b8b34a47b8b2d69678b1eee678b0c298b8ab5c30a8aa94f158a8858d78a7ad5648a7a9db88a22a43e8a1656d28a0a542789dea0d689d7460b89c21aea89c128fc89bf68078999bfdc8998ffc98951f32e8944bb88892848738925f41588f0764588d4a70b88d4431e88c8180d88c3bb4f88c355e788a97277889e5b528898b694887bae82886e940c88684023
  | 7, 33 => 0x917a50eb916f7d5c916199ba9150aeb29134f8e990f6af8390ceedea90a4b5609094369190795527906c0573905127159041599190211671900d98038ff6a4168fe691558fcac2898fb464b68fa3c7cc8f7bf8f38f6f7fe28f3647458f2f8aec8f1cf8068f155ba08f1133548f088a868f03ca238ef536da8ee6b5b58ed6728c8ecc8e8d8ec451bd8ec351418eb577b18eb0c7188ead3fb68eaad25f8e902fad8e5910f58e46ca478e3d634f8e37e49a8e3270a98e2a20bb8e0fbf168dfa8a278dee36a18de7e7f48dc02d048da5d4788da11cc88d9ceb668d8425078d8031598d7aed198d7869e68d76345a8d4289378d3bd3218d2a939d8d145d498d0a84aa
  | 7, 34 => 0x94b989b194b701b294a11c32949c5780949410e39493f2d8947cc7b29475b1e39466b5f3943dcb61941fa722941f7fc4941f45fe941c74639418d2ec9413414f940b25729400e2b093db5acd93da0a2093d56e6b93d426c093c5474f93c41c0193be201593b95ce393a54b62935ab4b6935a14d493593a8c934ff48a93384e8a932ad5c09327034d93263ad99323bdfe930c846492e5ce6792c8c63892b1663592acd3a992abcd5d92890d2d927da662926dc3e9923d794b923924e792352ad9922be147920b519791f2313691f0135a91ecb7d991ea244691dab36f91d3f18391cac90e91b8a0d191b813ea91b629f491b5b16291b1205b91abc49391869cbe
  | 7, 35 => 0x98c4b6c89897bb25988b180e986311b79836ef269827a1a8980dc9929809b5f297fd6b5a97eea95497d96b0b97d1cea797c4975d97b2375997b13a8e97941ecf9785ee349781008d977297229767597b975f76de975793bd974a88e2974a5a3997356364973444a3972d529c9729b94e9724c77e970e481796e7d77e96d013219677bd2a9669ddb7965c9589964ecda7964c72dd96444fef9635ae2396305e10962b5712961cab359619386495da1b1495d6492b95d1f82695cc8b0495c9546a95c7433b95c3b19895bf9f2e95b8ff4995aea5ed9595db79955cb4e8955beb7b955a7cc09556175c9553881e954d6df6954c91e49517d5a394e3bf9394da3a1b
  | 7, 36 => 0x9d7453f39d7137169d5d266f9d132a089cee05e09cebfdea9ce503cd9cc7cc5f9caed7489c8ac0209c79a6219c4613889c3461a49c0123139bec94a99be2b91f9bd4a9df9bc290909b6995939b5bb1f19b582d4f9b53791e9b2dce579b2a611f9b25ec229b1d4b609b1a9d6d9b1514779b0e75849b0132a19af3a5179adaaa209ac71f4c9abbbe959abb768e9ab8455a9ab0844d9aa9e49c9a8bf7aa9a759f419a5a55db9a56ee569a4815a89a43ff869a3db8bf9a399e549a1dcd2a9a1dc3629a1c8ce89a199fe19a05b94e99e5a3ac99d7264b99d1a7bd99bb987e99b83634998e521e996dd3cc996bf053995421089944d26b9940d3cb9937be1a98ed5ada
  | 7, 37 => 0xa1607947a14a8c27a13e3f1ca138fd27a11d5534a1146739a101dc92a0ff525ba0de5c31a0c9df3ca0b0d0eba093d74aa0855b69a0840dbca07a6a93a06bbb55a05bb1f0a057b4f4a0522798a04acc1ea04743e6a03a73baa03392daa028cb9ca027b6b4a0277048a023c6999fc81bf19fc674529f95246c9f8844ec9f7bf9f09f67cab99f607b5b9f56ae149f55c7409f48ff2f9f31eb719ee59cb49ee4564b9ed653409ed42a8b9ec683329e8fb9389e80f06c9e7b41be9e7167139e60f45a9e5b2f2f9e4ff7719e33d4ec9e08a8109df4f9a79deb9d439de491ff9ddd9fa89dd249f19dcf7e389dccd3d09dcb74239dc5ba499dc17d239daa7bcd9d78660b
  | 7, 38 => 0xa57db4c8a571e416a56961e6a560ab03a54714f0a53f8738a5329562a521b2e4a51dfb43a51841d6a4d4300ea4cd209da4c4901aa4b3720da4900469a47f45e5a473baa0a454edf6a4428a2da4414996a43fb11da4234630a4232d48a419bb41a3f6f2dea3de66afa3d9c2d9a3d1a40ca3cc32b4a3c3b2faa3b74bbea3a86329a3a3d1d9a3a12717a39a85eca3625f11a35de210a35b4c3ba34a1e4ca33be304a333f748a32d150fa304b735a2fae475a2f38e3ea2e496eaa2dae39ea2c78c72a2b50c6da280c122a26fa34ca2664e8ca241a4fda23ed8b4a22151bea21c5613a20a3765a2066a62a1f4e361a1c22db6a1bcf586a1a20c5ea18ed7a9a18a3923
  | 7, 39 => 0xa917ebcda902c6c2a8e6f272a8e11366a8bd2881a894d850a87357a6a8697853a863ba4ca8612d33a84a90f6a84135a5a8255610a804b95fa7ed6f8ea7d16140a7c10480a7ba6418a7b59551a7a821cda79c234da7919135a78974f5a77af1a5a779f794a76cd643a76b4f4da7683111a7635bf8a75d1072a7352dc1a72e8ba0a721042fa7171d2ca70c7473a7070867a704c7d4a6ea9da8a6e55fc2a6d1c606a6c1121aa6b5c86ba6b0199ca6a6d81aa6964205a6602b3fa640a41ca63eab4ba6375980a6350d97a628d244a5f87e3ba5f65da8a5f1ecc4a5ef21d7a5d302cca5cc6a95a5c927e6a5c501b7a59d7b87a59a240ca596fabaa592a1b1a57de989
  | 7, 40 => 0xad5c62cbad4fb26fad3d93c1ad3be70cad2bb445ad21d1fcad13ee5aad00c023acfdeca1acf6fa26acf2e6cbacebc603acdd8d93acd64ebbaccd493bacc1cb79acb391a9ac8550d0ac613662ac3db7aeac26507bac203c81ac12f907ac0f0be6ac08d977ac0704f6abf9e0bdabd61055abc121e9ab949502ab65e7feab63b88cab4fbf2fab49c28aab377bdcab356b88ab20a736ab027ed6aaf7e2b6aaf36980aaed4e9baae73d3baade6832aabd82d3aab955c8aab912e5aab28a67aa996aeeaa939139aa5027c2aa46866faa452991aa4263d7a9d49067a9c34916a9c2e99ca9bb4e09a9925c3da988d27da987160ea9801ee4a9704008a94b83e0a946f7e0
  | 7, 41 => 0xb186b1b4b17f7c7eb176d427b165918ab158ad0fb14fac8db1498684b146c193b145b7f1b135d172b1200722b0e12fb9b0c57697b0c4a235b0bd8805b0a94937b09f473ab0912b08b05b9922b052e304b044ba39b0443e12b03b1c5fb0316723b02b52ffb01ed33fb0161ee7b00c731fb0040039afb5dacfafa392a4af9a1b56af957413af949ca3af7e5c2daf78aea8af4d78baaf4456e2af37dfacaf368f00af2514f9af1869e6af0c0464af0aef8caf0656dfaf009d22aefd9f21aedd696eaed5d7dfaeba08ffae8c1e47ae882697ae55d511ae44786dae40f7faae3a7babadf95653add89541adcd7a96adbb5be8ada14ab4ad81abe0ad663d78ad6516d7
  | 7, 42 => 0xb5a0a8acb59cf503b595f587b58c339ab581834bb57ac8adb5789ee9b561677ab559db5fb558942eb554a760b53ea0b5b51960c5b501fe01b4fddd0cb4fc39c8b4d28f2cb4c08736b4b08363b48fa638b47fc8dbb466e83ab4660b32b4646e5db4603763b448d8a7b41f3c63b413d836b40748eeb3e3cae7b3d88913b3a27b62b37940e4b36c5df6b36c0fb2b3686ebfb3520c41b34d471eb341a868b33dffa7b3246ad4b3215fadb3162dc0b3129c5ab2f35618b2ed23ebb2e78f07b2e2d239b2d6c33fb299699db28cc84eb270e428b2536222b2466a4cb23f27e3b22e5d43b20860e4b1e9f931b1dcc1b0b1d6afccb1cdb263b1b83d18b1b80fbab193fd03
  | 7, 43 => 0xba601c8cba5539c2ba4dfb32ba3a7919b9f8020cb9dd9279b9ca7d3ab9c48415b9bd2aa8b9bb368db9a8cac8b9a5abf7b985498cb97a58bbb96cd53bb96455b7b95c709cb94761ffb9414607b93a9098b9238bb6b9223513b8ddbb05b8c8b134b8b4c543b8afdd4ab8a2345fb88ec8b7b881a6f5b86683b3b853ae0cb83c6ce3b82780c3b826e967b7d57de9b7beecdcb7a8f6efb7a54ad1b7a5073eb7a3cdffb77c5827b77bed4eb7630317b7401fceb73f38ddb6f1867ab6e2d1dcb6d95c73b6cf96beb6be395cb6a66bffb6a525bcb6837379b66db2f5b645a547b64186c5b6358400b61ab201b5e1844eb5df9bc7b5d3bf43b5d34d7eb5c304a7b5ba85f3
  | 7, 44 => 0xbe9e0d1dbe8e52e7be69df7cbe652655be6189abbe54e56bbe4929dbbe486c5cbe36b069be2e1f05be29aebcbe1d3d89be1ca4c3be1300c5be04ba19be00032fbdfcbc5bbdfad6fbbde55f88bde508e2bdd6d212bdcd0c10bda2ea98bd926250bd8cffe8bd6d1549bd63b217bd603f2ebd5c6ceabd2dda18bd197d31bd17c943bd16353ebd124211bcf98975bcf5f396bcf15a4ebce5a140bccd3c32bca5717abc8cd216bc885194bc4e049dbc3b9256bc1d1430bc08914dbbfb3c7abbecc5edbbec788ebbb4f983bb806acdbb7a6e24bb6e97dfbb6bf353bb68a802bb151e4fbb091317bae7935abae2b179badc8e4dbad76d08ba98f8e2ba6ddb7aba62196f
  | 7, 45 => 0xc2023a04c1ffad26c1b1df49c1b1a64ec1a44739c16eae9ec159350cc157bd32c14d8895c114d755c11499b9c10c93d2c10adb92c10593c9c0e7a473c0c3705dc0b58cbbc0b195f3c0ad9bb0c0aa5d7fc0a7fd53c09fd083c09f1559c091d8acc090a6a1c08bbe84c088584ac0845665c07672c3c06ae177c06606e6c062bd7dc05ce08dc053e838c0511894c050f8ddc04efcebc039cb29c019e591c0178e5dc005c2cebff50da0bfd73578bfc27170bfb0bb14bf8928b0bf851e63bf653cc4bf487896bf195232bf1361a9bf12c69abeff635cbef4850fbee03f94bede261abed6e330bed1f422bec4b84bbebac425beac5dc1bea6fa69bea165c7be9f0fa5
  | 7, 46 => 0xc686c8f2c68530b0c677c7a3c66f5ecac654fc98c64bb21dc6441140c60d5ae0c5d82793c5c629a6c5bb7c3bc5b84604c5a7e8ddc590c57cc576e732c53b428bc5367578c532c1fdc4fda151c4f17c22c4e571b1c4cf5180c4c41dafc4c06a34c4a34fb4c4828b8bc47f9b7bc4775350c4755f1fc46e2e25c45e3e13c45b15b3c45782b4c44213a5c43bc065c43040dac427aef5c4085248c3fc8378c3f04a81c3e51636c3e22da4c3cd2470c3c143e6c39b87c4c37df2b8c3638169c35a0575c33155b1c32e1f7ac32ceaeac30f82eac2f087e7c2c7b85cc2bf3383c2b8271fc2a56e5cc27ec8c1c26e9b1ec237bdbcc2308c10c22f4791c22b236ac20f561c
  | 7, 47 => 0xcad1ba8acac785dacabe2c2bcaac0d7dcaa8f2f0ca99f9fbca809efaca6ad61dca5242a8ca370778ca24a2e4ca17292dc9fef2f1c9fbc37dc9fb10a3c9f3d846c9c45eccc9c03996c9a14cb2c987d658c96fe6b4c940735ac93615f1c930a359c92b194cc928a34fc9270b81c900de10c8f98b0cc8e2cba9c8c589dfc8b8c183c8b2c915c89e0ee1c87c4895c8607001c86001c5c85246a6c81b12f1c8038ab9c7ee1838c7e24d44c7db80e1c7d97eb5c7bad76cc7b58e37c7a5f884c79e44c6c75da8f3c75bc938c7477b25c73f73a1c73a3842c7230208c722c4afc708d5a6c707559ec6eb512ac6e3e083c6cc81b1c6ca0f67c6b06b64c6a40ad0c69e7be3
  | 7, 48 => 0xcfffa44ecff7c399cfed907acfed2907cfd785f5cfa62b1ecf8adf10cf80cba4cf554b94cf3dbcd6cf26d599ce99c02dce9359fece8f36dcce6b659dce43ae61ce423197ce314510ce2de902ce1f2662cdfbffc3cdd100f8cdc8ba32cda2de4acd745328cd6cfe2dcd65b544cd4803e3cd4016e2cd3e8796cd3ae17acd2c15e5cd242085cd1c0494cd18a10accb37034ccae100fcc86101fcc85fb9ecc82ff76cc7a28d9cc6e980bcc6e61f3cc6ca3f1cc67d89bcc5e9a47cc4e89a5cc414862cc3c99e2cc3c7c97cc32d0cfcc32a41fcc03e04ccbdf3f38cb9fc35fcb64923ecb5012d4cb4caac0cb46da6ecb3cd9c2cb3a78bdcb1e07d8caec6a76caea07e8
  | 7, 49 => 0xd40806fed4034e1cd3f580b8d3d3e2c2d3cc6acbd3c82579d3c51035d3c35b2dd3b131d7d3a8e0f7d39eec29d388e184d384b116d35f5289d35e21b9d35d4250d342b7c3d338bdb8d336892ed323a349d313bffed2e4209ed2d954e0d2d53f1ed2d4b27bd2d200f6d2b65212d28da698d2824f4dd281ea23d278c520d271ba71d2621a14d2514b88d24a03a1d24558f5d23c8d64d230adecd22f524ad2282778d21608cad2098388d205b6aad1e29601d1d4b423d1c7e360d1c63222d1b1b30ed1966206d190a767d18d030ad17fd6a4d1793065d17926fdd17225bbd1625c5ad130e37ad11415f4d10ff778d0eed897d0b79fc5d09d9fafd098916bd008a737
  | 7, 50 => 0xd8006828d7eea344d7e0bdc6d7dce4b3d7db0a89d7d7b214d7b7ad4dd793416cd78d8d2dd7806269d7781e3dd76dd3b0d75e8d0fd7455584d730eb34d7293679d7154d41d6f28fdcd6f1bbdfd6e83ad7d6e65497d6e43372d6e2b88bd6ccca3bd6be936bd6b0802ad6827ea1d67f8c10d673bc16d669bb3cd649e5ddd64732f5d631ba0ed62d1a2ed61f368cd61a4d78d616fdb9d61026d8d5f30c2ed5d51448d5b44c55d5b41e40d5a576d8d5a374fad59668bcd57f7a4cd56cc6a5d5619c4ad55cd284d558a97bd5485b4cd546738fd5220327d51d6919d5092c8ed4fef663d4e5f105d48c9e9ad481a302d475a5e5d430d163d4283aa2d4191a0dd41890d1
  | 7, 51 => 0xdcb4a41fdc990143dc79da45dc6a6cc4dc65b411dc6028d9dc47429bdc15be7adc14de50dc13b6afdc0b8b92dc080ac1dbff3966dbd48203dbc0f0fcdba270bddb94eee6db812237db61cf48db4ac3addb48e004db3dab48db37e26adaf71775dae88803dae3d806dad3c4a1dabfe321da8de37fda868036da7c49b4da753f05da6a175ada5dc6deda50817dda4f6143da413bedda3f7e8bda067d68da05cd18d9c3afa4d9aa3c93d9978dfed994259fd982c8fbd974ead1d9137c0cd912a137d8f349e5d8f29331d8d63aa6d8cbd40dd8bef6d1d8ac13ecd8835026d871e3f2d85a9eb2d8454d28d8443fbdd8316a54d82f9641d8114742d80abb2ad808765e
  | 7, 52 => 0xe1c1c407e1a6a403e17a72cee173acfee171c2dee1469ddee13a07ffe1231cafe0d36f7fe0cee255e09835b3e08a5211e0783363e069de67e06117b6e0500651e0413963e02ae3ace010dfbae00d90b2e00571fedfc6ffc2df99d6a4df7be3cbdf6e211fdf6ad04adf382235df0bc77bdef54073dee4c313dee0cbf0ded5a71cded39494debc3eecdea5dff7de9976eade996fb2de9849e3de94f8cede8a8201de62c61ade50ece8de4e3778de4dbcd2de351d26de25f21ade1bdf38de182a38de11150addff65f2ddc3b88eddb712d9ddb228ecdd9fe76fdd8d0e29dd8b110ddd864f99dd4c907edd2587bbdced4dafdce97599dce8cc04dcd80bdadcc9eefd
  | 7, 53 => 0xe5b4aea5e59d0d2be5877c0ee5752c6ce56dd178e54da510e542f83be541dd61e53aa980e52648e8e51e4760e51bd320e50d18f3e50cd6afe50845f1e505742be4ddfc46e4dc8699e4b843a0e4b55a7be4b2c0f1e4aea01ae4a63fcce44a5e60e437d42de42ad462e4247b2ee3e78eb3e3b83e5ce3af3956e390b449e38f2d78e38d9811e3866ba8e381f648e3764d97e36ea3a8e36a7336e3518b52e3412cc1e3156161e3154e4ee3032fa0e2fc6deee2dcb27ae2d32023e2ce3704e2c0314fe2b7708de2b50a36e2a13387e29557f5e28aff25e28a04cae2785dd5e26c0d58e2405f3ae234ff62e221226ae21911f7e2178fcee206060ce1f74cd8e1ca8d02
  | 7, 54 => 0xea997467ea8b3a97ea8706daea698b8eea59e197ea51b237ea50b532ea31a50ce9fd841de9eaae4fe9e08265e9a4ea40e9840b59e973b10be963f38ee95bf76fe9430aa7e93d90ece93d8c93e93b0ce9e93a5caae9128ac8e8d36004e8cf8ba4e8cb3923e8c7fbc5e8c6e714e8bab8e2e8a90bdfe8a1e7e9e86005fbe85d33dbe854581de803d04be7f62c92e7e40de4e7c18b14e7bb79b9e7a81ddce79d5b38e78ddb80e7410002e73ba6c9e73af1a6e7253829e71f4036e7100fcbe6e4ee01e6e489dbe6e3c11ce6b6f618e694d16fe68f460fe6711f6ae64b0094e6449e4fe6341ff9e6318b73e626c786e625a1b7e6195402e5fd94e7e5fb0077e5efa957
  | 7, 55 => 0xee985603ee91d2c2ee4e8528ee343295ee33f0d4ee12c54dee04b134ee00b611edd69c6fedd63798edc1daccedb87e68eda2ad41ed9f710eed9c5f5ded90dda1ed8d83bded7b3b92ed53f630ed531e88ed455d7fed41d782ed26731fed1c0faeed105b43ed09f100ed08e3c9ed00522aecf958ccece2987aecc3e813ec6372d5ec5fcf85ec489e51ec4713e2ec452fadec3b58c1ec1a7a9bec160347ec127ce9ec0546f3ec01c0ebec01a134ebe9c0b5ebb44423eba52384eb9fe688eb9651bfeb9304d6eb8f5511eb883869eb80d15beb781bb7eb6474eceb5f51f7eb5c844eeb5bcf4beb576e8feb406b8feb1b73d8eaf6325cead54e4eeaa78c21ea9b142d
  | 7, 56 => 0xf353622ef34a8132f346e419f31a1c8cf300d86df2eb8045f2d81a6ff2d2b8d4f2c6f385f2a7c4c3f2882c51f280ddebf26ffe3af26e249ff2437e1df2358b48f205c88bf1e29650f1ce1097f1be3c8df1784439f15bb8cef156304df153a027f1411580f11de759f1195156f1167821f115b5b9f0f9089bf0f73096f0ec13fff0e80b01f0e1485ef0d81ed1f0d78073f0d31038f0cfaa24f0cebdb7f0c49457f0be3d76f0a4ef4bf0799319f06c71b1f0650a77f060b86ff04df3e5f0296f4defcabd2defaeb364efae69a2efa703a7ef9f5d88ef95be8def3f8a25ef341603ef2ef44eef2c4c96ef20880fef0d7a60eebbf367eea09446ee9c0daeee9b2297
  | 7, 57 => 0xf833c14bf82e5cddf821a1bdf8037aa5f800cd8ff8000cb0f7f54a0af7dd01ccf7d3daa6f7ae3710f7944e70f7717167f74a131cf7428814f7420b39f7229d44f721c153f7153a95f710fef4f6fb34a4f69ea72bf6920647f68f2ba7f68e4a3df67ab570f6782e31f66671a5f62f77eef61649e1f60f6f16f60e6587f60d4914f5e6870df5c420aef5956cdaf586dc29f57ec026f563e839f54a0a26f5467e2ef52de445f517993ef50e11a5f50c685df4d0f0ecf4c296b8f4b54e36f4a423e9f48e01d5f46969daf4635419f43f2e9ef4211c37f41fa3c3f402933df3f871e6f3e6b4a2f3e12f91f3de57a4f3a8a818f396896af378519af3733036f35d005e
  | 7, 58 => 0xfcbfc7f0fcbe9363fcbd4b15fcb869f8fcac7d7dfc8be65dfc611810fc3926edfc2e2d00fc2978a8fc24ab7bfc1493defbc42e5bfbc1bc8dfbbcb1d0fbab290efba7f2a8fba175c2fb9c1d90fb88fb78fb8694d5fb7bd62efb62f4eefb56d375fb50f6a5fb3e6e67fb2bed74fb2be108fb2abd33fb16a3affb10d8c8faea6e76fae88c98fabf7c7efaac740bfa9321d7fa8eaa6ffa5b25cafa5803edfa25ad8bfa1d55e6fa01bfd3f9fa86f7f9f2d9eef9b355c2f98630cef966a265f9502422f93a5051f91c22e6f9091736f9072933f8f541e1f8ed3357f883b6acf8806e93f874971ff86ed2d7f86c0bf7f86b1df6f8697190f85feedbf84408b9f839c25d
  | 7, 59 => 0xffc4e429ff9ff7b5ff98582aff86098aff7d1322ff7887b0ff640b3dff5111d8ff4da10aff46578cff3babfeff1510cdfee73185fedd3cb7feaac012fea4321afe9066eafe846103fe82066dfe69f639fe559d87fe547aa8fe3ebc4bfe15900afdf4da4cfdeaed64fde47742fde21811fddd6bbcfdcab952fdc30601fda5885efd90ee05fd414fbefd3ce5b2fd3a4cc4fd321fb9fd201151fcf305c1fcead73c
  | 8, 0 => 0x140ddc3213b478a2134220d9133606d912c7ac7e12b5374512a036a6128177ed126f593f11f546a611c9fc59117fcfcb1157a4901106cdc71101c9f510eee49c10bcd6ce108a8de80f970d4b0f88aeee0f1c517e0ed133ec0ecd7e060e532e160db6ae630d359d660d2e3d660cda57470cd4669f0cc838990c9500f20c041eab0b203b970b15b6280af1fed60a9f6c030a4a180909efeca509d69a7109703723093db680092808eb0907828d08719fb808165c6807f0d02407540f0806d33f740626d89104be9b5d0451cc9a0426a5410346c6ec0327c545026f3bc2020fff7e01c0cf2f019bcd0d0193adbd0132a60a011dc73700f26ece009cec3f003d46f1
  | 8, 1 => 0x2563fe192547379b2538d78524c4815c24ba3ed6248349f2244d7067240356ad23bebf2123937e8522b3913a224f4f822238b79e21d460ea21b4474221a9023c214b27412136416c20bd10b42085ba6f204508b51eb180c41e586d1a1e21c84f1dbf2e791da0f8bb1d42c60e1d3ebfa81d0c61251c91f0b51c8d2d2f1c7f660e1c3bd1d81c1160c61c02e4e51b54b30e1b36540e1ae554351ad3e37a1a51558f1a4bcaee19b15e6819728323196926bf194eea6e194d07b4193f069f1917953718daafeb18b98c20180f157b18097fbf17c02815179ba5681773f9151703b38d169f5cd9169ad4dc167ebc1d167506e1159b56a614f312d414c25be7147be17a
  | 8, 2 => 0x3f643da43f521ef63eca17bc3e22f7d83e0da1cd3d9f9c853d41059b3ce7d84a3c79d3023bcc4b8e3b9517d93a4a87f93a0bdc63392a1219387f886f37a1d1e4376a4f6936f7f7a0368f6cac352b3a5934bca48e33e83ed833c0c90033833edf3354954533513a60333c765832db8bcc327c9e7a3265f79931c32ec331b30d7c315f0dca3150d6fa3116eaad3069bd2d300d39e92f1583e82ee9e7722ee5f83b2ea7d59d2dbb214e2d6782ad2d2b64b72cf45da32cc710002c9d909e2c8995d12b7a0cc62a9cb8fe2a53615b2a5066c52a339e292990644b292c0d972900b4f728707047280d857f27d93e0027a4a97827928aca26dddbc726c74c0625e00859
  | 8, 3 => 0x509f8ca350637a814f85907a4f1c75a54ef5be6c4ed13bb34eb1e7524df64e9c4def43ed4dcff4e94d476b1d4d2f3c8a4cae6cf64c8d80f44c1b292b4be20cd84bba97004b550f714b0d46544a93910d4a258bc549dfd61949c137dd4937a4af490e14d7482cc71147e56217479295b94749554c46d9577146cd9c50465f78f8464f440645a22c6045900db2455fb1d04541e848452bb7f644aae862440fed9243fdcee443ee7c4343dd8b4143cfd02243cc419643cb072843a4cbbe438a0115436b49e5434d744142b7c1be424b4c7341a234a6412582f0411da5b740f62fdf40b9cff8409e34a4400015073ff1a89f3fd89f2f3fd242ec3fc0243e3f9ad395
  | 8, 4 => 0x67108e52664b1a336640f86d6616fde36608c413655e0be164bb1a68644d15206448c29f6438425e63dabd5762a0b64a621b7fc562125aeb620d6f8d61c88a10619f6a456131850560c081b760bf4dc960965ffb608a602b60364b425fb55da95f6ce3e65eec2d245e6214035dfdbd4f5cb7917b5c6c86d75c0fa18f5bf8a09c5b8a9b545b7badac5b1760205ab5abb15a44828159428c4e58bcfd2358652e3d57520b7f56cdce4e56c6698056a65876567ab1f4567057c4563a3637560409b25516b86d5514da2a5400b90d53d9433553ad13b6538ed0be532569085310cae852d41b9452377d0751f0701b51bbbb7551529dc45123e01950ba5f8b50a840dd
  | 8, 5 => 0x78d7caf178ba6f2e78a93579779b444e773a3b4c76e1ad9c76cf8eee7673e45e7663a7c67651891875a337077530df3e751d0c7d74e1c74f749f06a7749a204b742c1b037414985b740279ad73b74bd9739f2b3973793d2473125d1272f58c2c7278be20724ff73c71e3fb2171801e44712a2db970821968706ffaba705b213270519bba700149d46fef2b266f36b6b86ef5db166ebd78496e3ca8b56e05b5cd6d97aec66d42739e6d16df326ce0bd3b6cd46e566c96dad26c8cdfa26c7692176bee9c076a8b03dc6a75398c6a20792e6a18ac136a0e5a8069904ec9690b0d3968f8c50e68866d45686021f6685bd80f67dd590167a3692b67360e8c6722ad00
  | 8, 6 => 0x8cb80d3c8ca877188c90870c8c5ba5cf8c53b6888c48bc2d8c27a7848c0b847c8b9a7c8c8b992cb38b3625d88b1d15ca8a3f96dd8969c355895dd9a18899f1fd8875e2ba877f470c8726336286bb27768646d6de85db428985b3ccb185a804b8859d96c685823cea84d0ab2d84135e958402ce3784013fe783b31a7d836cb1a683490ab083199136824ebd7681d2870381477311813745fe8130b34b8128f3f38124f5e7810644fc80d29a398077f719805efbd87f82a65d7f2d59fd7f1e4fa97e2a903d7dd7bdf57db3707d7db0481d7c1b05047b84bff87b4367897ac3e1087ac297f57ab727867a6a09bf7a5bb7ea7a5ac63379ff8fe97985c097795af538
  | 8, 7 => 0x9ee8568d9ec303e29df24a1a9de491ff9d717a869d3b975e9cf9c3bc9ca6bdbc9c6b500d9c4dfd449c31e4e49c0a3ca09bea8a5f9b582d4f9b4c7f429ada27799a8d182a9a80d3c49a7af97c999e3acc991cda3d98c8770b989ed4679839f57d97de4ccf97b7adba97b3be8397a2ad88979476b89790a9e0977c745d97181da9964fc4fc95f9626495cb9afe95b97c509595db79956af0e495546bd094f8991b94ea21509492ddb2948431fc9477c9879406f9df9301e1e192e1305c92bd4609928a0576923c767591ffdd0791869cbe917f8e97913e368f90970119907613239021fca58f95124e8f87e3d58f66a91b8f0950aa8f0252678ed4acb68e96f8e1
  | 8, 8 => 0xb49043bcb401a675b3ef6d88b3c7f7b0b25ec8e9b1f1f8aeb1838f47b158ad0fb14a7c74b0bd8805afe37ca7afabcd08af8e44b8af7aafbbaf3bb977ae6ff2a8ae5dd3faada97aa9ad48081dad1f9a1cacab5189ac719787aba98afbab858806ab2b8525aa7319c3aa70fe3daa6baa8ba96bd003a9536d8da92e1f67a91c00b9a906a98fa8fdcabba8fc3611a8f48ae1a8dc75baa889de48a7787976a7697e48a7420870a6bea662a64e8b36a643b4c5a61c3eeda5c5513da54e664ba549f6c7a52b97c7a4c9dd97a4c92733a451de4ea42a80b8a3dc3944a3d3d878a3ac4ce7a26835d3a203df1fa08ce91fa05927dda04f7c21a039bc459f9b20929f36c9de
  | 8, 9 => 0xca965058ca94fea2ca93785dca8c625dca5896e9ca1e5d15c98e47ffc972257ac9123a57c90dcec6c8f91191c7fd48dcc77d5d96c76b3ee8c73f73a1c66c1ee5c6457565c5ca4838c5825014c5742e9cc5547d17c52d073fc4cca2acc492f2f4c3e57ed0c3753fb4c33bcbb0c3101f35c242cba7c18ac36bc182a07dc09a3c09c09467eac02126d4bfeb7902bf942fc8bf75efa6bf0397ddbe769f18bdb79b24bd95ab3dbd541193bd4e9e51bd124211bcc844cbbc64b401bb7faa1fbb67486ebb5f66ffbab4727aba7a062eba53eca2ba421ab1b93140c9b9046fc8b8db3bf4b8b93da7b806c79fb7f96484b7acf0edb6b375dab5611d4db535655eb51da5ec
  | 8, 10 => 0xdffd34dddfcb65f5df5c7d15dee0cbf0deae0fc1de7c5035ddf5fcc6ddce86eeddae2572dd91b2b0dcf66048dc851221dc742200dbff73e2dbe0235adbcf7b96db747efcdae1e332dabcacbbda76303ada70651bda1ba67fda025fd3d9e2caf7d99ad6ebd982c8fbd916e5cfd7c3a15ed7c1c93cd7a6873cd753c3f4d71460e3d6d37c15d6a4388cd69e5019d676da41d673bc16d6494dafd6363344d5fbd361d544585fd3ba0645d358ca24d304bc80d2e6725bd2c7c583d277431ed24ac501d175aa0ed111535ad0bc3a17d0ab1f49d05c4bd1cf54f589ceca0d03ce16f6e3cdef810bcda49f1acd7d2942cd79adfbcb78c448cb694c08cb41d630cacb121c
  | 8, 11 => 0xf452118af36e4cfcf341db47f303e5cdf29f8f19f29bf981f28c5bebf2894adcf1de1c4af1dccc71f1af9c79f179c596f074c606f071128befb5a3deef2e9b0feee28738eecba126eeb98278edbd194fedacebaced71f1d3ed6973f8ed070007ed03ec8bece124ddeccf062fec4ae460ec01c0ebebf3dd49ebeba476ebe13684eb8687baeb7d2b56eb781bb7eb5bd121eb5881baeb1c83beeac36ef1eaa4dc92ea5d0618ea57a2c0ea36d74ae9f914b3e9f6ba3be9b88a37e9a376e3e9877a69e8a9e5dbe8a202a5e85619d1e78c552be72b167be6c3db03e68136c5e59e6d1ae46085a1e337d007e286305de2182b15e183f5d5e07b3ab3e0404e8fe010dfba
  | 8, 12 => 0xffb3f673ff89d50dff652815ff33d146ff257e59ff123350fee73185fe87aae0fe5a0e72fe09dc14fdf7bd66fdf4a2a0fd1304b1fc4e4806fc453af5fbd97b37fbcfa734fb8cf931fb3c38d9fb25dc2ffabb6945f98cef47f8a2ddc1f8437cc5f7a272fef6a010b9f4da989ff4c886ecf4b6683ef4643038
  | 9, 0 => 0xfe971ab2f9554771f92dd199eab44034e5f2c308d43a869fc68acfd0c0a94172c02871deba47a138b749d50aa0e1879595c9546a9437159c8ff96af68f8b65ae77cbd18269904ec962a89ff75d017f5144efaef6448b58423ef2c9303d084ce7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xec21a0b2188051432140325007b08082c80200f64c8058c94028a3008a99280314069403250061a8a28064a008008530080302a00348a192805d84041640100bb26402c64a00e3188405004010000000000001c545140325007b06082c6020100000154c0200ec21a0b218803d920016205004000000000003700c90590c40200000a6202401d830416301004b28a28064a00f65080590940184a28a0192803d92001620500a2a8a28064a00c61803240a401ec20264a00803d9420164250080000000000027650005901401
  | 1 => 0xa0244020062101048c08006499009181001094350830100190a01926020006945420c08002c9800118080000028122010028a86a1860200600c9028c08000002c86900800c9008123010021aa01926020021480038c08008a2806498100019058c930100302848046020040016404c0800000000000446514500c94018e282a01928034006914325007b28002c80a017650c0590d402ec9800b18280455460c9301007b26002c60a00a158c40480402eca180b21a802000000000001c0000000000018000000000005
  | 2 => 0x346a9006020051501430c04008602c86980801193500a301001b24a0246040043514324c040000014071008010132500302002b042a026040000016300808008c1aa01180800c1424c0301000aa849806020063101400c04000000009080000194500a301002120501c6020002816324c040000000600800008532402302000000021020000000c000880800c2a180718080059500c93010031a8a9006020061548404c0400000000108000118324023010012a4a0046040021540324c08000000007080000d802812302
  | 3 => 0x120032416214c08004c82c64980800000000a10000298a42026020032402048c080042a98809810018c404803010010a4a80460400560c9404c04006c9000118080000304c02020030a8402460400304c0048c08008c990011808000a0381230200318808246020042508038c04006c01409180801854300a301003008a9926020050540324c080086280649810000000000001000008a1904020006940324c04008c900071808000020480201002302a9006040036508048c0800ca20205180800c90080a301
  | 4 => 0x2304281c604000080a038c04008aa1860180800004250820100034a620260400354d4048c04000d0aa60180800d9500c930200302861806020000000018400006ca284298100099038123010032a601006020062101400c0400c6a020718080180254123020021a6480460200304c0028c0800002908090100180324123010010a86a186040063101028c04000d22a40180800000000000a00282a019260200614c8038c0800c0a1a86180800023500a302000aa050246040000002048804000102c429810000032412201
  | 5 => 0x30a4a8246040063149404c04006c928091808005500812302000aa6498060200404c9400c04002a992091810010d53101301002020b19260200460c9300c04008c01407180801954200e30100000000222000025494008c04000d192091808018c404023010012a0501c6020042508008c0800c420209180800c9320123010002a0a01c6020063101048c0800c019205180801193500230100000070244020045140324c0400a2a12861808010005901301000346aa10602006154c404c04004aa02071808005503812302
  | 6 => 0x21a0b2186040062101008c0400011a805180800c932002301001024001c6020025509038c04006090a60181000850280e302000b24001c602004040a048c04000d22842981000c130012301002100b21260200164c0048c04000d0aa401808001a500c9302002188a10a6040062101038c04008a82c64980801895310130100014070246020061514324c04006082c6018100115450c9301002020b2006020000140324808000ca2805181000850381230200300648246040040500028c0400ca19201181000d942012301
  | 7 => 0x318a0a126020043016434c08008681c09180801010080e30100132070246040042416324c04002c92807181000d942002301002306a90a6040046402038c04000d22a40181001193000e3010028a80a106020043548404c040064a1a641808000203812301002280b1926020060095048c0400609800518080099058c9302000b260014602000001402880400a6290809810018853501301003188a90260200404d4028c04008c10a4018100059350123020030a840046040016514300c0400c2a10071808000000101100
  | 8 => 0x1820b180602000011532480400c029a84980801192500e3010032a8401c6040030016304c04008481409180800000000000b0030a860246020036416404c04000d1a809180800c1434c0301000aa869806020016480038c080086814071808001a324123020031880804604002540a038c08006c92801180800150500e302000000010a2080021480048c080086a1805180800024500a301001aa86a106020030455300c0400ca9000718080000300122020012a428046040043514324c080084a1001180800c8500c9302
  | 9 => 0x2320b19260200464c1048c0400c2a180118080059250123020028a64a18602000010c048808002c82c869810019432402301003108080460400324c8008c080040900071810018532012302000000101440200000c902880400ca9804018100180454c93020021a0b2186020042402038c04008aa1a401808018d4050030100328808146040045514008c04002c8280918100195430c030100230a2990604004540a038c04008c900011808000a058c93020023240024602000694c404c040000228429010010d43002302
  | 10 => 0x8401c4020025402038c04006002c609810001a450c930100034a2a186020002816430c08004282c64981000d925002302001320b2026020046085028c080086a02861808010c500c9301003288081c6020040540424c04000101407181001952000e302001aa6a10a6040000101200804008c9820518080099300803010000084004402000010d430808004a90a07181000d94200230200000869904020050016324c04004a92809181001182141230200004050246020040500038c040064814091808000203812302
  | 11 => 0xaa861806020043509430c04000028064900801183240e301002320102460200464c0048c04008682c64980800c1500c9301001aa6a0046020065485048c080040a0240180801154500e301002324081c6020006945420c04002aa024018080002058c93010030a840246020020480048c0400001804010100115450023020010a050246040016480048c04004002c4098080195430c03020000000092208002550d038c0400c6a1207180800593008030100232400046040000000000008000021005100801894350c301
  | 12 => 0x2a0a0246040062141434c0400869a8051808000025002201001320b2026040036480048c0400c2a10011808000052101201003288081c6040000108048808008c99007180801805250d30100202a02126040046481200c04002c900091810010d0281230100202010146020032501028c040000192841008011932412301001aa6010060200464c0028c04008c92801180800850590c302002800b1926040040500038c08008aa186018100118504c93010010a0101c6040040402048c040064a02091808009525012301
  | 13 => 0x212010146020045402038c04008a992071808005905909302000040b1926040042508038c08004090009181001183240a30100232a09926020021480008c08004002c40981000c8058c9301002326a9006020036548404c04008480409180800c942412301002300b10a6040043402038c04000029086900800950080e30200232070246020040485200c08008c828071808014d531013010021a86014604004350c008c04008c99205180800d5404803010028a86a106020006885038c08000002c80900801803240e302
  | 14 => 0x84024402006050d008c0400c6a026498080119304c03010030a8401c6040036480048c0800c29900118100119050123010012a4a01c602006540e048c08000a8280918080109450c9301000340a0246020021414028c08006a9804018100119500c9301001b28a01460200324d4028c04004002c4298100002028123020032864824602003240a048c0800c620280181001940280e301003006481c60200000c003880800a6a90809808001a154803020032a0101c60400264c0200c08006a9a801181001154500e302
  | 15 => 0x31a84a106020032548404c04000c82c6498100115500c930100312808146020016494008c08008c928091808008500812302001b28a01c60200214c9048c08008c8aa401808010c52101301000004001c40200000d542080400c4a1a05180801094050830100202a01926020042016424c08006402c649810011920412301000b26001c6020040509400c04000102c861810018c40480302001920b2186040000095048804008c10a01181000c945085302002322a9806020062501400c04008aa28429810011953101301
  | 16 => 0x21a6482460200404c9008c040084a284298100109500c930100232600046020046548404c0400c42020718100115324c030100312a62026040030515300c04002aa2a6018080081434803010012a4a01c6040006885048c08000021a841008005543480301002020b2006040040500028c0800c0a12841808018c45481302001926a0146040000114324804008c99009180800850080a302000b24000460200000c002880800ca014071810000020012202001b2a01926020032548434c0400001926010100115450c9302
  | 17 => 0x346a900604004050d400c04000d290809808010103812301000b20b202604004254c404c0400c422a60980800c9404c83010030aa4202604005254c404c04000028a84100801192000e302000000b2124020032509008c04006c82c8098100000324c82010020242a006040056085434c08006ca9080981000d54348030100212a420260200000853008080000298809010019520012302000348a1926040016480008c08008680405180800c94340a301002326480460200001140288040060a80649810010d00812301
  | 18 => 0x346aa1060400454c9204c040000202841008001a30012302000008a192404004240e048c04008aa0240180800d53501230200302861806040006945320c0800c4202801810018d424c930100282a010a6040063101028c0800ca21a0518080118324c8301002b064a026040036480008c08008c9a809180800194500230100292a42026020030501300c04002aa02601808000020012201002020501c6020065480048c04008c828051808018035485302002300502460200464c9320c04006aa0284180800c90080a302
  | 19 => 0x608144020000115038804000021a09101000001548020200000a6a124020000000430408000028a8410100000008122020000060004402000010d43080400001926010080000154122020000080a00402000011503880800000aa60100800000010810200000001002020000109048804000002c64900800000080a202000008a8044040000145320808000019205101000000080e20200000840044040000002038804000019207101000005050c201000000010220200000d4028804000000005080800000280e202
  | 20 => 0xb102404000001404880800002020910080000058c0201000004a81c40200000d4008808000021205100800000381220200000a021a404000008503880800001aa401010000043012201000008681c402000010900880400002020910100000350122010000064a124020000016400804000002807101000004300e202000008001440200000c8048804000002c849010000025402201000006499040400000c9008808000010a8090100000501092010000005024404000014142080800001aa801008000042481201
  | 21 => 0x18020400000c942480800001aa42901000000540e20200000a0212404000010c02880400002180110080000324122020000064a184020000101028808000022860900800004500e20200000a021a4020000101400808000010a0910100000304c0201000006a0144040000114300808000012a091010000020412202000000010020400000d542080800001aa09101000003040e20200000868144040000085008808000010a861010000020480202000004081c4020000115200804000022a6410080000058c9202
  | 22 => 0x6a0044020000015038804000010a649010000045402201000000002420200000c9008804000012a011010000050085202000008481c404000010d0388080000190071010000045481201000006400440200000d4048808000022a4090100000425002010000064024404000014c40480400001000710100000214c1202000006481c4020000094008808000002a0910100000454c020100000408144040000095300804000021805101000004040a201000002a90040200000c104880400002120110100000254c0202
  | 23 => 0xb10a404000010002880800001a840900800004240e20100000a2a1840200000854348080000128091008000020402202000006401c40200000140388040000182011008000032481202000006081440400000c9304804000022805101000005050d201000006001c4020000114008804000022801101000004001220100000800244040000114300804000012809101000005350120100000868044020000000420404000022a401010000043402202000008699240400000c1048808000012a0710100000000c8101
  | 24 => 0x8080440200000c94048040000192861010000005901202000008080440400000c940480800001a8409010000042508202000000a8244020000081028804000021860101000003540220100000001922020000141420804000002805101000004040e201000008a182404000010d0488040000102011008000032481201000008a99040400000c0200804000010a40901000002500e20200000428144040000016304804000010209100800003541220100000869824020000016204804000002c801010000035480201
  | 25 => 0x86a004020000109404804000021280901000004300e201000008000440200000c940080400002824290100000058c120200000a09924020000016434808000021007101000005250c201000006080440400000c930480800002020710100000434c920100000a62124020000085400808000018005100800004348120100000a4a1a4020000080008808000021801101000004500e201000006aa00404000010d40480400000008488080000320022020000042900404000010c300804000018009100800004340a201
  | 26 => 0x849804020000115304804000022a4290100000434802010000086a1240200001413208040000100011008000035481201000008a102402000001643080400001280710080000404c02010000042a1240400001414248040000282649010000045081202000008000440400000c94008080000212649008000035402202000006a10a4040000115300808000029884901000003040e201000008001c4040000149404804000010207101000004240a202000008a99240400001494308080000202649008000042412202
  | 27 => 0x1922040000000434404000000001080800000008110200000000042040000000320408000000080881000000010d10200000002182020000000404404000000007080800000008510200000000142040000000424408000000080081000000000e1020000080902402000010930480400002128610080000404c12010000080990402000010d300804000020007100800004050c201000008a982404000009540080800002828610100000504c8202000006a9024040000101200808000002c861010000025500201
  | 28 => 0x1001010000000182202000000004840800000006008080000000c1102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x28190601702c16000150501302c12044100400f0380d0300b02c0a0240801c060140400c0200400
  | 5, 1 => 0x80000501d08c2704c2004c0b0800f0980b02c25090230800b08821054200200307c1e0741c06c1a
  | 5, 2 => 0xb02b00423038100a829020090a02006c2502c10
  | 6, 0 => 0x34450884410c421044002c3f0f83d0f03b0e8390e0370d8350d0330c8310c022004130bc0d0b82d
  | 6, 1 => 0x40561043008055080411505314851034211402013c4e134131304b128491144811c131181008020
  | 6, 2 => 0x1046b1a82d1a46819c6608465080211906300462034611446017c5e1745c0805b168591605108057
  | 6, 3 => 0x1dc681d875080740600d0e0131cc131c80108071114701a00d0806f104011b86d1646c12c410805c
  | 6, 4 => 0x848b2280d06089088881448721841080852104120c82204801147f1f8511f47c1ec7a080791e013
  | 6, 5 => 0xfc9b268222640d260972582100445034950802004c211a42025093248912408f238511448d23001
  | 6, 6 => 0x1142129401040130800d2900121ca32204d11441288a1144a027c9e0849d0349c1043b0840d10821
  | 6, 7 => 0x1a0b3080511142011410088451fcb2114202c4b0088af2b8ad2b0ab0b4aa1f0a91a0a829c0129868
  | 6, 8 => 0x304c00802d2fcbe16468080222f4bc144682ec012e8b902c132e0b704c201f0b62d4b42cc410e051
  | 6, 9 => 0x1840d330cb04c68034ca1340110422324500044520cc8080450b48a0c84e0340d31cc6314c430cc2
  | 6, 10 => 0xf4d90b4d835c6d358511f0450841304c7c0804d080011143335421350d3084d2344d033cce33451
  | 6, 11 => 0x3a8e93a0e734013398e51a0451a001390e3388e13802d37c41144de374dc36c82144da120012003e
  | 6, 12 => 0x3dc010846b188f63d4f410496080451440d19813088f33c8f104c4d3c0ef104ee1c0ed0b4ec3ac22
  | 6, 13 => 0x2c204150440ce01444d4090102c7040001080ff034fe080181f0fd3f0013ecfa3e42212c223e020
  | 6, 14 => 0x4310b42c0b3404d0041313420428210340d32c414240d00439420e004c222ec9e38021005071c906
  | 6, 15 => 0x4780d474514711b1407d1151a080894651804c410b50945d164551408113449114410f4390d0887c
  | 6, 16 => 0x280412886612cf5144220801348c131142008051084204882010421165211a07c088380812047c41
  | 6, 17 => 0x2592c0804b08813080e033c5012d2b0342d0892a115290044d081281b04d0e12704d26281251a124
  | 6, 18 => 0x4cc200800d4c81337c011f4134c4221ec221005208130040133812f088010844b0052e4b43100422
  | 6, 19 => 0x4f820310204f44d4f13b0340d22420080414e91808093104224e42204c844e0204dd364d53408020
  | 6, 20 => 0x51d4604c51514f71684d510370ec2250d42504c61046f1a0d02889d104ca5000d114202513f08899
  | 6, 21 => 0x41004c6c0840d53cab5394d3754c088bc04d4b1054a2e47604c213940122010144210414914548
  | 6, 22 => 0x2989208851080b455c83558e455421081544cca7390454c88a144200815338152544132c4b0540af
  | 6, 23 => 0x42821004962204e254ec10420574454255c0b40d0e0680e0220806b56d5a0880d3d8b35645156041
  | 6, 24 => 0x590210802158c20104680808218422084802b4ca0342158961145601349b57c200815e04cfb324a4
  | 6, 25 => 0x81105b820080ba04d6d080201a02135c6d5b16b5a969080410050a380225a16759848461651146b
  | 6, 26 => 0x5dd765d4010048810574004bc0897308821354b95c8455c40d04c68085705bc881b8de370db08820
  | 6, 27 => 0x4958311422608203e0131041308581600405fc515f8205f57c4c57b5e8205e57830448198134fcf0
  | 6, 28 => 0x630411008862d8a309890e5882ec6b0049e419874140150c205058614470220504a4416158411401
  | 6, 29 => 0x114680887c0800166197659956504164d924d0c30818703468645900890d3758f10413115386398d
  | 6, 30 => 0x115226884104c486847c6814067d9e0e0130051f04d9d080011059c0359b1f51a034216693c34199
  | 6, 31 => 0x1e021539ab6a87c4953f03441289a9084a05103714422299a869da6695a468c220882d080a729822
  | 6, 32 => 0x20c516d49e34c216d1b33802008020080456c9b11a0516c00d0c420035af1052a6b8516b5286b04b
  | 6, 33 => 0x4c41053b6f8412a5bd24c516f1bb4e013145ba081260b44b485b90042d20c4d1050b6e04d6ddb6
  | 6, 34 => 0x422080514cdc3274964c9c208468034ca115c117013115c03808c6fc9913421080a2320514f47d
  | 6, 35 => 0x405741a16b315331ec0108820081c7319c6034c804c4111413495467154c7102004d425282028030
  | 6, 36 => 0x73c20004e754822739300815410422081cd221cc72c37084210044b08041231ca240a90800d725c8
  | 6, 37 => 0x2d5b081d51044510821211d40804174c45304680853f0855722dd2089d130801088217402008153
  | 6, 38 => 0x4fde077c45081de089dd0840d7713002c21085db2a5da424ce174cc71ca77646d1f1d8085d7085d6
  | 6, 39 => 0x4d8c04de6114450b4bc794452e5e442c20180412c05137de3089e25e1e11ad64034e6578010e001
  | 6, 40 => 0x39048034d00856e6999108082230fe080202016a085692cdaa10451035e97a05179c0d0804510420
  | 6, 41 => 0x5d0203805102c0d089ef1207c088c61e04d7b8215c9ed7b1eb02cb57a80d080220880d5c0681b868
  | 6, 42 => 0x4117d105f5144ec2a4201844d02d33035f47cc21409f25fc9d081f100421115777c0d20853014508
  | 6, 43 => 0x7f82110445504ee04dfd7ac217f013084501f1fb1f1fa7e420141090804808041229467e1f77d80b
  | 6, 44 => 0x813881a0504e040804108a038098b68201195b813468800414586b11598378eb7084b00543081ff
  | 6, 45 => 0x66a0f081995da0e42c011144d084610404d0820d1460c3220b828201a609145b92a451034dd82207
  | 6, 46 => 0x1044b8582204c01854402885942e14036131202184845080341a2110c140841100880d04c2129820
  | 6, 47 => 0x883042c20089cb1e0528801387d29878492121d120e0144518702086c206c84b86a19861cd32a17
  | 6, 48 => 0x8813135b44602050dd41444d4604604c38134cb180220845f73022175ca7409088822884614c185
  | 6, 49 => 0x4c4b0806808020088211442208a268946f0801348a2408120036236a56430ca057c41144f934c21
  | 6, 50 => 0x800368a84d04cc30c0138a4204cc0d1362889ced080eb80c21164501d8756d92a288221f4a2259da
  | 6, 51 => 0x248511fe2f04c5171c1000488080bc230c86bc21110b9228222f22e8b4132e44b8b07c8ad4c21ce0
  | 6, 52 => 0x8a3404cc28cc83220200345a12def080a739c418ca317380d550511449703630721fa380516f820
  | 6, 53 => 0x30c452c845338cc50a362b46d2b23504c0d75c512a5d0298211a1bc114a4080a3134c7260130d801
  | 6, 54 => 0x2e8ec1ac200b964082383902d8dc0b080451047a7f420104a01400d7f001041f8105f60345114473
  | 6, 55 => 0x2c450050b7252f1063c04c4b0e23b04e3a0345154c2212c210895204c2d084226a6392f42114578
  | 6, 56 => 0x350d234643298cb006420042090640080228fda6080213fa3e04c8c104961b00d7f4368f41355c65
  | 6, 57 => 0x12066318409284592648084aa872475fe468486891621298209102d12042088202082204c807ac95
  | 6, 58 => 0x108133b820636503b4eb08020088200805a93e4e08051460e2384131040d934a9144dd2ce4c0364b
  | 6, 59 => 0x144e4114010804195a5514603036231986508254084c394e52458221146a04cbf6740d944201354b
  | 6, 60 => 0x844d0825c0365b1041303421404204a65a2bc209648869c207ba5895c135480d31a070860530c20
  | 6, 61 => 0x25f97a5d0800b
  | 7, 0 => 0x9c670004ea034139bc1382a229ba6d1666c9ae609aa699a1628c26799a650346899263988e098660
  | 7, 1 => 0x9b46431a7b685988c27a9e54a9cd4a9d00d10678116778297d9d82231a759d0139cc019c8c604c13
  | 7, 2 => 0xa3533a300da2d33a2a72a240d1054ba208d9a287a1a8500684a0ca7a0a81a00019fe7e04e7d9f013
  | 7, 3 => 0x468a5413081f21fe769d29048482a50220042229e931a02096d62a48eaa4413a411ea3c0da3813
  | 7, 4 => 0x1641308413a7276888211f00da6c205f69aa0c2208299a0c131469804c1304e7600698a5e969e401
  | 7, 5 => 0xa9d3a9cea204d9804ea6006a5a6ea4a8ea2a8673a829323420a7e9ea1d622368604e6ca1c20a75f2
  | 7, 6 => 0xacab1a3845082af986b0036afaa401006aeab56204c4182aac036ab166a1aaaa904c138889caa020
  | 7, 7 => 0x88219ceb004c809c6bb0826a4ce78aea6e04c13ae459a62b85f6b7ad80da6038082b5a9020ad2b3
  | 7, 8 => 0x36c4b0c209e2aab09e6ae2aa8a6c11d229b0013afe73af80d04e600804504c0daf67eac262106bc
  | 7, 9 => 0xb24e0b200d14421b1c2004c4d0044103562b18220806408013b166d04e68ac668034225f42098813
  | 7, 10 => 0x982690d63504ed1b404198001b3ece9da6604e74b3521b300d081f2b2c2008ab429ecaa60138d629
  | 7, 11 => 0xb666e04ed89b6b8b5c829e2b2004e04ead6b4a96202d59cc744c821b5262b4e6c9da291d2d29897d
  | 7, 12 => 0xa4eb8082789b2e19fcc6b8013ae2df9a6a69d864b792100413b7413b72b9b6c514ea66b0eda9e2b7
  | 7, 13 => 0xa4c51b8c1308041ac813088138c04151d0b98820b8821b6e6c7cea204c2004c68006781a26908801
  | 7, 14 => 0x1640d3aa8c9baebba813106e99989c14482af2e810695082cb04c4120001b9ee69d821b9459b9262
  | 7, 15 => 0x80015f4011a29604c21b74139897d004681fe6c00699bb933a61c6bb422bae834c80d31adaab6ec
  | 7, 16 => 0xa76f2a9ae50805904c8db8ae5a1ef1bc09cb6a7104c20a82efaeac1272daac6de166be0351ea56a6
  | 7, 17 => 0x816dbf0135f42208041ad2fb5887f4cc68b2821be932be441082f8bdef6b1af5080c6bd01304ef3
  | 7, 18 => 0x58868a2e8553851c0162bfe99bfa6f5f45108845082982713304efbb648dbf6c313420084131a013
  | 7, 19 => 0x116e104eeec16dabb413ae041a5413c102204e74236879e89cabf03190139d89cbfa95c0b0166068
  | 7, 20 => 0x1a0131a2c4b38011a2731a0c68a56d9cc4503468aa845c1ec8c18a7ba9e61a020c1013a582d9e11e
  | 7, 21 => 0xaa709a8020ac0139c67f04e229d0206854a82b08a96980041303421b3a711a0820042004c8008288
  | 7, 22 => 0x342204efb1a020bdeff9825b3189cc341304e77c31c68297dc2e9a9d693c02480827c9e2ab9ab0a
  | 7, 23 => 0xabc0d9b413bc7159d962c52a2c4f12c4422a22a629c41082aa08a68b7710c3f0eafc7404c2008296
  | 7, 24 => 0xc70134cf1ba7932c131aa3719c605108020a9aec7cc20acadd58a480814b31b08a5c5947b1799716
  | 7, 25 => 0x4f1753a93988221140d08962bbca7036b2b026c11474c7c01b357dc7ab304e83a5660c7451a684b
  | 7, 26 => 0xb3add04c131a324abeb1c8c13c895f1a2c3319c600629c86da98668c8022b6ac99940da6c3f04c13
  | 7, 27 => 0x4c0104f0c0882004c20ca6ac03488ca286c77274786438082a6f26a99321156258b2504c801a274
  | 7, 28 => 0xae133abecc0827cacaec08132006da0832a08af904ece9cee1aaaad04f00006e5c354a0888052a8b
  | 7, 29 => 0x2032b0e2afa0c0dbbec4b5013c5edb9dacd04c8204c20bfeda20013c9c209e2ab04c203a83808022
  | 7, 30 => 0x8b11cbaff5f6d29d8889c851abc1304c01a0445cb84d1172dcb0200041304c5120a9b9b6c508162
  | 7, 31 => 0x9e9326702204c209e04d04c20cc6e7116b804e73cc0019b56252aaf29e6fb844504f23222e1cbee5
  | 7, 32 => 0x134224cb3308068a31f2cc82031b0ea3820b56ce980688ce8bb3868036b8bd93aa8022a92b0a2290
  | 7, 33 => 0x9e80d98801004201a133b5e68ad2ff38001c8c0108aaf04e7920b349e86800413200224cc2016698
  | 7, 34 => 0xa8068166e20800da66a00357d2340158b0504e74b3b36c3a86cd4c61041304c20abc3804e9b04e96
  | 7, 35 => 0xbfe69b140d082f208ad2034c699413bbb38ac1629db37c3813a866cabc51ac2ce9c66db2020c6013
  | 7, 36 => 0xa0e62cec51b6b1c006961f33ab6801a9300a919804d7da4339baf1852c38c8198082e9ad57dbd672
  | 7, 37 => 0xcf6b8a880dc82c30368fae10b04cc604c389cf1004e74034c69fad68896dbda83cf2a60881398b1c
  | 7, 38 => 0xcfce004e8604f3e528c611737a569bb842204ed9382f304f205f4689e27e5f6bda4a7811420c5a62
  | 7, 39 => 0x136b4a0e6c99aed00413a0f0ab2e04b92e104c2198a3520041b8c209812108022abd7d272c69d064
  | 7, 40 => 0xa5ea22001300740660138c2d338001bb820b3c01c1d9804c018a630034010826a0884104c221a2ce
  | 7, 41 => 0x3669b7045a780dabc0d13468a94225f401d040d98ab904dc6abe66beeda04eb7a20200071b20b1a
  | 7, 42 => 0x4e6abfc22a6315c7b3566230034a704ee11440dcb4a71a26ca6a489b04558a68c527404e69abc22
  | 7, 43 => 0x9b40dbd02100451037137cf2958ab4c527404d98486628c132036dbd0e74d0a0a11668c3a6d0831f
  | 7, 44 => 0x4cc22004204c8a7d10223180d034eab6c13082b81442208ac804c207c813a3679034c604ef87c851
  | 7, 45 => 0x31813b84380880da571200695087219e6f6b683829f1952b23b851e08a68a1ab103401d16689a020
  | 7, 46 => 0xac34958820083489c660bd6fdac020146869c7470045947aa0bca8ac9f467c8599cc59b9674bed21
  | 7, 47 => 0xc8c21b4ac4082dda942000413382bb082fc03422c42a608a6ea104114700b774a7cb2004e6dd0c22
  | 7, 48 => 0x8a71c4420088219e401036b26605904c0dd2e830fec8a27009a57d0811e99b18082bc03474b6045
  | 7, 49 => 0xa1b06ac28fa6d6203468cb671bf6229e342b6813166b1ae33ea802108162b72b1c1de6ac09c23687
  | 7, 50 => 0x88741a298c8c4104ecc190681040104e730801313413d3068cbd62104681148d9f40d086920b60a
  | 7, 51 => 0x4e7ed3562037145f413a4c20c2a6f4122904f330070e106e9a640100725cc9a1b981382b3908820
  | 7, 52 => 0x14688084130040d1a04db6aa258aaa082a2104359e001a76fb04e62a92f1006b1aaa8a04c13a0e79
  | 7, 53 => 0x922a729ef1080c6d3c4552801d3b3bd0f07c9b0bae292d3f3a9ec51bc28f9db4eb50458a6f904c01
  | 7, 54 => 0x9d26a812a900660088e0004135f420a8a831a2a6abb35abc0d9e813b6edd04c1308350bfd04abc13
  | 7, 55 => 0xae17d04e73d4ab2d0ece3aab20829b134c6106efa880181801c7f3dc87209c074083511471eacc01
  | 7, 56 => 0x806808268c8aed57e5bd4c13080211a2af14401d4801d0c130340d0e10404e6cb103f08b078a562
  | 7, 57 => 0xc3355ce6fb818200040dca0411666abf09cac92147aff04eff1a3541142004e690804531b2b5f413
  | 7, 58 => 0xd5b2d0e2610802208296082ce08001c2c201465d08b0099a8d04e7304c139d30db2d2158aaabec01
  | 7, 59 => 0xd60c69daafa1801d5d7d04c202357dad2879a413b96680366dc3c0d96e619d8130840131ada81013
  | 7, 60 => 0x4e22cbe7408121bec01b9676ac42004c0d04edd04e81d6b570801300635d641381a9b8c2fb31820
  | 7, 61 => 0xb3f3803683a0ab09f29081013a3401a609c58b3c52b28bb813abc22abc01a448da1c0db9eff1040d
  | 7, 62 => 0xa6b5b9a40d04c68116980844d083491a31904c200057db5d6298838cec889d34b4eb3a8cf5908813
  | 7, 63 => 0xd0f1d9c54a82801529969d2e6084205899898a309ceb104edf04c2103482d03349b045a56aa08080
  | 7, 64 => 0xbeb42ae2f704e6008a6bb3aa9d5a8d9caad086b69dc130044198aaa0e27c58b29d28220835dd475c
  | 7, 65 => 0x4e96b9ab208ada1d2b1088209f86899b3cb175e984c6a60c6bd820afc1308001034a7ca07404c20
  | 7, 66 => 0xa7622799f20829f5f6609f744a60131d2e58aabfa6f5fa52c00833ba629b1166004e90c633ac614a
  | 7, 67 => 0x881304c135f413a7001a7ac3b58214ce6c0346808aa603635082deaab4c13413b8020b6b0704c68
  | 7, 68 => 0x8a8010802004e74080209a6e15f49c00562a0c64a6c20a340daa73e04c45082dd29c1304e79cdc13
  | 7, 69 => 0x8562a5b071d2f11a00108001a900d034ea04eb0144209c66008adca180da6c1304d21d245920266
  | 7, 70 => 0x412afa9c2020ae7d32660066d08880d33300046899abab78209b6aab5e8608329bbb14005f2c7420
  | 7, 71 => 0x31820080219e2db82a2a166bf58a78ae2df04ef104c0d88821ae2e6b7745aff5ec62ffa1348b96c4
  | 7, 72 => 0x82820ccac91a162c36b09b47404ee79c4419e022a930cb26e504f30166a44cc0da1eb265b379fb14
  | 7, 73 => 0x9a841ae013b4820a6022b2c2004c13ab4459b422b86ce6623004d32ccc13082489cf010069808013
  | 7, 74 => 0x29c511147c42c0dd8813b84209eb6158a061a01304d339e360ab27804d320367804e740d6b8d7ae8
  | 7, 75 => 0xbbf289f36404eeb0e04b08998034380e22900763034139e54ab966cc4b50146ce53a69a897d08af6
  | 7, 76 => 0x8aeda8a96004686b7439ba8898013c0013a75f20068558a86a62869b020036fd04ea358801b0aa0
  | 7, 77 => 0xc0274006694783898aa5b68201444d98a9b0072304c13cc17d036b8d6813c6013006e69a801ad068
  | 7, 78 => 0x9e6bec92dca800d9f038146c3798131a296abc139b355a8ac70054a9b26ca92979a630b215f04f2a
  | 7, 79 => 0xbf8c6222e610413c4315082e0a6851ac04d9c63504c13bdada08020b042004c0d166958d401cc753
  | 7, 80 => 0x370ea6445af66299a6bbee62b1359cd25b080c604d7da8260134139cc0d1467fcc25bc3e6210451
  | 7, 81 => 0x8cc200880d165988c29503422144a75282204e96106e79d562c8f14cc235b542008a68afedd99a65
  | 7, 82 => 0x4689e020106faa18208a421ae2cd0800d8a70420262b96a308045d94139c8459a28c8d41304e95
  | 7, 83 => 0x66020a6290a0efb659339d66629eb0d2630b2a71082a6acef604c64a600d31add4cc01ae85999820
  | 7, 84 => 0xb6051a1f21aa720106d3c1c41b484504c1308a290d4a7d9aa14ce9b9daa4b7e83b38560899c9dc68
  | 7, 85 => 0xa4f115f40d58b02b6c13036649aee19fa9258b15117401068f7cace0042104c1358a89a2401a8845
  | 7, 86 => 0x3826aa926ec5c1304cc6318418aabc04c13d313200720005a10040d9e34277eafa6013082b804d62
  | 7, 87 => 0xb90019f020036b09cc2029eaba7a71c1260d6c2204c64aa813166a67cb68d9edd04ea8ad42004ee1
  | 7, 88 => 0xb26e0588208057d0ff301d3179a162cda6f04e78a5ab2d5ab831b2d04e76a9b231a0ea9fc21d3059
  | 7, 89 => 0xb84511a2d3007119b2ddc4761d6a9b9b6ff080200800dc8e609a42208820a92a012a72d6020d5ee7
  | 7, 90 => 0x2342204d7da1c45b3a9457f6104e9908b6620b48abf1fb7080bee74c2521a980dbc6a6a1b1e04c74
  | 7, 91 => 0x58b2eaca61d8a6603420acb6958a86006662702011671c6041ca28d04eee1ff140888da1ea008013
  | 7, 92 => 0x4c8d412709c4681a26cd44208894a08a69d744598a30a5821b7c8d1a022d004ad6664036c899813
  | 7, 93 => 0x1d12182ad2a1e6dc80649a19898a30082a2a56df9dc8210758088139d48004e98a6f2a31821bf298
  | 7, 94 => 0x841308820a2a83ae94b082aa9810baab08abc51128e0a127c29c9cb59960060153aa000468bfe86
  | 7, 95 => 0xac65b99b3cd11f2588e0b96af208203805652b3129e90da81304c13a341308306a42edbdc208a413
  | 7, 96 => 0x7c97d1d29c9b660af6af037088476ba0e6003468bfec40896204c1304d1ea0c13c42c308a9596e7e
  | 7, 97 => 0x6b00066129d7d04eaf12c590367408a6aa227d0831fa8b6808310036af03488a56871d2afa8041
  | 7, 98 => 0xa5b169c6dc88820a6d33aeb1804f28c6c5904e83088c69a8221a198b4b1a0e0132089cbec80abf45
  | 7, 99 => 0x20b1dc926c0866f004450802020a9a9e683a82299daca04e7e0375ec63079d8209a0ea006b0ac451
  | 7, 100 => 0x5881304ede04ebe1343804e68d781308b48d76629d022c4d21ab00db8533b0932abf29b7ace08283
  | 7, 101 => 0x8d66a04f4b1640d0043831a7652ae0c50c6a98c60373608962134209ae96b76adb066daae5b006a7
  | 7, 102 => 0x8a6d03401b502000662ac835b182004c204ce76b976cc62e504f4a9d3189d00d484411a05103667
  | 7, 103 => 0x4c68d82deb74e003668034204cf3ebf0519f9339980db840114698d1013a180d00422b6c80c1c13
  | 7, 104 => 0x4e744840dc7ae4538018d41304e9ea8ae39d02004eb90881304c0dadc130e2b2b1e889fc68a9820
  | 7, 105 => 0x44d9881303468ac67400420080200367408022c02fc04eb404f2fc14221a2b2c871f082a89c001
  | 7, 106 => 0xa06ca4842277ec3d1c228ce92db6c3da6d9c8e830fefc04f47b39329b2ce1a04dd32f10826999820
  | 7, 107 => 0xabc4d66001a5af10e00d04c649f022abe91082e6a2c1319020bfe87d5445ac54ac029bd9445d4eda
  | 7, 108 => 0xab6860802208820b0f16a9020cb6fb034c6222e9c40201285108822a760110413bd813b686804e79
  | 7, 109 => 0xac4511040dbfedc7c80d03686b3c2299e62192fb08082c1c13b0c13d5482202bbcaa98b857d04c80
  | 7, 110 => 0xc1401ac401c1eaa9b635080135f7049f278147614e80d9e761a54138a759abc0d9a17d19041b4b02
  | 7, 111 => 0x4c20b12f815a98d8286db822bd2869cc21a18210e0820070704c0db4801ad80d202b1a8e04ba8e0
  | 7, 112 => 0xc634e006a04cc684c9339803fb7f6f08932b399c9d162b966631b63d9262bea9eb708204ed904c80
  | 7, 113 => 0xc8d7d9bf1fa3f0ab389c0e31e14668b8ea0abd2108ad8bd6621d2f258b4f4cdf314668b7051ac33e
  | 7, 114 => 0x7cc1304e764cd9c04cc60829c1593200629c5e729cf11c5aed08353bec21036739c26cb170ea4813
  | 7, 115 => 0x84a7a6260c02a0104200b74604c01b8413082e104d1e4cc384ca74c636958a5bb8820a0c01a9309
  | 7, 116 => 0xb0e29a314a8062947a78ace9b11420ae045d74130800d04c0108413034450e300c002204d6204c38
  | 7, 117 => 0x4c8d11413c029ba8a7431801080139fad1a0c13ac69d08ae79f3205897dd9c3f98801cdb3003672
  | 7, 118 => 0x4c82cfada04c82be6cb3aa7c146f30807fc034b04ebc7980d77e35b5322528c6b0813114c6c8ea0
  | 7, 119 => 0x4640e369bfea0106a0
  | 8, 0 => 0xdcb7ade725ddb70de020ddeabddb73dd261dc37558b72986ab58b73dd373dc81304f71c4f7003661
  | 8, 1 => 0xb6f7bdff78aaf7eaaf7b9eabfdf413c4f7cc9779deb79dc01398c13c4e61dcf750377bde27a98420
  | 8, 2 => 0xe0a61986bf00775e06dbb6f7b58b7b08b7bdff7edfedbdfa6f9c3800077cdf26fdc00d58abf9c2db
  | 8, 3 => 0xe0b7f04c13dd420986e604f71df261e0b820838404f8198713083251a270dc2e6e0372e0d6200661
  | 8, 4 => 0xdc37f04f259bf7c04f81de661dce6358a70dd77908b7dc4f7edf771dc77904c1304f7dddf7fdfae0
  | 8, 5 => 0xdf777e0962b82e0de375dd7821a38204f13dfb81def7f04f72df37fdff82e0c131a001dcf83deee6
  | 8, 6 => 0xdd37dddebfdd782b6f7dddc20b8373dcb76dcadbb9abfdd6e0dc775dcf73dff81dc382dc37dddc13
  | 8, 7 => 0xdf383df77ddeb83dcb7404f70aff739877dc4f78de375b6f83e0e6358adbc9670dcf82dc782dce61
  | 8, 8 => 0xddb8098c68def81b6eab04e7004e709bc205886804edbafebfdd413dda61e001304c139877edee7a
  | 8, 9 => 0x9ea631a37404f7adf77dc4f70c4c1304c1398f7698c209867008379ddb7404c68aaeabdd384b9b76
  | 8, 10 => 0x377dddf821a37ab8013dc2dbdd779b6c1304c13b6f7db6f7bc4e7a58a61df713aaf7a98c01dc37b
  | 8, 11 => 0xe106804f13dcc2008aabdf777def7f04f80b8384e100103468dc375b6f7c9840de02db0377b9ea7a
  | 8, 12 => 0xde6dbb82abdc41358b75e0f80e1378deb7fdef7fe0b82c9782aac13e037de0c0de100d1a013dfee6
  | 8, 13 => 0xdcf79b837cdcf13ddb7bdc37fdc2619c372df3729eb251a373de773dcc13dc3719877ddc377dd413
  | 8, 14 => 0x8020df77704f7bc977fdf782e1313b8013dd77cdda63dd413de26fc4c20dd37e04f72def72e0f7f
  | 8, 15 => 0xdc774e0813b6f7f08b719c378e1068dc413df713deee69eabf04f7a98d6298ee0e0770dff82de378
  | 8, 16 => 0xdee6fdf67a00713dcb7ade86898f70dc022e037100773e102204c13b6f709c270e0f8204f76afebf
  | 8, 17 => 0xe067ae0380c4f76b6f7304c131a013de27a9bf7ddde6fdeb72b837e08375e1068dcf7b9bf70dee7a
  | 8, 18 => 0x58a7000661def7fdd40104ebf04c13df2e698413dcf7d9c2abc4f83ddf8404e63c4ebfde781de001
  | 8, 19 => 0xdd813e1313dfb1398782de782dcf820800d04f8003468dfb7bde7799840d9bf82b6f82c96dbdfb7f
  | 8, 20 => 0xb9b75e0b8204f76dd66fb9aabdf778c4f72e077adcf73aae63c4f71c4f7bdef7fdfc13dcf7cdf013
  | 8, 21 => 0x9bf2504c13c9468dc77100661e0468dd661b6f74dff75e0b7fc96abc97709bc1304c689878398770
  | 8, 22 => 0xdf02004f77dcae0b6f81def76e0774dd413b8373dcebfdfb70e0b7ec9778dd384dfb7ee0813c9413
  | 8, 23 => 0x9eb78b9b7ade962c4c13dc37fb9b70e06db58b73e077b9eabf9bee6dd77ab9b7dddf7f04c1304f70
  | 8, 24 => 0x9eb809bd62e037304c019c00108b7058adb0801304ebfdfc01c4f80aaf75e0c22dff7b9eb7b
  | 9, 0 => 0x1a162589621a0681a1621a162589621a0681a0681a162589625896258868
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 3 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 5 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 6 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 7 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 8 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 9 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 10 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 11 => checkCutEntry dom_43 roots_43 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 69 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 69 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1028 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 1024 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1028 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 z6_496))))) (range_split (range_split (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560)) (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624))) (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752)))) (range_split (range_split (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))) (range_split (range_split (range_split z6_896 z6_912) (range_split z6_928 z6_944)) (range_split (range_split z6_960 z6_976) (range_split z6_992 (range_split z6_1008 z6_1024)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1419 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 1408 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1419 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))) (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688)))))) (range_split (range_split (range_split (range_split (range_split z7_704 z7_720) (range_split z7_736 (range_split z7_752 z7_768))) (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split z7_832 (range_split z7_848 z7_864)))) (range_split (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944))) (range_split (range_split z7_960 (range_split z7_976 z7_992)) (range_split z7_1008 (range_split z7_1024 z7_1040))))) (range_split (range_split (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split z7_1184 (range_split z7_1200 z7_1216)))) (range_split (range_split (range_split z7_1232 (range_split z7_1248 z7_1264)) (range_split z7_1280 (range_split z7_1296 z7_1312))) (range_split (range_split z7_1328 (range_split z7_1344 z7_1360)) (range_split z7_1376 (range_split z7_1392 z7_1408)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 340 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 340 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 22 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 22 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (6192544029611017420 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [7, 10]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_129807__k11_aux

theorem PEqualNP.Outside.V_meta_129807__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6192544029611017420 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6192544029611017420 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129807__k11_aux.upper, PEqualNP.Outside.V_meta_129807__k11_aux.lower⟩
