import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129249__k11_aux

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

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xff00ff0000ffff00ff00ff0000ffff00ff00ff0000ffff00ff00ff0000ffff
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xffff5f5f0000ffffffff5f5f0000ffffffff5f5f0000ffffffff5f5f0000ffff
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xccffccffcc00ffffccffccffcc00ffffccffccffcc00ffffccffccffcc00ffff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf0ff00ff0000fffff0ff00ff0000fffff0ff00ff0000fffff0ff00ff0000ffff
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xffffdfdf8080ffffffffdfdf8080ffffffffdfdf8080ffffffffdfdf8080ffff
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf0ff005f0000fffff0ff005f0000fffff0ff005f0000fffff0ff005f0000ffff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfcffccffcc00fffffcffccffcc00fffffcffccffcc00fffffcffccffcc00ffff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfcffccdfcc80fffffcffccdfcc80fffffcffccdfcc80fffffcffccdfcc80ffff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_56
def pairsG : List (Nat × Nat) := [(16, 0), (24, 8), (40, 8), (16, 48), (40, 32), (56, 48)]
def r1sG : List Nat := [16, 24, 40, 16, 40, 56]
def r2sG : List Nat := [0, 8, 8, 48, 32, 48]
def mpG : Nat := 0x3f
def pool6G : List Nat := [61814108848128]
def xsM : List Nat := roots_56.map (· &&& dom_56)
def goalM : Nat := goal_56 &&& dom_56
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xff947897f1167d0e90edfe5c6b68f5ef57235c53445a6eef
  | 4, 0 => 0x6b68f5ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80008000000000000000004040404020002000200030100000101000000008080000080c040404040400020202020000000100010001000100
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xce7063329980c866883
  | 4, 0, 0 => 0x603
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 57 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd0b26b53fd36
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7e685f8e06
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_56 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_56 goalM u ys) : RunD dom_56 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_56 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_56 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_56 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_56 roots_56 goal_56 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_56 goal_56 := by
    have h0 : isConstB dom_56 goal_56 = false := by decide +kernel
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

end S_56

theorem low_56 : Lower dom_56 roots_56 goal_56 5 := S_56.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (20, 4), (21, 5), (37, 5), (16, 48), (17, 49), (20, 52), (21, 53), (37, 33), (37, 36), (37, 53)]
def r1sG : List Nat := [16, 17, 20, 21, 37, 16, 17, 20, 21, 37, 37, 37]
def r2sG : List Nat := [0, 1, 4, 5, 5, 48, 49, 52, 53, 33, 36, 53]
def mpG : Nat := 0xfff
def pool6G : List Nat := [23180290818048]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 2 => 1
  | 3 => 8
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xfb2888a6
  | 3, 0 => 0xb0b583fd6682a1aa4f0906f944071ca82ce5543512abf06d0816fb7c0049b811
  | 4, 0 => 0x9f0353f577ec0a57531db19e4e6092384ba19a124b506e3348a5ed250816fb7c
  | 5, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cf30030000000008800880088008b3003300000000800080008000800000000330033cc0080000000033000000330000
  | 0, 1 => 0x440044004400470003000000000cc008800cc008b0003000300030cc008000cc008200020000000004c004c004c004e2002000220020
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x4b0340a3409340834373605340330323
  | 4, 0, 0 => 0x40cf44c57440c5440e54405340c5244d0c404033
  | 5, 0, 0 => 0x40c54
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe10e10f5ae10f181efe101ef
  | 0, 1 => 0xa5e10ffff9cfffe100e7f5a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x61fde0b5afe091801f9e09e0
  | 0, 1 => 0x4a5d80bfad9c9f89006e7958
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 6 := by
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

theorem low_53 : Lower dom_53 roots_53 goal_53 6 := S_53.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(16, 0), (18, 2), (24, 8), (40, 8), (16, 48), (18, 26), (18, 50), (24, 26), (40, 32), (40, 42), (56, 48), (56, 58)]
def r1sG : List Nat := [16, 18, 24, 40, 16, 18, 18, 24, 40, 40, 56, 56]
def r2sG : List Nat := [0, 2, 8, 8, 48, 26, 50, 26, 32, 42, 48, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := [61814108848128]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 4 => 20
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf87ad106f0ef86e0d2873bd4cc65fcd3c2a187c8c118a6dea6bc6b099631d61b956c83da87b5e9db68234faf66383af15de368a55cfe1b1a57e82288565f419e5564ddd51a9bd5af0b02fa87048e2057
  | 5, 0 => 0xfb5682bae3ab8e9fb6f26b97a0361526783fa47a5ed914ca4c3906574b42de063c1b89621d5f388d1bd657a31bac6aad0d863f3a
  | 6, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0000000a00000141414140000000282800002828000405040504050405a0a0a0a0a0a000141400000000000280028002800280404040404040404
  | 0, 1 => 0xa0a0a0a00000a0b414140014140000000000028280005050505050005000000a0a00000a0a00000001414141402800280028002d05050005050500
  | 0, 2 => 0x505050000000000a000a000000000000000000000141680028002800000505050505000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1980941840a40814d419a2048142047982043382042812a43040d41b02043012b40816a4314894320e04314244188204
  | 4, 0, 1 => 0xa14204316204616604304124
  | 5, 0, 0 => 0x641420531441028cc50814c50814a0198204314270298a102d4c50812ac314205018a04a00a10290c50cc0a03040b4
  | 6, 0, 0 => 0x314204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc84f08cf7073fffc00f8c062
  | 0, 1 => 0xf08fff0f7f8c3080f7073fff
  | 0, 2 => 0xf08f08000f8cf8c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8a0f50cf0ff3ff0c50aacae2
  | 0, 1 => 0xf5fef00a0ffc30f0af553efc
  | 0, 2 => 0xe50a0000faa0ff0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 14
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xecc188f1dbb0e7d4da2806ead2fd553fd2613793d0d856a9cbd7ee81c2883e40ac1a747b9203d82c7ee33b4c369153c12d41a38013a93b36
  | 5, 0 => 0xd2fd553fc94cecabba082a5b914f048687ff544581e5101973562fac6a067f6b2736583c10d86e84
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21000a10006100801008510000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x582c6d1048
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 7 := S_58.noCircuit

namespace S_60
def pairsG : List (Nat × Nat) := [(16, 0), (20, 4), (24, 8), (40, 8), (28, 12), (44, 12), (16, 48), (20, 52), (28, 60), (40, 32), (44, 36), (44, 60), (56, 48), (56, 60)]
def r1sG : List Nat := [16, 20, 24, 40, 28, 44, 16, 20, 28, 40, 44, 44, 56, 56]
def r2sG : List Nat := [0, 4, 8, 8, 12, 12, 48, 52, 60, 32, 36, 60, 48, 60]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [30907054424064]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 2
  | 4 => 21
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfe944e6b4a02406c
  | 4, 0 => 0xf8eaaa0cce5726d3ca785b54bc2d6758b5e2056bb145ac0dab56eb8b8edf295171296465589d4e1e55054f604a652f61473af4a144589c0d3bbb95d4340ca7d32e5b6ebd1c31af420ca88d4b0a13c52509975d5f
  | 5, 0 => 0xf07aa1cdefd9b35ed0aeebb5ce11fda88a6aa157872987d5789b615267c4e58527253feb1edfd11c19c518d4079b5959020372d9
  | 6, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808880888088808c444000044440002200220022222223010101010101010000000008888888c444444400000002200220022002201010000011110000
  | 0, 1 => 0x8888880000000000044004444444446020202022222223111111111001100008800880088008c400440000000000000222200002223100110011000000
  | 0, 2 => 0x20202222202022231111100111111008800000088000004444444444440002222000000000000011001100000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201988203
  | 4, 0, 0 => 0x118eb4345444152644944244118904118a447982441188e41182d4091234619444111694128894119044118274314834
  | 4, 0, 1 => 0x305a34311634106a94328834118354
  | 5, 0, 0 => 0xc1182451182a22c8460914543048a2304895008244a08c120d4468848a03048341183322804622d0023288823048b5
  | 6, 0, 0 => 0x118244
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x37cf1d7fffcdb2075fe28fcf01d7
  | 0, 1 => 0xf8a01d737dff3c030fe2838a3f3c
  | 0, 2 => 0x3eebfffc453fffc000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffcf9c0a4fedb200fffc0a4f2980
  | 0, 1 => 0xe7016ffb6ffffc5b0e90018fe900
  | 0, 2 => 0xbeff9fca403fc0e7016c0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 25
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf54edfc8f0367fcae8951503e26dce93cea66606c106661cb636fc60b608f8a4b3a63f05b1e1965aa17c7f8a8890cd19826986a97b30a60275095f92729331ec6fc4ae466c58fd7d6906e68762dfa01740b32aea399e3e99210aae060fc0665c02603f45
  | 5, 0 => 0xd3febf1acdd778aa90cbf55b729331ec69d022d75b2e585d4a69f4f64211f51b1b2067e00c74581d099c5c18037515a8
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x851008010000000061000a10002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x38942e870901a723688
  | 5, 0 => 0x6db6db6db
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 7 := S_60.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (37, 5), (22, 6), (16, 48), (17, 49), (18, 50), (19, 23), (19, 51), (20, 52), (21, 23), (21, 53), (22, 23), (22, 54), (37, 33), (37, 36), (37, 39), (37, 53)]
def r1sG : List Nat := [16, 17, 18, 19, 20, 21, 37, 22, 16, 17, 18, 19, 19, 20, 21, 21, 22, 22, 37, 37, 37, 37]
def r2sG : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 48, 49, 50, 23, 51, 52, 23, 53, 23, 54, 33, 36, 39, 53]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 16
  | 5 => 39
  | 6 => 16
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb067f19393170f728eb2055a7be3ddc27b8d6788450b342e3d25e2e835dd17fc32be88f92358db33158c6f0d1141f46f1030ab590e18e02c0c841e6201edd381
  | 5, 0 => 0xfe73ccd7fa0ec2bfe90591d1df4fab6dd9061dc8ce12d650c16287ecb1913521a52812d995ad731f90e9cf3d8d8b89ce899538957e36a1b87be4219c79ebcb4579d197a07168902f6dc40ebc6d1db9bc6d0386176cf22bba5f214d135c02be105945a2a9567cb6dc3e8c99ab3e5066413cf8ed7f3974e0702ffdf6432e297cdd2c779cdd16ea88c31590f2791141f46f111a234f0f9514680c0af405
  | 6, 0 => 0xede69525ba2e04549661eed3963660d17c9eb1d47af1d1cd67d0cec255bbd1f43ed5279027b801ee236d2b7b2352f7d61249c6e80893e0840322b61c003c1023
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00cc00cc00ccff00ff00000000a000a000a00000ff00aa00000000ff00a000000000ff000000ff0000cc00cc00cc00cca000a000a000a0
  | 0, 1 => 0xf000a000a000a0ff00ff00ff0000ff000000000000dd00dd00dd00ddff00ff00a000a0a000a000000000ff00a000a000a05f005f005f005f
  | 0, 2 => 0xaa00aa00aa00aaf000f000f000f0af00af00af00af0000ff000000ff00000000ff00ffff00a000ff00a0a0000000a00000df00df00df00df
  | 0, 3 => 0xff00ff00f000f0f000f000000000cf00cf00cf00cf0f000f000f000fff00aa00aa00aaaa00aa00a000a0aa00aa00000000ff00f000000000
  | 0, 4 => 0xa000a000a000aff00f000ff00f0f000a000f000a0ff00aa00ff00aaaa000000aa000055005500550055fa00fa00fa00faaa00aa00aa0000
  | 0, 5 => 0xf0000000f00000ff00ff00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1824004081213418121440405134192051418240841823c1438d040418230042c204a4189081418204841870804182045410204040c20404
  | 5, 0, 0 => 0x18258c5d460810085182581814e18204057c27815d4608100a51870965d4609d5dc519b09605460810135182581694608164050060812118096057518205721460960555
  | 5, 0, 1 => 0x1820579d5605751351a6081014608d04051829415d4608155c50960624d469160635182062714658189450960404d46081011518204071465810145182841014e3560575
  | 5, 0, 2 => 0x81013400604051060810145182a41014b1820405a0608101464820405
  | 6, 0, 0 => 0x1825815c0618235605761825815dc6182856057600018204040060815c0538609605761825815d361825815d960025815d350060815dc50065815d451825815d461825a905767c609605761a40960576
  | 7, 0, 0 => 0x60960575
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7233c0040f30183c0040f001003ffbf0c7233cc060
  | 0, 1 => 0xf30183fffff00000033d9df30183c0040f3018033f9f
  | 0, 2 => 0xf369abfe0f0f37dbfc00400ffefffffff03008033f9f
  | 0, 3 => 0xff83c3c00400c7e3c01f0ff369abcc060f00103c0040
  | 0, 4 => 0x682bfffffff83c3fffff0368a832595ffebebcda6a
  | 0, 5 => 0xf82c3cda6a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcffe33eb700c720036b700cadc023ff004d72331c860
  | 0, 1 => 0xcfa183fff008adc01b7d9dfffd8308000cffd80e379f
  | 0, 2 => 0xd769abbe8f0d77dbdc00ff0523ff3ff60872001f7f9f
  | 0, 3 => 0xffffc3aa0005d7e3c4170fdffdab5da60d24803ab700
  | 0, 4 => 0x10482bbfff0cfa1837ff6a876800a2595ffebeb5da00
  | 0, 5 => 0x8fa003fff6a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 42 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 42 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 42 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 42 then wireAt i else 0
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
  | 3 => 1
  | 4 => 20
  | 5 => 31
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x2769c3ca
  | 4, 0 => 0xe6de7835cd6c430d972bec707ec192f27cf187e57c9eb1d47a18842a6bf36b5a6a23604d682e3e8e678e6142674a5c9265be563562e5527a6274ddc845583f6e3fd6a0dd3f468ed5214ae82d06fbefb2
  | 5, 0 => 0xffeea9ccf6b07824ea1e5057e84e454ac80c4017b2872732afb5bd52a5e2e6eba031ac3496547c3093679564917273a5908e91a98f028b4c8c43bb368c2987917ab441cf77eaf6d16e9c7485688ac3ec68111a2b653816705d1313af5b4308a257d4bafc44dd4d5e2d3ce8dc2b9008d51b1c5acb1362856e01beb4d9
  | 6, 0 => 0xf150752ed8f9f269bf98b147a5e2e6eba3f876e644608fe22932dee32659db2811927a610eb976a6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x81100000000e1000000006100000000a10000000c410000000021000000004100000000000000000401000010440200003444020000048402000004804200001000e2000030440200000100e200001000a200000100a200003404020000204402000041081200003244020000244402000034085200d424440300
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x13dcd6ad8b5a90941cc520c41
  | 5, 0 => 0x4230843108c2178deb6ac2918ce729421084230
  | 6, 0 => 0x2318c6318c631
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 39 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 39 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (20, 4), (21, 5), (37, 5), (24, 8), (40, 8), (25, 9), (41, 9), (28, 12), (44, 12), (29, 13), (45, 13), (16, 48), (17, 49), (20, 52), (21, 53), (28, 60), (29, 61), (40, 32), (37, 33), (41, 33), (37, 36), (44, 36), (37, 53), (44, 60), (45, 61), (56, 48), (57, 49), (56, 60), (57, 61)]
def r1sG : List Nat := [16, 17, 20, 21, 37, 24, 40, 25, 41, 28, 44, 29, 45, 16, 17, 20, 21, 28, 29, 40, 37, 41, 37, 44, 37, 44, 45, 56, 57, 56, 57]
def r2sG : List Nat := [0, 1, 4, 5, 5, 8, 8, 9, 9, 12, 12, 13, 13, 48, 49, 52, 53, 60, 61, 32, 33, 33, 36, 36, 53, 60, 61, 48, 49, 60, 61]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 57
  | 5 => 264
  | 6 => 156
  | 7 => 17
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfec08271fea848f2f19b8fd7ef0192add9ccd0f7d51758b3cf7cad01cdc41957cbb7468bc21f6ebebe4d441dbdee9365b4950578b4108d6eae934b96a8e832d0a3cfc571a33b7744a118a3799fa0bd5198e52c04909bd2bd8458d15f7a2578907743c20f76ab1aff764346f3720e5535710236b26f1b2ec36a9e1219672d8e9b61a4ba6a614609b25ac7e41259e13d95539f75295340c4714dc777ac491ef4f744759245429e99103cd06b3939be2ae139990d5c32dcff972de6f1ea2d98387b2d3987c32b1e8355283cccd426c640ec1aef07f51826996016ee94e211a032e70b76a3fa
  | 5, 0 => 0x35faff6935623019353b48fe341b48962f3d63722bbb749f2a90e3872a46b7ea2a2f97ce29d0e7162970276b291176b327e574fd27b6434c2594ed4824fa4d5024ab8d3a244cdc8223afafd3232cdc1a2303157422435f092226b57621235ea120c4ade91ecec7021a419dce19bf080118c38aaa17c349a816a34940169602ce1644988815b64ad21576026615311b1d151751ae14ed8b081435a1ab13c61401123c07f61218a579119b13ac114214fa10e364420f2f613b0e4375490dccc3f40d41d8cf0b8311020b48de8b0b02f9950aa448dd0984487508290f780738452905588e5603abebd50259b5b50254fc1901eff8ad01b9a23c018325360124747e
  | 5, 1 => 0x7454c5b6741ce36b7138cd4f710236b270f59bda7018cce76f89194e6f6a45496e86dc2b6e5716ce6c9ee1d769c8de94696a2ddc67b8f8f064d7426f64128c656275774f6203427b611f9ab461185b2260a208e75f218bfa5ef21cee5e40e35a5dfdb1e55d20e2f25cc2323a59a6f7e258e3655b58b80f2958595e715787a9ed5758fe5557395e095553cc3f54c10efb51bb5bcf51596b5e4f8823384f0b58864e4e1fbd4af658a94aa284bd49d6584149ca4845498284554977a7894923d39d489b48ce485a1a0e483c981647d295f046e953a0468aa2e844dacc6b439b69804375bbe042d29a893d06ba2c3bab389a3b5af80c3a85be62377df70635fc7a9c
  | 5, 2 => 0xaa29a917a8d38ddaa7546a67a5a6a055a574b394a4869feda427ef35a0a3c0b79ffb878f9ceae5b39c72cf639af49e339a711d999a4ecc03988f7d0c9830cc5497f37a3197b0f467975243af967bb3309671158195f048db959198239441824e93da809f92d7e4bb9244addb91e5fd2390c5fcbb908d36098f74bf0e8f544e888f160e568e344e208dd59d688dabd6c28d84afad8c88cb6a89f2fbbe899b69fb89604e2e88ff042988c4d97c886628c48818f33887af277c8684ec4185ec3d3285da192184546dd483603c40835480ef817ec620815f34a280eae7a1802415497f9381397d9ea3ba7d3ff30279ad860e79466d937778702576a6b995756d5234
  | 5, 3 => 0xf0f0762af09bc323efc034a5eec1b847ee58d64bee1a3387ec791f78e8476508e6b0aa10e651f958e50f84a3e4cebcbde3e339b9e2e175dae28d6eb0e284b193df79c753de1c0305ddf88c35dc2087f0db60ec56db310c51dac18e35d9813583d932bf97d89b1fa4d7dfd7b4d71fe873d6d46918d584c1d3d3af844cd0a3c694cf012022cc24fec7cbce57dccb3ac0d8c9fb638bc938b9b8c937450ac9289dfbc7c9a440c676364ac4e90a55c4c74fefc360d077c302f9e0c2ecece0c240d00fc1e21f57be562267be521469bde0e78abc60b320bc276d6fbb2a6955bb2a414fba4c545cb86c9d89b842d6e3b56a2410b3440a1cae80ecc1aba85a37aa8859cf
  | 5, 4 => 0xfec6e30efa1d805cf635be59f4eff3a7f454e305f4405b34f260a461f1886b59
  | 6, 0 => 0x7276daf26ff442736e62b62c6e148ba06dca071d6b5f37666a48090d67f9105866096fec6446730f5d261f245cc2323a5cb0fdbf5ca9234c59e07bb95832ef7357b55da656955d3e567243e75636ac8654a275ab546d3160516491bd4ff6ba1a4eb31b144e3589474a751f1f49ca4845487fd2d2485063c64779459b4700022045ab9a484561747c449839e44441741443e2c35c43bf601d437d8b7f37bbfe18362be9a83544ae2134d6177a3392b8f3332976b232624a78241d2fd822a464bc20c4ade916198cbe145db8a31154f28d1034f2250fd6416d0fac7ac70ef334200e75550c0dccc3f4034cae93021f67b9018aaa500165ceae0161c58a00c9958b
  | 6, 1 => 0xd857ce59d7f91da1d7954a25d734e786d614e71ed5b63666d35a0f63d1191397d074f63acff7fa62ce333d32cd133ccacced4e8eccb48c12cabf3fc5c4b368d3c13e1e8cc04c0e77bfdd6677befdb25ebe2129a2bdabdc9fb647fba9b2b79cd3aeea3562aa120ff1a73059709f9677639ed5c8239de7d92b9db2d0bd9852f4fe9816f0069731bf22928b0726918472589132a11390b5a53b8d039d9a8ca4ece28b84ec7a8b7f2d7687ace8be857113ac856ec4e78499f91a845a59ba8383c93b832518838299ae2e817645f37f346c797eee132e7dce12c67d9841007d6f620e7cff91f17c1e24617c198fe07bdf91897b80e0d17addb373756e3ecf74186ca1
  | 6, 2 => 0xfffcab18ff9d6f7bff343c92fdeb7a4df908b37af7ac5ee8f68c5e80f62dadc8ee2c8a89ed04c123ebdda1e5e7aeb8d4e72101e6e68852d7e5b63f85e23bf65ce1c2782ee1151e84dff51e1cdf966d64de4e3a7fdc22d962db02d8fadae6b231daa42842d9f4ca99d977cec1d8d4ca31
  | 7, 0 => 0xfcde5778e335c3d3cc9e836fc7ac3e4dc57e2f84c50133acc2be4c71b9bca21d79ad02ed788d0285782e51cd702d2e8e6a7778196921a5eb6888f6dc433ec29130ead967
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccc0ccc0ccc0ccc3030303030303030c080c080cccccccc000000033333333cccccc8800000003333000033330000cc00cc00cc00cc03030302030303020
  | 0, 1 => 0xc0c08080c0c08083333333333330000cccc000000000003020302033223322c0c08080cccccccf333333300000000cc00cc00cccccccf020302030203020
  | 0, 2 => 0xc0c0c0c0c0c0c0f030202020202020cccc888800000003300330033002200c0c08080c0c0c0c33330011333300000000cccc0000cccf300330000000000
  | 0, 3 => 0x888888888888888b030303000000000c0c0808000000000000001133333333cc88cc8800000000033003300330033cc00cc00cc000000000111133333333
  | 0, 4 => 0xcc88cc88cc88cc88000333333330000c0c0c0800000000303020203333222200cc00cc00000003333332233330000c080c080c0c0c0c3333000000003333
  | 0, 5 => 0xc0c0c0c0c0ccc0ce222222233333333c0c0c0c0cccccccf333332233333322c0c0c4c4c0c0c4c4000111100001111cccc88888888888b300330033333300
  | 0, 6 => 0xcc00cc000000cc02223222322232223888888888c8c8c8c303030300000000cccccc88cc00cc03030303030300000888888888888cccf333222233332222
  | 0, 7 => 0xcccc00000000011001100110011c0c00000cccc0003031303130313031cccc8888c0c080833220000332200000000444400000003030303000003030
  | 0, 8 => 0xcccc8888cccccccf333330000000000cc00cc00cc0ccc0e323232322222222cc00cc00c000c003333330033333300cc88c080cc88c083333333300003333
  | 0, 9 => 0xcccccccccc88cc8b33033300000000088888c8c88888c8f33333333333222200440044000000033223322333333330000004400000047030303033333030
  | 0, 10 => 0xcccccc88cc88cc8b3300000333000008888888888cc88cf030303030303333ccc08880ccc088800003322000033220c080c080c080c0b333332222222222
  | 0, 11 => 0xcccc000300030303000303000440044cccccccf333222233222222cccc8888c8c88888033003300300030c0c0c0c0c000c000003000300030003
  | 0, 12 => 0xcc00cc00cc00cccf33330300000000000cc00cc00cc000333322223300220088888888cccc888b333001133330011cc88cc88c080c083333000033333333
  | 0, 13 => 0xcc00cc44cc00cc4400000000000333300004444444444473223322332200000c0c08080c0c080b3322222333222220c0c0c0c0c0c0003020302000000000
  | 0, 14 => 0xcc00cf333000030300000cccccccccccccc033330303333300000000cccccccccccf3333330000000000c0c0c0c0c000c03333333333003300
  | 0, 15 => 0xccccc8c8ccccc8cb030333330303333000000000c0c0c0f333333330303030ccccc0c0c0c0c0c3333303033333030000000cc000000cf333330033003300
  | 1, 0 => 0x3333333333333030cc00cccccc00cccf33300003300000000000c0c00000c0f332333233323332ccccccccccc0ccc3333333033333330
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa021016415021406402010c0440201130440a120106402010b0440a100f11402100f0440209080440e0d010840a02010c40a02010b40a0209084030207064020105044030201004
  | 4, 0, 1 => 0xa02161a40302011e41502101d40302010640201061c4021b090640a02090f40a0f1a114020f1a0441502190640108110440a01001140201000440302010f4021006184150210174
  | 4, 0, 2 => 0xa02012440a01161140201160440a020f2340209210440a02190f4010f11044220d010641502100f40a02092140e0d011642001061f40a02140f403010611402090f0440e0d010f4
  | 4, 0, 3 => 0x302010840a020105401061f2640302011741510061140201240440201210440302012541502101e4
  | 5, 0, 0 => 0xa3302010650e0d01321f50a0201063150a30011711530020117045011f17110450a02012f1f50209062e04502092d1f0450a2202010650a2c02011750a02012b2a50a2902100650228061f0450a27011711502270117045
  | 5, 0, 1 => 0x2011f340450a37061f1150a101e1f1150a021f1723502101e1f0450a02011e2e50a0201063650a1502100650a0201063550a2c02010850a020d010850a270108115022701080450a02191f1750a0227013450a02012d1f5
  | 5, 0, 2 => 0xa301006115300210060450a02010639510061f110450a01062e1150a3002012d50a30020f1a50a012d1f11502012d1f0450a2c0201005000a02100f40a01381f1150a0227012d50a3002013450a011f341150a3002101e5
  | 5, 0, 3 => 0x1062e110450a01063d1f53002012d045012d1f110450a0227013c50227012d0450a3b02010650a2c02070650a01321f1150201321f0450a0727061150207270604502011e2e0450a1502011d50e0d061f1a50a2c3a01065
  | 5, 0, 4 => 0xa01063e11501063d1f0450201063e0450a1502061a5000a010811400020108044033002010650a4202010050a0241010650a0219321f54001061f3f50a0201172a5030227010650a02011e3e50a0201081150a2902061a5
  | 5, 0, 5 => 0xa0245061f5061f1a110450a0210062a50a0227090650a0201443450a021b011752c0302010650a02091e1f5000a020f1a40a3002430650a30021e1a50a43061f1150a0209061f50a1e1f1a1150243061f045021e1f1a045
  | 5, 0, 6 => 0xa02010649502091e1f0450a2c02010f50a021b010850a020d010f50e0d011e1f50e290d010650a3002090650a0201481f50a09061f1150209061f0450a4702010650a1502010f50a30061a1153002061a0454602011e1f5
  | 5, 0, 7 => 0x34202010650a0201064b530020906045000302010640201481f04509061f110450a2902011e50a2902011650a024a090650e300d01065470201060450a30010f1153002010f045022709060450e0d2701065020d1b01065
  | 5, 0, 8 => 0xe0d19061f50a0201541f50a0253010650e150201065024a09060450a1502011e50a0201065250a0227015150a5002010650a290106115290201060454f0a02010850a02071b0650a024e270650a0201064d54c150201065
  | 5, 0, 9 => 0x150201060450a101f1711502101f170450a02012e1750a4256061f50a0201065550a024a010650a2c02011e50a02061a2a50a020d011650a27011e1150227011e0450e0a02010850a3002140650a02010f1150a4202010f5
  | 5, 0, 10 => 0xa0227065850a2c01061152c020106045270106110450a02191e1f5000a010f1140002010f0440a0106115250a020108045020d101e1f50a30011e1153002011e045011e1f110450a5702010650a1501061150a300210175
  | 5, 0, 11 => 0x2061f230450a02061f5a50a0210062e50a3002190650a02102d1f50a19061f1150219061f04502012e1704530010611045024a01060450a021e1f2350a02101f3450a02010f2a5301502100650a01591f1150201591f045
  | 5, 0, 12 => 0x21f171a0450a3002012b50a0302010650a0261010656001061f5f50a015e1f1150a0201065d50a5c02010650210062e04502102d1f0450a02012d2e50a5b02010650a0201173e50a0210321f50a3002062350a061f23115
  | 5, 0, 13 => 0xa021f341a54f021b01065660210061f502012d2e0450a02061f6554c0a02010f50a6402010650a0201066350a02091f175001502100640a6202010650a023a010850a3002171a50a0201083e50a02011e2a50a1f171a115
  | 5, 0, 14 => 0xa026c010650a3002016b50a012d3d1f5020106630450a02062e1a50a0207063e502091f170450a022d1f1a50a026a010650a021b011e50e0d011f1750e0a02010f50a02011f6950a021b016850a0267061f50201062a045
  | 5, 0, 15 => 0x12d3d1f045720201061f50a02011f7150a0228061f502062e1a0450a3002100f5022d1f1a0450a2902011750a1b0106115021b0106045700a02010f50a026f010650d01061f6e50a02010f0450a02321f1a50a0201066d5
  | 5, 1, 0 => 0xa0201061850a1502011750a74011f3450e01061f7350a02013c3e50a0209062e50a02092d1f50e0d10061f5
  | 6, 0, 0 => 0x2012d1f045000a020727065020901061f046000a300210065000a10061f115000210061f045000a0201062e50a020d061f1a60a420207061f6000a02012d1f5000a02011f345000a02101e1f5750a0201061f60a020901061f60a02273a010660a0210061f116
  | 6, 0, 1 => 0x700a02011f176000a3002061a50a0201061f586000a061f1a1150002061f1a0450a0201061f6e60a02011f170460e0a02011f176000a021e1f1a5000a0201063e50a02061f1a11600000a02010840a027601061f60a025601061f60a024e01061f6000201062e045
  | 6, 0, 2 => 0xa30020d010660a0d01061f116000a3002010f5020d01061f0460a0201061f3f60a0201061f7960e0a0210061f60a301502010660a2c0227010660a020d27010660e020d01061f6000a0209061f50a020d011e1f60a29020d010660a780201061f60a0201061f776
  | 6, 0, 3 => 0xa0201061f5f60a0201062e0460a02011e1f1160a02012d1f0460a4202011e1f60e0a0201321f6000a2902010650a01061f113f60a0201061f7d67c0a0210061f60a0210061f046000209061f0450a7b0201061f60a7a0210061f6000e0d01061f50a2c300201066
  | 6, 0, 4 => 0x227010604500000a02010f40a660201061f60a02017e061f6000a3002011e5000a011e1f1150a300201061160002011e1f0450a42300201066000a1502010650201061f110460a4201061f116420201061f046000a02101f175000a0227011e50a02270106116
  | 6, 0, 5 => 0xa800201061f6000a02061f2350a017e061f1160a300201062a60a02061f1a0460a7a02061f1a6000a30010611500300201060450001061f11045400a0201061f60a2c4202010660e0a02061f1a60201061f045f60a7f300201066000a2c0201065000a270106115
  | 6, 0, 6 => 0xa020d011f1764c0a3002010660a028227010660e0a02011e1f60a02012d061f6000a0201062a54f0a022701066810a0201061f6000a021f171a50a0209061f0460e0a0d01061f60a460201061f6400a01061f1167c0a0243061f60a02271b010667c0a02061f1a6
  | 6, 0, 7 => 0xa7a01061f1167a0201061f0467c0a0227010660a300207010660a0701061f116020701061f046000a021b0106502012d061f0460a022701060460a7a0227010660e0a3002010660e0a01061f116700a02011e1f60e0201061f0460a02011e1f0460e0a022701066
  | 6, 0, 8 => 0xa02011f171160a4202011f1760e0a0219061f60a028401061f60a0201061f8367c0a3002010667c0a01061f1167c0201061f0460a0201061f736700a300201066700a01061f1160a020d10061f6700201061f0460a300201060460a7a3002010660a01061f11046
  | 6, 0, 9 => 0x600201061f0460a022701063e60a8501061f116000a022701085860a0201061f6000a300201175000a011f171150002011f17045000a0227011750a600201061f60a028501061f6700a0201591f6
  | 7, 0, 0 => 0xa02011f1757c0a0201061f6700a0201061f60a0201061f0460a7a0201061f60a020701061f60e0a0201061f6000a300201065000a01061f115000201061f045000a022701065000a02011e1f50a0201061f1160a420201061f60a020d01061f6000a02061f1a5
  | 7, 0, 1 => 0xa0210061f5
  | 8, 0, 0 => 0xa0201061f5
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
  | 0, 0 => 0xffff3ff81f5e78703ebff5f8007eaaffff02aa1e01faabff570ff007d79e1c
  | 0, 1 => 0xaaf3439ffffffffc00000007d75eba0aaff57fffe05543f57fff787d71e18
  | 0, 2 => 0xf050c3c615546063eb808887eae1fe00aaf3439e01faabc3fc0aa87ea81540
  | 0, 3 => 0xaaeab3341f4050402a808080007eaaffff02aa00547807ff570ff0028feeef
  | 0, 4 => 0xfffebff41ffffffc3e80a080557fabf02a00021fffffffc3ebcf0e78000000
  | 0, 5 => 0xfaffc3f55dfeefc3ebff5fffffffff0fbf3cb80a201103ebaaccd7eafffef
  | 0, 6 => 0xfd502a8155d5e66eababcddf8280140fffc3fe01f5e7872abaaccd7d77fbbf
  | 0, 7 => 0xff02aa000028014003f55787d7be1dfaef3639e01d2aa8144022007d01410
  | 0, 8 => 0xfaeff77ffaa05503f573ff1fd7d59dafd5c3e81fabfffbffebaf5d7ff81550
  | 0, 9 => 0xfffebff5ffe05542abeaced7fffffff00000001fffffffc000000007d7febf
  | 0, 10 => 0xfffebff5e01e2ab2abafccf87d79e1cfaef37781fe05543c1420f17ffd5dda
  | 0, 11 => 0xfd55e1f587840003f557fd775bbafaefb73c054600703eb0f0800006003
  | 0, 12 => 0xfd5c3fc1ff4050400a8f00ffd761bb0aaeff77fe01faabffff8fac7807eaaf
  | 0, 13 => 0xfd5c3fc0000000001455332ffff5ffaf040c347f5df6efbc1430f187d01410
  | 0, 14 => 0x3c01fe01e2833ffffffff82febef0fffffffffe05543c1400f07ffe1ff0
  | 0, 15 => 0xffefff7e1ffe7d700003051ffff9f5cffaf3c39ff5ffafc0a800087eae1fe0
  | 1, 0 => 0x1fffffffffff0ff878060aa000500281ffff7ffbfffcffe7fffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcf8f3ff99f1e78733838fff80001ffffe6fc001fc1f80033030ff067079e18
  | 0, 1 => 0xce0f3031ffff8003f83f00067071fface0f3fffffff80033030fffe7071e18
  | 0, 2 => 0x3070c3c79c1e6063f9bf00066061980ce0f3c39ff3f800007c0fffe6060000
  | 0, 3 => 0xaa6ab3359f1e0003383c00000c81fffee6e800067e7807f303000000c81fff
  | 0, 4 => 0xee6ebff403e00003383c0006707999a33f3c001fcdf80033838f0e7f07ffff
  | 0, 5 => 0xcf8f3c3f54d57fff3e3cfffff37fffacf9f3cfa03201997f9bfccd66061fe0
  | 0, 6 => 0xcc0c3fc174f5e66ea9aacfd98386000fe6fffc19f1e0002a9aafffff37f99a
  | 0, 7 => 0x1f0000023228017383c0006fcfbe1dfe6ff031dc1d0000064000067c79e1c
  | 0, 8 => 0xfe6ffffffc1f80033030ff1dd3d799acc0c3c01fc1fff83b83af0c7fffffff
  | 0, 9 => 0xfffffff59f1e0002a9eacfdfffff99a11914001dcdd7ffc0640002e7c79e1c
  | 0, 10 => 0xfe6ffff59c1e0002a9aaccfe7c79fffce0f333000c07fe881820f17f37f99a
  | 0, 11 => 0x19b1878704645fffff37f99afe6ff33467e780733e3cf0018386003
  | 0, 12 => 0xcc0c3fffff1f8000cfcf0007f37f980aa6ab335ff3f8017b9baf0c7f07ffff
  | 0, 13 => 0xcd9c3fca00007ffc0640332f73740003060c305dcdf6668c1c300067070000
  | 0, 14 => 0x3ffc1f8003ffffff07f3fe00001f03fffff1f8000c1c30f07fffffe0
  | 0, 15 => 0xffefff3d9ffe7ffc00000f1fffffe1cff8ffc39ff1ff87007c000fff07ffe0
  | 1, 0 => 0x1fffff87337f0fffff07e000007003c7dfdf7ffbffffffe7fc7fffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 135 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 135 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 135 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 135 then wireAt i else 0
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
  | 4 => 69
  | 5 => 325
  | 6 => 264
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe9147bbfe63538acde914340de329288cb3aa893c676364ac62956fac33476e3be96c7bfbc84c30cbb55ba51baf70999b1db8595ae21fe9fadc34de7a9b5d0e5a7ff1fa49acb63f29ac4562c9a65a57496bde6f08c8cc00c8c2e0f5483b8bed282d9ebab8299ae2e7936255f6842904c667fd58164c326cc646476145f8c565b5b674cc95b5904965799eab853e303ea526888ca516c8c1f4deb7dd44577782e3fa70f443ea568bd3cb6a8413addfa8a3425ef603392b8f33273539231407e662f67968c2882a1eb2823f13326a12367205b6dd01e4894711d20fdae1a9d0a29138f56f3129dc52f123f147710774977101898bf08aa265205854a9502964fd9
  | 4, 1 => 0xfe9d2146fdd255c4f3edd319ecd5b1d0ec770118
  | 5, 0 => 0x30ead96730a094eb30549f552f349eed2ed5ee352d75a4bc2ba2c9892b4f98362990e18927e50a9a267aeb4b2662478d25ea870d2563dc89255aeae3254521d824bb795422a464bc228ca40f21e50eaa21cfc3d721865df21fca8cc31f7ce0791dfaa2761c37a5991c02495a1bda07d51b7b571d1b5a9cff1b2bb8db1acd08231a6d4aec1a0980821915df4f18e9a88217456077163a46dc15bd2e7c152c073e142170351299b2c411691bd30fd6416d0fac7ac70d162e6f0aa19bd60a4278900a105bd4082e2ac507d51e2e0745f6210702020e06686d540658a45e05e9a626037eadbe034cae9303425ce702a29839025fb02501c0f1cd00f91fb0006bdb7e
  | 5, 1 => 0x6621603a653667d863fe7eae5ffc3f905d9495935c46d5d75bfb67675b7a64ca5b5bf0255b4b0f1e59dc2d96595e4d5c5853855255f1909955d90bb55592dfe1555e07c453a2f37352e9b55f51c67cd9516c8c1f50442788500ecb494f383aca4ed98a124cf62a714bbde097497bdd89485bdd2147fd2c69477e12684644ae8945e5fdd144afdd2a44512c72438ee6b943039db142f70c72426b12b74228ddd941ee5ded41ca2d214176844a41392adb4122b05e40da7a234048da7c3f931ab23a4652b53a20694a394121ba38e83da238a1b82a3788b22b36e547f736497a45353db43135054274337966f53323a06f331ab63d3312d9543274ca6e3206cabd
  | 5, 2 => 0x96088f68959369ed9498538f9439a2d79418e8b9935d84c7915814099003ac318f867caf8ec0617f8e61b0c78d86a45b8c58334e8b5cd8ad8b2f1d6589d37cd1896a89b38801feaa87af7562876dbb7f86f6374e85d47a29845a59ba845875ba8450705c842b51cb8342f0dc82d62efc82bd0fd6825e5f1e81d81ded80aad7138084dfcb7ea87b457e4549697e11bcb37d6f620e7d3ce7a77c990c627c8dddd37c1e246179ad02ed7936255f788d0285782e51cd77ac95e0774de52876125c2c7517cdda74b91d227460b0ec739f9ca17257e0fe724f08b870fddbb0702d2e8e6f9d70846ea3f9ab6e724ebf6b90983e6b01ff036a77781969970b746756caad
  | 5, 3 => 0xcb3aa893cabc22c8ca96037cc99febdcc901321dc86a1806c855b79fc80b674ec67a32ccc58a7fcec2cce36ec26e32b6c082d600c0039f3abfe0958ebed0a2f8bd51bdd5bb41c5bfbae31507ba548d9ab9ff77efb9e0fc18b7c438d3b748d6ccb6f2a2c2b6e2b0ebb524fb9fb4bc3533b4b75902b3049e6fb05f40aaae40e734ade2367cad2c3b53abe1ec29abd8b903aaf6a970aa9bb8e0aa62e560a8e1dba7a8d0d2c2a7ff1fa4a7eb2b12a7078dfaa65b8aa7a3d7d87da39c0815a347918da1ce60f2a158a3a2a02b5cc89f501d439f0e80f29e2228439db7f1b39d3508ff9c44f9579c26cbf69afad48a9acb63f299af7d749906510e97e650a69731bf22
  | 5, 4 => 0xfd0db40cfcde5778fc989f54fc598220fc4ce5a7fbfad168fb19ee34face2749fa86b4bbf99701bdf96922cdf902ff5cf7ec70c8f74a8e9bf73db94ef72d1440f6df0896f4c983f4f4a25cd9f3e6bdfdf15e3fc4f09d402af0528ebbef1db42dee9faf9fedfdb3c5ed9f030ded631480ea01c9c5e8800821e7d63d54e7466b3fe611d111e59ddfcee4f5a018e3d67993e335c3d3e2647a02e255572ee24d6923e1eeb86be0902350e02192c7df852577df84c898de8632c7de2d5ee2db4da194daa71918d97f1723d89d5889d86beb13d437deb7d4063ec3d1dd2437d10cb2d1d102774cd0f94483d0ae0219cf519e80cef2edc8ce39afb4ccec9dc1ccc78da7
  | 5, 5 => 0xff472a82fea2856bfe7131defd58ed45fd20aeca
  | 6, 0 => 0x40a3b3863e500dd23be1a01d3acbc1763abca6d3399ca66b393df5b338a7ae2638481177367fbd94358d480d3505427434e41ba734d03973343d686b32ee13dc327c7d04327939dc31a0703c3159427d313cd2742f4278dc2ed2432c2ec86fcd2e2278742de2902e2dc3c7bc2d3836de2d299f7e2c9b71eb2c3cc1332b32192129aa03b125c2a47d25a9ce3523b7f5d721232dd12022cc481e85e77f1bde04401a81b71a1a404ce91886e88916d8fd211698f794163e719b163a46dc13fb8a60124c7d471204503610f573250e8e73fd0afefb0508f8b39008836d2807d51e2e072d9afa06c6a9950694ebeb05304ddc04c36f2003b5e5e901fcf0900030e67c
  | 6, 1 => 0x7b3ea68a7ad1c2707aa3c0637a3913617a1ea62279bff56a794d8385780b1a1277fc9e6277e3282076ade48575488a7c747577fd744bcd4e7445d9ac737fbd9271bed22b704f405f70235e056f6675296ed843656e66862c6cb46a0c6aaa787e6a5b39836921a5eb674d25b66685bbcb65b8335c653667d8648c8d736455fb33638a2493630d28bb61c1332d60ca41805f542ded5f3e9b105cd2369c5b9ff6d75a663c115a4c472b595dcf5f57c8972c54eedf1651b16e514e2ffb6d4c65983e4c06e7864b29f2c94a9ddf6a499f19ae494068f648cb8ba94637ada744099ede43bc545e438ca30643008fa742e5c3df429af5ec428713274149bbcb40bda86c
  | 6, 2 => 0xc57e2f84c1ca31ebbf70a497bdb61824bbfb03d3bb41c5bfb9baee22b70e598cb67a6c83b61bbbcbb5137d59b4e69fc1b273cd67b0ecc6deb0b46aecaf7648c1ae3fdffbad8e852dac092051abd66925abd57362ab5134f3a9550c6ba864e217a800c496a7eb2b12a6e0c42ea6821376a640cec7a5e25b97a1763a1fa05639b79ff788ff9fbd8aa89e80f0379dbc80f79b446f529aea4c8798c15e1497f665c097443339938a29819360afdc927e6e7c9240af4b91300540903c8f078e9d0f008e72be008e58c91a8c7e9ded8b14505d8a3d1f0a89de6e528538e25f848fb5f98448b87d8268ca738141b8e281357f027dffc10e7d1812c87b69c6d27b5cfe77
  | 6, 3 => 0xf3ab496ff3805acff37d2686f34c98b7f0f73589f0bdfbf4f0bb3d21f09884d1ee3f4a8eee343dd0ee1b43fdedc77011ed448ad2ec04c4abeb0c2bfde902e773e8865fd0e822043fe7ad1545e7146636e708ad03e6a9fc4be6804f56e4f948cde3e71ea1e2e1ab1de2065f60e14ab7a0df84c6ecde4e9ff4daa71918d95c5ad2d8f32297d8b6a7a5d72e4c09d6b15031d5fe33e3d5faf238d5bc71e4d59c4180d57b8762d46e68f6d3798aa9d2a30503d1df93b0d0b6ed31cf0e756bcef6ce76cdf06ea1cdb51327ccee59c2cc3269eecb6cbea2cab9a254ca4243edc99fd69fc8f078f6c7ff5cb2c7e567ccc7d0788ec7a5af52c771c7d6c72d62cfc6cbd1a8
  | 6, 4 => 0xfe6ffb15fcfcfae5fbdcfa7dfb7e49c5fb534a36f71871dff6b9c127f46c4204
  | 7, 0 => 0xe8865fd0e3c1d732e054aec2dda09adcd3b21256c2a4578bb479dde1a323d1d6938a29818cff9f0a76e6845d66c80b75653667d8390efd9136487f012f8f293226460bbe1acbddc71944d73e03425ce7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x440e202000000e10100000c4101000000e102000280e20200000c41020000081101000000000200410c120200000000010000006102003104020200320c4202001040a202001040e202002000e2020032404201003248020200400c420200104c42020000080100001000a202001000e202940440e3020000002100000100a201000100e2010000006100000000a100003408120100410812010000000000
  | 1 => 0xc8102003140a202003140e202000080e202003400a20200314c02020000006101001440e20200410c92020000080102000180a20200310c0202003040a202003040e202002040a202002040e202003240a202003240e202000000410100324c0202000180e2020000806202000080a20200324c8202003100a202003100e202003000a202003000e202000000a101003100220200340062020000040102
  | 2 => 0x85101000008510000000c110200000c5102000008110200000c9102000000210200000c0102003040620200204062020032406202003408520200000411020031402202000440a20200400c9202000000210100304c420200204c420200324c4202000000a102003440a202001440a202003240220200000c01010030006202000008510200400c52020034002202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1c10b020000e1a3010b04245880228480002038104182840608080
  | 4, 1 => 0x1600305284c001000020300101880000911101018000400000e1018f
  | 4, 2 => 0x21608203
  | 5, 0 => 0x60c223a710a00060f9e387401c3660d190000c013000c172c00a80
  | 5, 1 => 0x5600ca33ca89803600c80527518000714270098e1f062cca5480119e
  | 5, 2 => 0x6cd900460023102c0b2f3ab80273a01498060168042591ac3ca8f9d
  | 5, 3 => 0x726001600600385a01bb600d45ab16d1398001cca33ca8f194678c84
  | 5, 4 => 0x72602020674c007e6001b36f9e8352f10b5002cc187601c283491d00
  | 5, 5 => 0x5ab54bc0000f39009d3003e00c000e7a1986ae614100d802d2446034
  | 5, 6 => 0x4c9629f00640a10000c1f0e00c183101a1f88e5c9b30580000000216
  | 5, 7 => 0x5a0c5ad96d5c2b9525aab4a6001f1720dc33ee40008eb630086e4c27
  | 5, 8 => 0x281878027b5573804d4000ab80000c28868c08490001a5486e620
  | 5, 9 => 0xa898ca53290f38a749103506024e066104e0e02880001019d0111c48
  | 5, 10 => 0x2d0e60080
  | 6, 0 => 0x7e00018ac5aa962c602009000e003058b1a735aa9690021002a78a96
  | 6, 1 => 0xad54b1a328cf16ae580160154b000ee40182c00c18086019c7320e0b
  | 6, 2 => 0x3962b502c1c0562c6a4577f58ac83968048385ac9c85600482a72800
  | 6, 3 => 0x122442080cb16348cb1a2a00b160002c182a0245aab20c39b260b18
  | 6, 4 => 0x3c58000006ad16ad58b1a3a580582c54b0090700002d5eb160158d55
  | 6, 5 => 0x38fcb00ab20ed69070ad016681950158ac8af64ad500602033b68ca3
  | 6, 6 => 0xaa58e580122e1ca140b160068e15345a816af6c0163202aa32c78059
  | 6, 7 => 0x9000b1c9058c1c0060b1d3058c552a5a44290703950154e3f3568059
  | 6, 8 => 0x166519e2d20e19
  | 7, 0 => 0x2c60c183060b180058c003060c182c00c18
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 57 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 57 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_256 : ∀ i, 256 ≤ i → i < 264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 264 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256)))))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 156 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 156 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 17 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 17 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_62
def pairsG : List (Nat × Nat) := [(16, 0), (18, 2), (20, 4), (22, 6), (24, 8), (40, 8), (28, 12), (44, 12), (16, 48), (18, 26), (18, 50), (20, 52), (22, 30), (22, 54), (24, 26), (28, 30), (28, 60), (40, 32), (44, 36), (40, 42), (44, 46), (44, 60), (56, 48), (56, 58), (56, 60)]
def r1sG : List Nat := [16, 18, 20, 22, 24, 40, 28, 44, 16, 18, 18, 20, 22, 22, 24, 28, 28, 40, 44, 40, 44, 44, 56, 56, 56]
def r2sG : List Nat := [0, 2, 4, 6, 8, 8, 12, 12, 48, 26, 50, 52, 30, 54, 26, 30, 60, 32, 36, 42, 46, 60, 48, 58, 60]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 13
  | 5 => 107
  | 6 => 93
  | 7 => 12
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb7da6a8caf99cc3d8ac4a4db7aabe3b8678760834d5253443b61d2212dd8b08a26a14a4d19ad6d730fc43a4203a465a801e22bdf
  | 5, 0 => 0x8819da5c83de700e7f038b467dcc09d67bf5eb777b5fe0e67a7553d579ad9a0a77a8317f7639e98775aec86174eb6ee6747417fc730c6d81723474fc7214008e702ae5046e5164f06d075d316c0913836bc6ad086a03aaf86793c1286616f5f16567e6fa62865e7d59fb320d510fd8a650683d5d489c8e6a48786aaf482203a647eb066e42756322409a6f383f6de0e93eb9a5c63dec26693b845ada3a467fe738643a2337e0ff34353bd0403403f65931cca9f430479fe22d2a22902a9271a72a1beedf2755477b265f6fd2212ffa8e1fdcef2918fcc3c615aac36c159e65bf159724e012fb23570fcb7ece0a97b53a055415d3040aca5701e2c419004ab143
  | 5, 1 => 0xfd2661ecfc5da3f2fbb09223f49abda9f491f4fff100c5c7effdea40ef936734ee6ac9b7edaef4bfec8fd5cde3ee55c3e1eee0ade1306140e0ce9debdd06382edbc13b40d60b7d9ed530cd1bd1d6a341d1bf54c2cf3d8deccce51653ca7fe923c7eddfbdc00db739be71d29bbcdb629cbcd8dd62b698f9e0b4a2ecf4b3ef45cdb0476fefb00030ecaf3456dba8f473599019c3608fb87d928ed942828e6c5945894669ab88ff49d688fb9ec3
  | 6, 0 => 0xb26930b2afb786ceaf9bf0da9f2d73bc9ec082bf9d73c87599f2e1fe93787a54915cd8778efe3bb08acb39db8ac78e468134bbfb7deca0477db42a847d1800dc7b5fe0e67b57183c723d3aa86d4e52e867ee39f267ae6a496787a0be65007d2a62865e7d5e5d17965cb7dc245c4358d95a72549f581a250b528e114551d0cc874eddb08a4e4b6a1e4e0866dc4a5d770a4968b5bc4853ddc145631431439e009f35f97a1831c95a622e5c8bc22d4f1bbe29fd525229e206dc29a42bec29186e5428d6cd9d270fe1ba22dd9ca42078518b1e20ac6f1943b97d1539161d106662df0df60a700d603d620aa3934b0838bf6e07f9df38018fa1c00095fe58005183e9
  | 6, 1 => 0xfeb5ff2afcff0cc4fa9491ecf66b0519f65de482f4d5c5ecf124f1daed2bffb1ebe9d19be5223ad3e36f554fe276f2b0e12916b5df87792adec720cedaa5b390d88a11b3d5cacec8d5a49964cf61b1a7cea83d2cccad6bd0c6330426c3b07b47c2a3927fc28d1a22be66fc16b90b1695b28a5633
  | 7, 0 => 0xd1229a47b88e7d9fb0c2758fa4e5cfaca213004785d3f3cd8159b5297d2307bf616ad6cd4a759e8420b8053b1a3d9d91
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0aaaaaa0000000155540000000155568282828282828280505555500005555aaaaaaaa00000001540154015401540282a80002aaa80004444444444444444
  | 0, 1 => 0xaaaaaaaa0001540154000154015402a802aaa802a800055550000555500a0a00000aaaa0000015401540154015400000002aaaaaaad555000055550000
  | 0, 2 => 0xaa00aa0000000000000155540001555682828282aa82aa85055505555555555aaaaaa00aaaaaa00015555540155555622aa22aa20022005500005555000055
  | 0, 3 => 0xaa00aa00aa0000015401540154015556828282aa828282ad050555550505555a0a0aaaaaaaaaaaa0154015401555556222222aa222222ad555555555005500
  | 0, 4 => 0xaa000000ab4154000141540002a8000002a8000000000000000005555a0aaa0aaa0aaa0ab1155115511551156aaaaaaaaaaa80005555000000000000
  | 0, 5 => 0xaa000000aaaa000141414141555555568282828282aa82ad05050505050555588aa888888aa88895555540000000002aaaaaaa80002aaa8000555500000000
  | 0, 6 => 0xa0a0aaaa00000001555401555554015402a8000002a80005055505050555050a0aaaaaaa0aaaaab41414141555541428002a8028002a800000000000550055
  | 0, 7 => 0xa0a0aaa0a0a0aaa1414155554141414002a802aaaaaaaaa8000005555555555a8aaa8aaa8aaa8ab1155115511111112aaaaa802aaa80005055505550505050
  | 0, 8 => 0xaaaaaaaa00aa00aa01540154000000000002aaaaaaaaaaad5005555550055550000aa000000aa014001400154015402aaa802aaaaa80000000000055555500
  | 0, 9 => 0xaaaaaaaaaa000001555400015555555400000002aaa8000550055005555555500000000aa00aa015555540154015402222222222222aaad055505500000000
  | 0, 10 => 0x2a800000000000005555555555555500aaaaaaaa000000ab55540001540000022222222222aa22a8055005500550000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x62029140400209406402804062c00a4041400f410382804101400d4061400c416005094100838040c0828040608004406080804
  | 5, 0, 0 => 0x400828048a20f8500254188048d12a1407c28050620f0500a0010b0025018804740283107000a5062011b00a0c405006941880414ca982e140165060858012a0c4022a0141880450028326140125
  | 5, 0, 1 => 0x6202ab14a0c12f0a0141825c2c02850028b095062012d00a0c4260029418804b0028310082ab526a928500aa410500a1440216004a83108d10a506942804ea0c4024c01411c00584a8310942a25
  | 5, 0, 2 => 0x542028014a0c40276894003042c020310082ba506e528500a0c4027001418804dc02836c140355062013400aa84020a014c031015128310099805062013200a0c12e005941826200b2882e140305
  | 5, 0, 3 => 0x70428014a0c2a2145941880a89aa88050800950621da214a0c41f0a0141c1041402831015d0a50621c0014a0c105445944020a02028304fc0165062013e00a0c43400294c080a01ea88041403c5
  | 5, 0, 4 => 0x62014800a0d1801459440544284ac7101404651008e0012a84105011544022a004a83048c016510082a212aa84250a015ca00414028338005165269428012a0c402160141c40a021a885c005095
  | 5, 0, 5 => 0x620280a0a20123002567882e14028304dc0165062170014aa8105005967020a026a88981404b5062014200b284170a01418804c40288407c2805062240014a0c4020b2550a00a0052c706202a25
  | 5, 0, 6 => 0x14c4020a01440264004a831009f805067c2802ca097002c2544522e14028310082d15108c00a12a09785002541827c00b2825c2c0095
  | 6, 0, 0 => 0x6082802d0d89aa100828068e0c405002981880414027606082802c25a708041400968e0c4020a018188a408280606d8405002984020a005096000c405442944020a004cb6000c40238014188041403d69e0c4020a0181b610082806
  | 6, 0, 1 => 0x6a84020a0181882e94280610082802c2581930414016606222020a01818804140456a80c4020a018003108c00a5000c402460140020a00b0950620b85002984024a140096300c105005984020a004cd6064c1250a01908804140096
  | 6, 0, 2 => 0xc41f0a01400804b8009510801170a0181ce10082806062010500a1818804b80096062010500c1844c0414009600a84020a01548304140166302010500258188041404b606e44020a018188401400a606201550a018188041510a6
  | 6, 0, 3 => 0x850020a0141880a0051660620105010d818804140126420d0020a018188047001660608b85005980030a00516500604170a0141884a1400a6062012300299083101400a6000c11c00594188041404d6300c4170a01898804140096
  | 6, 0, 4 => 0x62010501198193101400a6060828014598c08045c2806062010500d5908304942806000c4025c015088400828061008b85002580080a0050950680105005981c404140166062011f0a018c03101400a606226020a0181880a005096
  | 6, 0, 5 => 0x19310942806000c4020a8941824a140166108010500259083041401660620105009181ca10082806062028015199083107c2806520c4020a0181880a005356000c9a50a0141820a00b286
  | 7, 0, 0 => 0x64c4020a01800804140095300c4020a018188041400960620105005980030414016506201250a019083100828060620105002981884008280606201170a018003101400a5
  | 8, 0, 0 => 0x310082805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f005070000006b7199fe00a0ff00507ff03c003febe00360a
  | 0, 1 => 0x1fffffff8febc0380a03e3faf00ffaf800fc3c03febfc1ff5f
  | 0, 2 => 0xff00500f802806bf1b835ffdfffffff8f8febc000001c1c050
  | 0, 3 => 0xffe0787ff03c06b71983fb8ec1fffff800fc3c006c15ffc0f0
  | 0, 4 => 0x6fd3f8380a00000001adfe7800fc3fffffffc00000
  | 0, 5 => 0xe0ffaf8d7ff7c6b7f9e35b8cc001f87ff80283fc01403e00a0
  | 0, 6 => 0x1f0050707fd7c007e1e35bfcf1fdff78d7ff7c7f01c0003f0f
  | 0, 7 => 0x1fdc760fee3b003febe01ff5f1adfe7800d82bfffffe35b8cc
  | 0, 8 => 0xff1fd780000007fffffffc0f01f00500d7034383febe01ff5f
  | 0, 9 => 0xffe078707fd7c03febfffffff00e0287ff03c0006c14340080
  | 0, 10 => 0x3800001ffffffff00507070140007e1e003f0f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbf9680784b7fe6b7198de05ffff96806e74bc2c3fe0098f60a
  | 0, 1 => 0xf69006e4003c8dffe0582df090fd00118b43c01a5ffe1ff00
  | 0, 2 => 0xdc800007803fe6bf5f977fffffcfff8178b7fdbdfe01a7d20f
  | 0, 3 => 0xdce9006e74bfe6f719f3fb8ff9ffd7f918b7fd3dec1ffffff0
  | 0, 4 => 0x30007d86f40343a4000000ffbbdee7b7bfc3ffffe01e12d00
  | 0, 5 => 0xd0e9004d7ebfe6b719f35b8ff6c7f857e4b403fe5bfe1e0000
  | 0, 6 => 0x9f940079ffc3c805a0175bdccbfdeffcd7eb327321e000000f
  | 0, 7 => 0x9edc7e4fee3308dfffe06d2ffffffe7b7bfc2bf3fe0177bdcc
  | 0, 8 => 0xff9687918b4003da5ffbfd2ff0c00784c74bc3cffe0000d2f0
  | 0, 9 => 0xffff80787fffc01a401b9d2ff0069787e7ffc131edff772d00
  | 0, 10 => 0x3420001fffff0ff9687f87fc0131ec1e462d00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 86 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 86 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 86 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 86 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 7
  | 5 => 206
  | 6 => 212
  | 7 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfee9bf52aadf25e7a89bef1898b17e7e6d075d31549155ad18fcc3c6
  | 5, 0 => 0x50082d7d4efb8ecc4cc9ac494bcab71148cc6932482da8f1476b00834767325c46987cb2444b92d3439e009f438e711f41b1e7963e446bd63def573e3d64e4133d5cc6ed3d13d74d3b8c9aa93a8fd3423a8166bd38a271dd3756cba03638131835f97a18300ad86e2e8daff32def36912db4e5432d74fd442c23c3b82b2e41812b1834f529b245192712ee73255adc752446d086233f3a981fd076bd1e0b84971cb007a11a3d9d911a0f227717f23f00160bf7e0132b623c13171e1c0f8731a20f066df00ef75dc40d8767bb0d4243070d397a5d0c99170a0af6438e0aa3934b0a3a999b07f9df3804834add03f375cc037d894601e2ab1b01c93a4d01c7960d
  | 5, 1 => 0x9b7599ee9b1169a899dc415999916ade987a5e0a97e7330a94ea7fcf944c8af89255111d923a559c91f9f0a98e5a3aa98e273e0b8cad0b488b8ff5bd88c20e6586a66c888691422485d3f3cd8402e19982c2b74f8134bbfb802e5d237f3292867f0950ca7e7954c17e7082287e5f27937deb6f367c9d6a627b57183c78e8753376b2215a74ee744a74da822e745954d1718e0bff70a974f76f3687ad6d5f90896d5dec496d1ae5d06749edc36726090a66a4935365bfd43862c56240614413c85f7fcbca5d6429ed5b4bc1515aad5be65967d5d558a2f1495815664757cff28e57346178571dee3f5670efb955e42ee455d22f78547f39f65345dd7e51db4543
  | 5, 2 => 0xedfdc299ebe6920ae9f57dcfe8572463e7af8742e661a0a4e471d741e070d86adbada6fbd9aa4bd8d8e0b350d8bd1a1dd8a06880d7c086c1d6aae4c1d58062c0d3eed1d5d3e5b3cecf92e45dcf61b1a7cf1f0ba7cf0d0c3bce5bb87cccf16a5ec9065e3ac88c9b9ec7dbdc39c50593d4c5058547c42a0750c3abbc83c114c47bc0c0bd6bbe350009bd23431abcc94de2bb7c9837b88e7d9fb6f472cdb6ebaa23b4f4fd70b47c01d3b43381eeb3bc4380b2d95b93b1f364beb104573cae9038bcae7e4426ae78cc3bad726f40abf21c02a8f31d29a7b2c4c3a7452e04a735f165a49e0ae8a3610788a1f1117fa01a1a5b9e1af0649d716d4c9cdc64029bb21697
  | 5, 3 => 0xffed275cff61bcaeff18bc97fdd0abd8fcff0cc4fa297dfcf6c18d27f5f6fa6bf4e04c57f468c09ef248a0d5f1bc4c91effcb9a4ef1c0313
  | 6, 0 => 0x4a70dfc0492a593548e9f6c247fdffd546c3f1824453100343d72e9742a4d7b04234885741c788de41add2ab41782dc64082b7d03fbf32953f2ed2b23f087e6b3ea55e613db5c4253d28e4263bba20ad3b4d48c636fc7e4e36c831cd364db46033f562683330c9512fb840662e6c0b082d7228432ceb4cbb2bcc83902bbf7ee427dd5e9b2633abdd256f1b31244abdba226651e72051a90c1dec134319b565d918c456a217b655ee16a63733167ceffa1601994c15437603151f5de614a9d8341355d8d1133c174a10c692c60fcbd32f0f9f7bc20f8731a20f0569e00de22c090cb72c2e0c99170a0b281df30b12039906c62254064671b604ef2b3001dd3755
  | 6, 1 => 0x9a2f63bd984e124b975c945895bc81019560467f944c8af89373b4d791ff33658f166cc68c8082e88c218fa68be7ff488a42ac838a016f898634cdb6860a306b8495cf1582e759e98185187680a3dd057dd10da07cc9c7057b62296b7b35d1fe7b1d87de7881bafb7800731176a859d576a3493a74685c7d726c9bd0725c789070ed212270baa10c6e1a51bd6db4f8616d738d916cd73de56bf221a068cf34176735fba765eb5323655dc8f16304fc6862a5bcad61920126616ad6cd5dce554d5d17c2825d0ee82a5c4c97225afa388458e11518582b078f56b46ade55d22f785520dbb95468780953802aa851db45434d61069f4d54d3a94cdf4d914c849817
  | 6, 2 => 0xe707fc9ee644ef07e57b3f2be3fe4f6be106bd8ae07a6193e02c2911df503134dda7922edc5800a5da3f6721da0b00bbd86d9421d7c1ea25d6cd50bad6177c6fd54d5e5cd23ef8abcfaf19ffc79a7315c66c2e58c66252c8c62e3ea9c5cda1a8c3c15dcbc38f8363c16885b4c12a65c3bea2891abd4a6355bcee4710b9d7929eb9cd01b3b8b799a6b81aee53b6cffbabb6ae9b28b29a675cae1cb33dadf05bd0add811b0ad39bea2ad0c9604ace0a7a0ac1fffb2a9ad1fc7a962e3a7a90a14a1a75076e9a60c09a0a5170262a4e5cfaca2d63845a292d48aa2130047a16944b8a0d445b4a02e17639f91547c9e9f8adb9d54de909d29ebbd9cff68b49b89bde9
  | 6, 3 => 0xfdfd34e7fd4f6edffd38dddbfc761294fafa2682f70f6671f67be79df6065acbf5fbaaeaf424b3c6f4230f86f34d38eef29f1d63f0537d7bed559ffbecbf56b1ec84f775ec570776ead57825e797c824
  | 7, 0 => 0xfd6d7d12f9219bcdf438b0ceef945754e96adfeae8572463d8a06880c872f5e8b9f5ec8ea92b75249e7b792b9c0899405f32b75e4a868108482da8f13ee011902e159a262957f7c71a38d81412ad22850c99170a02274ca801faf53b01e2ab1b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3140e2000004406200000180a201003408520100314c42010024406201000000e101001440a20000324c8201000180a200002100e201002140a20000410c9201002140e201000000610100314c4200003240a200000280e2010000000000000440e200000000610000244c4201000440a20000410c92000021484200003140a20000000000010031406201000180e2000000002102940440e300002400e201
  | 1 => 0x3100e2000021406200003100a20100048c92010032406200003140e201002440e2010004406201003240e2010031406200003100a2000034085200003200e201002100620100344062010021406201003140a20100320c4200003240a201000180e201000280e200000000a101003200a201002140e200003240e200001440e200003440a2010031006201002148420100324c82000032406201001440e201
  | 2 => 0xc810000000c5101000000e100000008510100000c5100000008410100000c910100000c4101000000a10000000c410000000c81010000084100000008510000000c910000048c42000034484201002100a2010032006201002140a201003100e2010034006200001440a2010032484201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40810404080
  | 5, 0 => 0x2e147160a402872a0ca132648491203c708183460b14244070c14203
  | 5, 1 => 0x525d4051a346134688f094e71325488d1210a8089f3c74e1b0068c98
  | 5, 2 => 0xec58073c4ceaf566c2855cb560c3a6c9884c1419c204c58916355aa
  | 5, 3 => 0x18e44b86ed92992eb06b52e14f1d36355b4662429e4634bb23c5c61b
  | 5, 4 => 0xa8ce0958ac40c2c6c6aa203429c46f93107a5c2b878ed63a682c413
  | 5, 5 => 0x443630506e22c48601bb80a8dc1e8488c8c125871070a8f4180155bf
  | 5, 6 => 0x1c0538385a169208b47016385
  | 6, 0 => 0x233291154468d055382cc9f3a6cc1b2c69116464859434c8b232428b
  | 6, 1 => 0xa941554232a7d29a367190b3294e554088b9a2ea0d9ca82d223406d3
  | 6, 2 => 0x32155539c46b4e0a6654a54a858da3426cca02c88b3246b2aa35468b
  | 6, 3 => 0x335550d326552aab54caa1b3aa56322c299555554e552c2cea35282a
  | 6, 4 => 0xa5267111734cd433428d3162ea0b9d54cd4973a7491b529c9ad4c5d4
  | 6, 5 => 0x98468ca1b50ccf9d5aa54555028ba948291a750cce9d3a74d333e599
  | 6, 6 => 0x22145cf1646a4b2216a0b95246cf0b4aa05
  | 7, 0 => 0x1a1468d0a1428d0a1468d0a3468d1a342851a14685
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 2 => checkCutEntry dom_56 roots_56 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 107 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 107 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 93 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 93 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 12 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (18, 2), (19, 3), (20, 4), (21, 5), (37, 5), (22, 6), (24, 8), (40, 8), (25, 9), (41, 9), (28, 12), (44, 12), (29, 13), (45, 13), (16, 48), (17, 49), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 52), (21, 23), (21, 53), (22, 23), (22, 30), (22, 54), (24, 26), (25, 27), (28, 30), (28, 60), (29, 31), (29, 61), (40, 32), (37, 33), (41, 33), (37, 36), (44, 36), (37, 39), (37, 53), (40, 42), (41, 43), (44, 46), (44, 60), (45, 47), (45, 61), (56, 48), (57, 49), (56, 58), (56, 60), (57, 59), (57, 61)]
def r1sG : List Nat := [16, 17, 18, 19, 20, 21, 37, 22, 24, 40, 25, 41, 28, 44, 29, 45, 16, 17, 18, 18, 19, 19, 19, 20, 21, 21, 22, 22, 22, 24, 25, 28, 28, 29, 29, 40, 37, 41, 37, 44, 37, 37, 40, 41, 44, 44, 45, 45, 56, 57, 56, 56, 57, 57]
def r2sG : List Nat := [0, 1, 2, 3, 4, 5, 5, 6, 8, 8, 9, 9, 12, 12, 13, 13, 48, 49, 26, 50, 23, 27, 51, 52, 23, 53, 23, 30, 54, 26, 27, 30, 60, 31, 61, 32, 33, 33, 36, 36, 39, 53, 42, 43, 46, 60, 47, 61, 48, 49, 58, 60, 59, 61]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 5
  | 5 => 76
  | 6 => 471
  | 7 => 598
  | 8 => 160
  | 9 => 14
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc7c9ce08a86820f7a79681596b6718854b33cbd6
  | 5, 0 => 0xd0915d68ca55fee6c7d6d468c457eadfbf64bc4bb6fbcd95b691fd1cb682c8fbb61d622cb32117b7b1419bd2abf0a13ba653c067a2d93a6fa2555c249d88f9099a7a38979a75621198aec82494a70303910e4f23907377388f4176b6863e52c9843602018025f5f0784ee10f75496ec971e7ee006d45ea35601144ce5fc0ce9d5f4d51f15e73d2f05db751f8529bce4a4f3c9c564c0ee6e4424e4d02416625133f820a253f6036833a773821397a48dd38444d803715b75832dec133320419392bcfef9629db9d46290ae5f6269b1c9f23cd90f022399be01d313ea81ce11dce1bc771ce1b2a862318ae538115f2eb8d0e379b09085356be07679d3e02f56042
  | 5, 1 => 0xfcadd11ff9ebae8ceb2208eae90029bae8c373b1e098b784e04c0412d7b91cb9d7408badd6b615aad4a1255bd46aa559
  | 6, 0 => 0x270f8bfb2700c670269b1c9f269432d5252824d7242caa252329397622a072dd20f61e7220d25007203ad3dd1fe030491f26a21d1f149ae31e3308ee1e29e8be1df5385d1d61e6c51d31115a1cb0931f1bf972c21b1cec691a4c461a1a2c019b1a24a56119af0e961960b92f17b8a2fa177170ee173f9e601621c5b1155ef4e61531dd0311d05c3a10deba9210abeaa90f4aea010f1406880f00f3070ec8d6290e80af7f0e5939580d7d39c90d397a6a0d2893920d12673a0d080e850cde84390c0125e709e0a4cb0950fac808d7f62e086c89f60661e8aa061ec7a906071a8105250efe04825829039668b102756260026d262e0207ae4701edde5b01925d2d
  | 6, 1 => 0x440c8de643a9de784280768f4226a3c44025bfa43f6a061b3f082ffe3f07e2423ec522fb3e28850c3df523613d2ef5833d1e19783c8fb2173c5f23683c07c4dd3bfa62d83b353bd23ae997e83abc37383a231f3039b9bf3139908d3c397ceba43976cf78395059b638fa1f9637d4b60c3669ece0362b507835d031f535b0074a34de24d234530a6733f96f9f3394934933118a283305e56532dec13332cfa2bb32a7e02c3269397c321c70203100301130c1584730c099ff2eb288b42eafce2b2e9ea1332e7bc3da2d4470672cba7b832c7d44c72bedc5d12bc7924a2b7245f72b5107eb2b2cbe0a2ab6b8542ab3b9702a6152ea294cfc672876eafe27a8028a
  | 6, 2 => 0x68cd29da679556a4674a36946724a5556503aa6f64e734e964cd300f63a5c719632253ba61fa12926059dc2c5ecdc7605df760905d6aa6845d50c8ba5cf85b635cf44f3f5c883c3b5b398fb35b0d0a855ab9c57e58f49557586c094157e4393a56b9e8145675a55d5667fad955f2840455abc09d54d3bb8c541f3fb3530985f1524a3fd45210f22150753f2f4f07136f4f02fe524ec582bf4eb663804e4c7e254e1962424d16d15d4d129d864ce0ccc54cc9953f4caf33c84bf078294bcfdc944ba592a64b6d68194b17112a4aea10284adfb77349cd886b4968147648b27bdd46f8474e466c64b645701e224550fb14454de987452ce86c44f588b244399198
  | 6, 3 => 0x8aa13e2d8a94ba6d8a54ac0e895e8a4989436abb891c696588f3ba5b8874d7d5885c0db5868db2d4868a24cb8614d3b1860824c7856b869a85331d8c84cc24e88459466c80a2987a804b562f7ffe4cb27fd1d9337f61aec37f30a7b17eb38e817d8764d97ceed3297b7764bd7b198e4f7a5afbe27a3f60df7a30356e79ab2add798014677899e21b7894dab57856e04a7742bc6c76dde01676d623a875a15fbf7576a0f87454374d745170c37328125d7296b2bd70dec194706b4939703bd3726fb620936e77356e6e52d0206cb379da6cb1dd1c6c8a31a26c536cc86c3c95036b6dffbf6a8eb17069d4070c69aae4c86956ab136951f911692b3d9a68db143a
  | 6, 4 => 0xa9b43fcca93c03f6a87b2ca8a862a2a6a7cf13d7a72e5401a67ea5d8a5d92faaa5d30423a5ad3551a56998a9a40c4f3fa409ce84a3b3d99ea3934aa5a39323d3a33f50289f8e79029f62f4729f1957759ea6c2f29e3ecb1f9e31851a9e2dbe589e2956589cf611eb9c4fd9839bcdb1869b9687a79b5bad72992260f1988a2cf9979a14f19742aad096a2fe0396977dc29664a6cc965c0ac595c493ed95a39f05952a9a6b94c5339c949feb74946ab37994517a4293f7343d9383698b92a4c2c1910e4f2390d7472d9095b37490532d8e8f96905d8f6619c08f4176b68e8da95f8e5857dc8e1858458d0bf7148d07ff868c1aebb88ba553578ab875b38ab6d77c
  | 6, 5 => 0xcbf00133cadfa874ca10854ec9c9da5ac92a1fe2c88f046ac82c54fcc7b343dec74d6610c703f850c66799a4c5c64195c560dac6c52ea639c4bfe732c3ebe547c2af401ec1c47722c0d8db6cc04d1be4bf7f5b24bf3fa84bbef3d582bee795f6bd680478bac67c17ba6b6444b94f0dabb87b8a1eb82a02e1b81709cdb6e6a108b660ee29b63d8776b62e8938b60291c1b5b90ca3b5a0a8acb5431083b5400809b4fbba43b385203fb3563d44b348f6cbb31276c9b217c285b1e7765cb1b20d4db1a27f24b16f1d94b04a08ceb0022b93af81c9c5af392ed8ae836ee1ae782a22ae42f227adcf72ebadaf8763acfb9e3aac9d84bfac55ed53aa8b22c8aa143df1
  | 6, 6 => 0xefcca3c7efb9f81fef89b63bef84ff26ef46c682ee4c464cecdf6c79ec8fa040eb62be9ceb4cd050ea752dadea6b29bee9d4e147e9be52c9e8c373b1e8b07255e80808dae74c990fe6b6a718e60f6eaee561f2e8e5519088e4dc52b0e458c67ce2a57a7be21a037fe1f00fbfe1ce3c1de18b828ce176c5c3e04b61d6de655a7bddd36cd2dcd3e320dcab9d82dc749d2cdb55a28fdb39a564dae60b48da605869d805c5b7d661d5e7d62597cbd6033008d5ace93ed5267e0ed433b3b3d37e4266d3443281d3225edfd28f83bcd2779462d1cedd2bd19947e1d1734113d1690403d14c0bc3cf61d17ccde13e3dcdcc0f4ecdb78403cdb3aa0ccd76ef61cc0050b3
  | 6, 7 => 0xff240698ff12b75efed4d077fd96c546fd1ba3bcfbe3fa4cfba37f6cf9b47882f9048a5af7560a7bf6cf9734f5d8855ef5a6ea16f5851674f4be49f6f4a56b82f45a54f9f378519af33e5878f2a58c20f273dbbff13453a0f05fc5cd
  | 7, 0 => 0x19d6e25419af0e961882c7a118385eac181b6ec817f82b261783d36c17803e9d16b0e2381682538b15c56983159e41e514d321e81345c7c51231c29f11e230481194d57e117fb2ac115c587810873aff0fb172a50faf4a350f686b6f0f47b66e0f00f3070dbb79ef0daeef0b0d7454fe0c7d955a0c2d1daa0b1419d90b05ba070a2e15390a1a176708cb9ce10883b66b08580a2a08485be9082d6e1307983db6073325e006e09bbe06afd4fc0667cff0065b88aa064fd3fa061ec7a906130fce05ab6a7705a897e0055e89bc0519782504715e160405c08203c0174b0371beab02d47b9502c7e1c60263fddc0207ae4701ef602201925d2d00e7cb57003a9293
  | 7, 1 => 0x36fce17a36dc39d836a7407f3644059335d7ab6f351d76cd3502d30834cc9727339a4d6d33949349337b8cfc337098c0333fecef31f3ad7631ac12b4318e383a314266ab3125f5d1309c69a1308a8d7e307c57412f355fec2f1d109f2ed3c6c02df7aa6c2d4ca52a2bc312f32bba6ef62b6d142c2b3290202a5f79ad2a5af2ea29f5b39e29c07ba329bee29a298788e3297400f8294cfc67293c0fd528ba8bb02885da4d282e0aca27c2cd8b27872db9268316fa25fd7cc625eb7b9e2591c76d239a6cb121c541c6200922751f7674491ec8cee61ebc945e1e85d81f1de93ccb1dca328c1dc428191c0377111bff77b61bfdbca71be4486a1aa234481a0a201f
  | 7, 2 => 0x4f0a1a614e42b01a4e089b954df51dde4d4c66a74d194e6b4cfaa1904c87034d4c3ee3be4c36b62c4b5a26174b59ae8c4a9c663a4a04c69849ffafd24910e1cf48acad094831b49d47d30f0a476d8aaf475adaba46f8474e467e11b7465d31f04605170145a4de7d45701e224566f0534524009a4433319843a9de7842f9159c4251eb8440a1669c409f8ab4400269673f6a061b3e94301c3e6756903e098a5f3d1f58a03d1b444e3cd854953c7bdb083c0909523ba7c4753b6f5c593b300dab3a9480853a5731083a50af3439f7320a39e3091d39e16123395f96ae393a51e6391f6c3e3872f2083808c0eb379c66c7376d9978374a03d6371be0213705812c
  | 7, 3 => 0x67d5fceb67cd5c8c6724a5556723c50066531f0b662141df655c4e5a64747c226453730a634d03af6309723662eb781a62626a1b6241b5f761eea8e661ac3cee6172159f61546abb609ba3ab6074b7bb6073fd7f603fd012601407686001d5a75fad5a475f2e62145f165cf25f04a3105ee0352e5e2b0c335dfc82eb5d8ff6bf5d090c085cc5a5c95a94f74e5a79a54a5a06035559c808ea58eb419658d806de58ab8d10573cac2556feb1ba56f76e8856d73f1f563813515593c31055784b9c54cd26635498b4a9549473ae53aba0db53878570532862f0528cf084524b30b652084b2c51df5f6350d632f7505894e74fe884164fbcef414fb9d9364fb13d2f
  | 7, 4 => 0x86412037862158b0856958398481011a841371a88315c73282b0af5c81522e2a8147aab080e3c6c680c5100980a2987a8080ab1d800315897fca39d47f8349fe7f348d087f1dbf9e7eed37017ed849657eb20dc27e4dc8b57de629e77dc7732a7d64f10a7cf70da37bd9c1ce7b477b657afe1bfa7af7aaf37a451b0379fd2fbd79faa64479c81d307941415e789e7b0c789571ab7825d006768b9554768b794d76883f0f7503dc3574dd2a1a746c655d70827fab707fa669704a6590703bd3726fc2e55f6fb620936f7f189d6f508a4a6eec8df16e9007ec6d72199c6d1b550a6cee292f6c41a47e6c3bd3fd6bad69396b9d21576b073fb76ac44ffe6abaf32d
  | 7, 5 => 0x9de779bb9dd97e959dd249f19d4e037f9ca830b29c6540f99c0841379bd8f2ff9b9703f59aa42b999a9d4eb7996dd3cc9937be1a9903f6369903467598f5fe4c98bf09c9987b9e3b987145869830983f97c386259790dd149781008d95decefc95c9cf9695c3b19894d65aa894cf9b76941f7fc4941f45fe93eae1f393d933dd93d56e6b93c41c0193593a8c934ff48a93119f509268e819922628d291fe0eb490cf530f9059debd9039535c9016ef048f909c258f577a9f8f4ddcde8ec351418dc02d048ccad26d8c5758d38c2f1b5c8baa2aad8b55b5f88b37c86b8afdbec38addff2e8ac8737d8a22a43e89d7460b88fcb91a88320b9e874a584a870a7416
  | 7, 6 => 0xb45948fdb4165944b34d471eb320141eb2db8523b2d6c33fb299699db278c2fcb23f27e3b18896bbb1591675b137552cb12f0b66b1200722b116c9cbb0458977af81c9c5aedd696ead7136f2ad5c62cbad3be70cacfdeca1ac890fadac7c9dc6ac77a4c0ac2a5629ac0816faabf9e0bdab49c28aaab955c8a9c2e99ca988d27da9851227a8cb1dc6a8806b5aa76b4f4da6ea9da8a6b0199ca699bdbfa686236aa54714f0a4f18a74a4c25faea46e1305a408ac36a405524fa3d677a9a3a3d1d9a333f748a2785d63a24ca910a22d73c5a0ba2447a0b0d0eba06c4892a0195ee5a006866a9fd92c0e9fbed9729fa3366c9f67cab99ea6c2f29e36b0469e2dbe58
  | 7, 7 => 0xd4721ed3d4138bfad32f5de1d3022669d1e29601d14d5d90d130e37ad0b92cb0cfdc2510cfd785f5cf07973dce870f6dce3187abcdee97f2cd2585cccd197cd1cc6ccc53cc29dc9acb3a78bdcaea07e8caac0d7dca33ecfcc9c03996c9231250c8902702c87cb2b7c6af14d6c677c7a3c66799a4c65d40efc48380a3c3583e79c2c898d9c1438dfbc1078c9fc0a7fd53c093eeb0bfeb3779bfc70d9dbfb7b101bfb71b14bfb0bb14bf1f539ebec7ac4fbeab9042bda2ea98bc7f2c27bc12f413bbee5835bbd0045abb806acdbb7bb490bb151e4fb9e4e00cb9b16abcb985498cb96cd53bb9238bb6b87f7c90b78692ceb6ad9727b66db2f5b6394828b5a0a8ac
  | 7, 8 => 0xf41c0488f3e6b4a2f378519af2f55546f2091ed0f205c88bf1de31ecf1338859f0c2cbe2f0ba83bfef57e57aef30bf63ecc5cb2aec87d0bfebafdff5eae36aa4ea4e9f6fe985868ae807bb1ee7d0f644e77177a8e76dee9ee76c92fde6711f6ae5e1b3ece542f83be4c24696e4a90531e4844c2be458c67ce398d376e2d452cfe287ab1be283c095e114f79ee064be65e0500651dffb111edf4f26fbdf4a676edf235095de91cd35ddde2f58dd5c2e0fdbff3966dbace4cedb43c94ddb11c6ffda803c01da4b50dcd8d2b3a3d87bd487d809fbf4d7dd9946d7db0a89d7c698f7d7154d41d6b7192fd696b2b7d558a97bd55880b5d51d6919d4f171c4d4d1f75f
  | 7, 9 => 0xff7a2177fea4321afe30dc64fdd01b87fc9d09cdfc09b835fb9c1d90fb7bd62efa5d4e62fa3117fdf9c4bdd9f874971ff82e5cddf7fe31eaf75095bbf73443f7f7153a95f6fb34a4f6f4507cf6a2564ef57a86fef545a6ac
  | 8, 0 => 0x58bcfd2355fdc57d5514da2a53f95e0353e9ff7852143c335111b38450d632f74cae6cf64b550f7149af1127496c216e4937a4af48a30f4844aae8624433319841e4c453409f8ab43dd633843cc117773c05e1c63a9cdd1a3a2919be3889bf72387f886f352ef43834bd92e33069bd2d2e590e9f2c9d909e28a5bcb427928aca26c74c0625029ba324ba3ed62085ba6f1eb180c41d291e511c1a73291b96e8611ae55435196939d2194eea6e186b8f5c180f157b161ad833147387c8131d3b5412b5374511b6e00f108a262d1053e4240f52f7e70ecd7e060e9187990d7b98300d2e3d660a9f6c03093db68006d33f7406940e5505a02dba02c7e1c6009cec3f
  | 8, 1 => 0xbe769f18bc41653bbae78f97b9046fc8b7f96484b7254df1b55eea9fb3864a67b319f043b1838f47ad7136f2acd99b96a737f872a6ea9da8a5dd0329a505125fa38fee89a304b735a0c6aa129f574e1a9dd97e959d717a869cf9c3bc9cee05e09b0132a199661cd89660873495b97c5095546bd092e1305c91ffdd0791505196911bcb6190c13cd38d8425078d29a2818513d73f84013fe781e5596c816c4ed88128f3f37b9abeb87ab727867a98c065752fd4817278be206fef2b266d16df326bee9c076be3cd786aae48df6a75398c690b8184684ad96a63e033f763ce023660f5b64260c081b76091d258603fd0126001d5a75bcd8fcd5a0f56b1595bb8d4
  | 8, 2 => 0xfffdfc59fe96364ffc4e4806fabb6945fab21684f8437cc5f6b00b97f6a010b9f5b49804f3c7c4c5f28c5bebf071128bf05ab396eace13c6e50fa160e34ae608dfcb65f5dcef9f1bd5f72ec6d5be2d13d35f5289cdc8ba32cb5da1a9cb3762b2ca5896e9c6457565c634e73dc5825014c33bcbb0c182a07dc088584abfb0bb14
  | 9, 0 => 0xf61649e1ee12c54de5f2c308d43a869fc02871debc1d1430b40748eeb03b1c5fa423463077cbd182608d2adc46d9577119570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0a0f0a0f0a0f0f0a0a0a0a0f0f0ffff00000000fffff0f0a0a0a0a0a0a0ff00ff00ff00ff00f0a0f0a0f0a0f0a0cccccccccccccccc0000ffffffff0000
  | 0, 1 => 0xffffffaaff00ff00ff000000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaffffffff00000000ffff0055ffff0000ffffffaa00000000ffff0000ffff0000
  | 0, 2 => 0xf0f00000ffff000000000000ffffffffffffffffffff00000000ffffffffffff00ff00ff00ff00ffffaa0055ffaa0055fff0fff0fff0fff0f0a0f0a0ffaaffaa
  | 0, 3 => 0xffff000000000000f0f0f0f0f0f0ffffff00ff00ff00fffff0a0f0a0f0a0f0f0ccddccccccddccccf0f0f0a0a0a0a0a00000ffff0000ffffffaaffaaffaaffaa
  | 0, 4 => 0xf0f0a0a0f0a0a0a00055ffaa0055ffaaffaa0000ffff0000ccddccddccddccddffffaaaaaaaaffffccccccccccccfffff0a0f0a0f0a0fffff0f0f0f0f0f00000
  | 0, 5 => 0xf0a0ffaaf0a0ffaa0f0f0f0f0f0f0f0ff0a0f0a0f0a0ffaaffffaaaaaaaaaaaaf0f0f0f0f0a0f0a0ffffffff0000ffff0000ffff00000000ccccccddccccccdd
  | 0, 6 => 0xccddccddccccccccffff0000ffffffff00000000ffff000000550055ffaaffaa000000000000ffffffffffaaffff0000aaaaaaaaaaaaffffccddccddcc88cc88
  | 0, 7 => 0xffffffaaffaaffaa0f0f0f0f0f0f0000ffaa0000ffaa0000f0f0f0a0f0f0f0a000000055ffffffffffffffff00000055ffaaffaa00550055ccccccccccddccdd
  | 0, 8 => 0xf0f00000fffff0f5f0f5f0f0f0f000550055005500550000005500000055ffffff0000000000ffffaaaaffaaaaaaccccccccccccccff0f0f0f0f0f0a0f0a
  | 0, 9 => 0xaaafaaafaaafaaaf0055005000550050ffaaffaaffaafffff0a0f0a0f0f0f0f00000555555555555ff00ff00ff00f000f0f5f0f5f0f5f0f5ffffffffffaaffaa
  | 0, 10 => 0xffaaffaaffffffffaaaaafafafafafaf0f0f0f0f0f0f0f000000005500550055fffffffa00000000000f000f000f000f00000000fffffff0ffffff00ffffff00
  | 0, 11 => 0xf0a0f0a0f0a0f0aff00ff00ff55ff55f0f0fffff0f0ffffffaaffafffaaffafffaaf0a0ffaaf0a0ffaaffaaffaa0000ffaaffaa00000000ffffffffffaa0000
  | 0, 12 => 0xffaaffaaffafffaf0055005500000000f0f0f0f0f0f5f0f5ffffffff00550055f0f0f0f5f0f0f0f5ffffffaaffffffaa005500550055fffffff0fff0fff00000
  | 0, 13 => 0xfffffffffaaafaaaaaaafaaaa00000000ffaaffaaffffffffffffffaaffaaffffffaaffff0055ffff0055fffffff00000ffff0000ffff0055ffff0055
  | 0, 14 => 0xf0f0f0f0ffffffffffff005500550055f0f0f5f5f5f5f5f50055000000550000ff55ff00ff55ff00fffffff000000000fffff0f000000000afafafafafafaaaa
  | 0, 15 => 0xf0f0f0a0f0f0f0a005500550f5f0f5ff0f5f0f0f0f5f0f0ffffffffff00ff00aaaaaaaaafafafafffffff00ff00ff00fffffff0ffff0000ffff000fffff0000
  | 1, 0 => 0x555500555555cccdcccdcccdcccdf0f0f0f0f0f0f000cccfcccfcccfcccffffaaaaaaaaaaaaaaaafaaafaaaaaaaa0055005500500050ff55ff55ff00ff00
  | 1, 1 => 0xaaaaaaaaaaafaaafffaaffaaf0a0f0a00f0fffff0000ffff0000000000550055f0a0f0f0f0a0f0f0ff00ff00ff00ff0fffffffaaaaaaaaaa00ff00ff00ff0000
  | 1, 2 => 0xf0a0f0a0f0a0000000000000fff0fff0aaaaafafaaaaafaffff0fff00000000000550055fffffffff0f0f0f0f0f0f0ffcccfcccccccfccccffff0000ffaa0000
  | 1, 3 => 0xcccccccccccfcccfcccfcccfccccccccaaaaaaafaaaaaaafffff0f0fffff0000aaaaaaaaafafaaaafff0aaa0aaa0aaa0cccccccccccccfcfcccccccfcccccccf
  | 1, 4 => 0xff00ff00ff00f00f0f0a0a0a0a0a0affff0000ff000000fffffff0fffffff0fff00000fff000000000ffaa0000ffaa005500550055000000550f5f00550f5f
  | 1, 5 => 0xff00ff55ff55ff55ffaaffaaffaaf0a0aaaaaaaaaaaaaaffaaaaaaaaaaaaafaf0000005555555555aaaaafafaaaaaaaaffaa0000000000000000ffaaffaaffaa
  | 1, 6 => 0xfffffffff0f0f0f0fffff0f0fffff0f0fffff0f0f0f0f0f0fffffffffff0fff00000fff00000fff0ffffffff0000000fffaaf0a0f0a0f0a0ff00ff55ff00ff55
  | 1, 7 => 0xff0000ffff0000ff00fff0fff0ffffffff000000000f0f0000fff0fffffff0fffffffffffffffff0f0ff00ff00fffffffffffffafafafafafa
  | 1, 8 => 0xff00ff00ffffff00fffffff0f0f0f0f0000000000f0f0f0fff000000ffff0000fffa0000fffa000000000f0f00000000ffff0000ffff0f0fff00ffffff00ff00
  | 1, 9 => 0xffffffffffffff00ff00ffffff00fffffffffffffffafffafffff0f0ffffffff0000ffff0000f0f0fffffffffffffff000000f0f00000f0f0000000000ff00ff
  | 1, 10 => 0xffffff00fff0ff00fffffffff0f0fffff0f0f0f0fffff0f000000000000f000ff0f0ffff00000000000f000fffffffffffff0000f0f00000000000ff000000ff
  | 1, 11 => 0xfff0000000000000fffff0f0fff0f0f0fffff0f0ff00f000fffaf0f0fffaf0f0f0f0f0fff0f0f0fffffffffffff000000000ffff0f0fffff000000ff00000000
  | 1, 12 => 0xff00ff00ff00000000ffffff0000000000fffff0f0fffafffaf0f0f0f0ffffff00ffffffffffff000fffff000fffffffffff00ffff000f0000000f0000
  | 1, 13 => 0xff00ff00ff0fff0ffffafffafffafffa0000000000ff0000f0f0fffff0f0f0f0f0f0ffffffffffff00000f0f0f0f0f0f0000000f0000000f000fffff000fffff
  | 1, 14 => 0xfffffffffffffffffafffffffaf0f0f0f0f0fff0ff0000000000000f0ffffffff0fff0fff0000f000f0000000000000f0fffffffffff00ffff00000000
  | 1, 15 => 0xffffffff000f000f0005000500050005ffffff00f0f0f000ff00ffffffffffff0000ffff00ffffffffffffff000000fffffffff0ff00ff00fffafffa00000000
  | 2, 0 => 0xffff0000ffff00ffffffffff00000f0fffff0000fff00000ff00ff0fff00ff0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x280c080140280c0c0140280c0401401810020040180802004
  | 5, 0, 0 => 0x280c3c01062860060d00801416080e87002a0801810021650582006020da82c061a00865422180b8042ca15018100214502834020c09a82c100e02005416120183402a0b04044200150400c040107a8141c0d008314160a0180802a090400c0e015
  | 5, 0, 1 => 0x1500c040114a8543e0e02005416080180850a0b0189c021950580c1a0113282c4a0301005416030109032a230280c1a0150f8741a220628143a0d00831416030380432a0b0400c4201501880020c0028543e03038054060d0083000a0b0407404015
  | 5, 0, 2 => 0x5820062d00a820221000859416110c05c02a0501880020c504820060200a82006270085940a030680418a050c00c1a0151600c1a0100282006021205941003038042ca0b02004261950a87c080109a80c08010c859410030d0042ca090400c56015
  | 5, 0, 3 => 0x1280c04010b282c10031589146c03010046aa0501834440c506804181300282c100301089410030680468a1f01808023351907c060200a820080109859412080181002a0e06804180050280c1a0118a82c1003068c141608088bc02a03008305c005
  | 5, 0, 4 => 0xa80c04010a28140601060b9410030100476a0b088bc021950580c08010ca8b00a0306805474080180802a090180802195040e4060d00a87c0604008cd416080180870a0b0400c04375
  | 6, 0, 0 => 0x58200646009158163d0183402446058200622060b983e03008305c3362182006200083181642018340219605820061e008318160801834820c60400c1a0118859816080c00c024060a8b03e0310005816080c00c1a1b6058fc1003010058160801804183e6058207a031e0058162c0183402196
  | 6, 0, 1 => 0x58b006040086582a2c0f80c080160580c1a010c92d816080c0741a0160400c1a01278598160801834024e6058fc100306805816082680c1a0160a87c3003008b98101801930021660a87c060d0092d8104a0680418166058201a011884d81603248048a1962402c0602008658060d008308e166
  | 6, 0, 2 => 0xa82c3e030100581603010048a19605820061e008c58160801834025462982030030680582a0b0180802196040601a012905986c03008305c35601834020c0a001816080e834020c6058202249009158160807034440c60400c1a010614583e0e06804183360594010030d005812080c00c78016
  | 6, 0, 3 => 0x596c060d00865816082d00c040160002006040085942a1f018340245624020b203158058b00b0400c040160400c1a22060598163f0400c0801605860060d12065810570180802166058b01003038058160801834025660c00c04010c859816080e880020c60582006010615587e090400c1a016
  | 6, 0, 4 => 0x2c10040084d4161801804be19605820221806891816080c1781a0160582022182e8058020c1704c3216605820060d0800582a080f80c040160a87c1c2000831816080688818136058604a030680583e0d0083026336059081003008b98160e068041819605820b80306805816080180802296
  | 6, 0, 5 => 0x582006011712d816083380c1a016058b0100e06805816082d00c1a01632020060d00999830030685c021660000c1a0106001416080c00cca0163202c100306891816080c00cc601605988223d06805816080183402616058203a0d008c58160801808023560583840010606581608300601a016
  | 6, 0, 6 => 0xa82c7a03010058160801878440c60415c060d009b583e030f0041833601880020c0c859816620400c560163602c100301005816321e80c1a01605820b203158058166b018080219605820b403100058166201834026a63480c1a0106059816680400c0401605820060d1b91582a2c0183402146
  | 6, 0, 7 => 0x58342e010604d816080c00c920160400c1a01061bd816200083026196058200649121158580801834021660287c060d008318101f07080020c60a87c40010604d82a0b0f80c0801615060060d008a5816420400c4e01605820060d009b98540801834440c6058203003068a186c0d0083026356
  | 6, 0, 8 => 0xa8203e03020058162c0400cea016058200602009d181003248048a16624020060200859816621e80c022e60a87c061e0083181603008307c1961500c1a01060a5816080c1cc1a01639020060d0083182a1f01804183e6388201c0d008318160801804e03e6058203003120b9884080183402166
  | 6, 0, 9 => 0xa8fc3e03068058f21f01834020c6058200602121158160801810021960a80c020c17051816080e834440c60400c1a012585983e1d0680418336059e0060d008318160808860ee0160000c04010c85941618018f0021960580c3c01060658900b0400c1a246059d81003068058060d008c432166
  | 6, 0, 10 => 0x584406170083186c0801808021660400c0401228598162c04010021360582006750092d82a08018080216605820060d009f981608019f402456058201a010992d890082c80c040163e02c1003138058160306804f6196058fc060d00865816080180802666059e8100302005858080181002166
  | 6, 0, 11 => 0x5828060d009158160801835084f6058210603068058100e068041816605820060d00a098105b018340216605820060d00a058c43d0183402166048203003010058163f040441a016058741a010606581018018344816605821000d0091582a0e0680418146058203003009fd82a1f0e834020c6
  | 6, 0, 12 => 0x48203003068058160801834028760580c04010c8a5816034280418196058200602009b58100e10004181660406006012f8598162c018045c196048207a03068058160801804be45601834440c0c859816080c00c1a86605860062b0086582a1f01a14020c60582006020085182a2c0f80c022e6
  | 6, 0, 13 => 0x4164060d00a318900b0400c780161502c1003010058161f01808021960a8b03e0e0680582a1f2d00c1a01605a2410030d00581608100041888605860068b008658163f0400c0e01605821140d00831816110c1740219605820300d4214982a0d008302614605a24060d00865816080680418886
  | 6, 0, 14 => 0x58203a01060b981608018340231605820060d4883181020008302616605989200306805816080181002166058201c1e0083182218068043216605820060d00a3d81611068048a19605a38060d008658160807004183e601834020c468598165a0183402196310241003010058163f0400c022e6
  | 6, 0, 15 => 0x400c3c01060598101f2d00c1a016058600649008658160801810021460582030032300589008018340293605820063c009158160801a48020c60580c1a010611d81608089681a0160400c020c1f059858030680432166058200620008c582a03068041800605820060d0d915816621e80c78016
  | 6, 1, 0 => 0x241003010054160801808029360a87c1c01060b981608088601a8460400c1a014a8598e408088601a01600014060d0083141608008307c1363d021280d008318162c068042619604240b203068058160306a10181963900c1a010606581603068041800604060063c0085982a2c0f83402136
  | 6, 1, 1 => 0x58201a014a84d82a1f0c00c0401605820221824805816082d00d2e0160c00c022e0c8598163d018080219605820060200911816080c00c1a2260f860060d008cd8641f0c00c1a0160580c022e22865816890400c022e60400cee01062598160e008305c1961f820060d00859816080f00418136
  | 6, 1, 2 => 0x5820060d4f0318160801834029d605a70060d0083187e082c80c1a01605820060d11031816082d00c022e6040741a010605983e03068041833605820060d00a6d816084d00c1a01605820ae03010058160806804f613605820060d4c8318160801835300c60400c1a01060018161f0181002196
  | 6, 1, 3 => 0x24164060d0086582a1f0c00c4001605820060d00a818160801808026a605820060d4f83181018018ac021661b060060d008d5816030100432166059e810030380581668018340274605820062b009158160801880440c60a87c020c1704d81603068908a1960f80c4001060cd816080f80c0e016
  | 6, 1, 4 => 0x1500c020c170a58165901808021960400c1a10008598160808834484561b00c1a01060d583025018340216605860060d0b8058060d009143216644820060d0085981c0d008303216605820060200a89816080183402a16058600620008658c80b0400c040160400d0a010605985808018045c166
  | 6, 1, 5 => 0x4860060d00865816080e878020c60407c06020085989008089641a01605820060d110c58160310004181960400c04010b0d583e03068046233605a9146180680582a1f06804188860400c04010c859816080c00c1a386058203003068dd8162c040045c136059a4060d00831816620180802196
  | 6, 1, 6 => 0x48202218068058101f2c80c040162c020b203068058162c0400c40016218200685008318540b01808021961d02030030680581608268741a0160582030032489181011068048a166058b0100300a998108e0183402166058214a031380581608018345e01604168060d008598160d0083110196
  | 6, 1, 7 => 0x160201a01098598100306a1018166048b01003068058101801834023b605820e60d0091581a1700830261660406006490085981608018905c4560580c1a0118865816080680418a7605820064900915816080180802336058c8100301005800150f80c04015059ac060d00a8982a1f0183402316
  | 6, 1, 8 => 0xf80c1a22060cd80a030680418336059887a030100581003008b88a16604038020c17059810110c1dc021660580c1a012786581608018344874601878020c0c8598164a068041819605821520301005816430400c3401605820300301091890082c80c022e605820060d00aa182a1f25034020c6
  | 6, 1, 9 => 0x582006040092d8160801808028c6059401003020058161806804a41960a860060d00851816080c2001a01605820020c17221812080c00c022e6058d81003010058101f018100216605820060d00aa9816081e80c1a24601834020c0a0cd816080c00cfa016040f40602008598540d0083026296
  | 6, 1, 10 => 0x5814060d00831816080183402ad605820060d00ab18160a0c00c1a016000543e03020054160306888181960e834020c0c85982a0306804181460f80c1a0106001890090400c1a0160a87c060d1103182a0501834020c60400c1a2422859822030b8041816605820060d00aad816080f81002136
  | 6, 1, 11 => 0x582030b006805816085780c1a016310200602008598581f0183402336041640602008598c4091e80c1a01604060060d0083d8f80b0400c0801638820940d008318160801804622e604060062000859816085700c1a0160582410030100582a0310004181460002c060400865416080188002456
  | 6, 1, 12 => 0x58201c0d008c5816080c00c023e6150d8060d0083182a1f088601a0160580c1a01062358101f01834440c604014060d008318100d00831101660a82c100302005816030100432a260400c400106059816085880c1a01605820d603010058120801834024560400c04010b1b5816084800c04016
  | 6, 1, 13 => 0x60d00830523565a02128180680581603068bc021960580cba01062cd816080c00c3c01659020060d008318000b0400c04245
  | 7, 0, 0 => 0x400c020c170642ce0b04060b40306805cf80b16020060d00badc160825034020c70407c060d0083066eb70400cee0106059c16080f860060200b8556c1f01834020c72c02c10180183402e150580c1a0106065c2a0b5280c1a01063800160801804183e605a9010110c03402e00058b0060d00865816080c00c04010cb82d6a080c00c1a017
  | 7, 0, 1 => 0x3e02c84080183402e150407c300306805d74150f80c1a010638203e03008305c167058202218068048ae0b1b00c1a01060d5c2a0b01880020c0cb8200601060b82c3575c80c1a01060642ce0b040611c0306805c16b816020060d00b80000080180802165058d8060d0083032e0b04060060d008a5c000b0400c3c010630541608088601a017
  | 7, 0, 2 => 0x1502c0601060b832e0b5b0b0100306805c16080880cee0106382c101f008305c13705820060d0083178e48058203003008b9c16080c00c1a011ab800160801834027b60002c7e080183402c6405820060d00915c1608008305c130cb854162c0400c1a0170582176030680418eba0580c1a0106065c000b0400c1a014ab054161f01880020c7
  | 7, 0, 3 => 0x5a020060d008302ce00058203a0d0083182a080f80c40010639b016080c00c1a017058200601060b866e0b35860060d00865c00150f80c020c17302c10030680418be71b0203e030680418e032e834020c0c859c6c0801834020c1ab82146030680418167059a010180183402e085e80c1a0106059c2a0801834020c1ab8001618018045c196
  | 7, 0, 4 => 0x5b82c30030680432e0b040607a0301005c16080c00c022e22b82c10c001834020c70a9c410030680418e0b0407c062000831c165d0680418130cb82c10030680418bf705820060d0b80418e15058203003008b9c060d0083028190b382ce2080c00c1a01705a2486080183402e0b0400c400106065c2a0b0c0f4060d00b82c1a010604c32167
  | 7, 0, 5 => 0x2c060d0091432c0005a24100306805816080c00c1a013a39201018018340216704034020c098586ae00058381a010606582ab70f80c1a0106382c10c30c00c1a01705820060d0083184eba38820060d00831c900b0400c1a0122b8201a010604c32167058201c0d0083066e0b60820060d00831c00150f8381a01063000162c0400c022e6
  | 7, 0, 6 => 0x58203003010042ce0b04060060d00b25c16085c834020c6438218e0306804181670a8d8060d008302ce0b0400c920d00915c16080c00c1a2422b8001608018080219605b1810030680418e0b04034020c09b15c160801b101a01063800300306804321661500c1a01060642ce085c80c020c17059c101f0680418130b382c6c0801804182e7
  | 7, 0, 7 => 0x5ad8105b0183402e0b0400c1a8406149d9a0b04060060d00b800160808834024560a82c1003068048ae4804060b20306805c16cc0400c1a0106380016084700c1a01605820060d0083196e0005820b40306805816080c00c1a013338a8160d00830261976502c10030680418e0801834020c0b0cdc000b0407c060200b02c060d0083032b37
  | 7, 0, 8 => 0xa82c100e1000418e0b0400cee0106315c160808a50300d00b82c100d008302633705ad81003068048ae080c00c1a0122859c00150f834020c09b02d6c0807034020c705ad810032e80418e0b043380601060b9c0008088601a010b30541018018340216705844065d0083032eb7058b0100306805c06770680418190b382d28030680418197
  | 7, 0, 9 => 0x582030032e83402e0b0400c020c17341c2a0801834020c0b3b3c160801880020c7000b01003068042ccba058201c0d00831c06770685c020c0b382c1001060b8261670a82c060d0083028e0b31020300301005c16080c164060200ba90100306804181670000c1a17008302ccb604060060d00859c163f16020060d00b8d810180183402167
  | 7, 0, 10 => 0x582006d30680418e0b0400c1a0106349c16080c00c1a010a3800162c04034021360407d28030680418e001500c1a01060a58160801834027b62b800160801835080c60a8200620008302ce1505b44060d00831c00720400c1a0106302cc4081e80c1a01705820b23d0183402e360400c1a0106059c000b04060064900b044060d0083032167
  | 7, 0, 11 => 0x5d02da2030680418e0801b541a0106059c2a0b04080020c09b8001608018045c4560002c100e008305cc0b280219c0d00831c161801834021914b8556a1f01834020c7058200620008302ce0b1b0201a010604dc540801834020c19b82c101801834026d70a820060d0083028eba0400c1a0106059c160801878020c19b82c10030680418d47
  | 7, 0, 12 => 0x5b5c10030680418e0b04044060d42031c2a0b0400c020c1f39c8101101834020c705820060d008312ce0b5d80c1a0106065dac0b0400c1a010638219c0306804181675d02c100d0083026e00058203e03020058160801834020c0a382c10d10c00c1a01705ad4060d0083032e7c042e41a0106059c00080c00c022e0b300016081e80c04016
  | 7, 0, 13 => 0x2c1003068908ac0b5280c1a0106065c16b516020060d00b820060d00831a01670a8a810030680418e150f80c1a0106065db40b0400c1a0106398812080c00c1a0170a82c10030f00418e2a05820300306805c161f0c00c1a010cb854162c0f80c1a01705820060d00831b2e0b0400c1a0106361c2a430400c1a0106382ca003008305c197
  | 7, 0, 14 => 0x5b8203003068042ce0b3c820060d00831c16500400d0a0106382c10110c0340219705821b8180183402e2a05820060d00831c160306804181964382c3e0306804181975b82c1003068048ae0005820060200859816030680418191abadc160807034020c70a9e83e030680418e0b01834020c0caf9c160801b6c1a0106382c101d0680418337
  | 7, 0, 15 => 0x58b010030680432e000400c1a01228598000807034020c0b312016080c00c560170407c060d0083052e0b6000c1a0106065cf80b01804182e0cb85458080f80c1a01705a24a0080183402e0b0407c221806805c004804164060d00b02c1018019dc1a01705b7410030680418e0b3d00c1a0106065c161f01834020c1ab82d6c080183402957
  | 7, 1, 0 => 0x7082c10030680418e0004820300306805816080c00c1a0149b940060d008303216705820061e0680418e0b3d020220d00831c2a0b01804182e0cb82c10030680418e07059e858080183402e0b210214a0306805c2a0b040741a0106382ce203068041819705821be030680418e00059881003010058000b04164060200b02dbc0801834020c7
  | 7, 1, 1 => 0x58203e030680496e0801834020c0b399c16a45180c1a0106380c1a01060642c3370a82c10034280418e0b04060060117065c100306804181672b82c10e40c00c1a01771820060d008302ce0b0c0f4060d00865c109401834020c0b382c1018018340244705b8810030680418e7c05820068500831c2a0b0f80c020c17380016080680418886
  | 7, 1, 2 => 0x3e00c1a01060642ce0b6700c020c17065c160867034020c68382c10030680418e770a82c3e0e0680418e0b160203e0302005d9e150f80c1a01063854101f01804182e70a82d46030680418e083b834020c09859c2a0b07034020c0cb82c1003068049e527058203e18018045ce0b0415c300306805c160306804181965b82c1003008305c297
  | 7, 1, 3 => 0x59e81003008305ce1505820b40306805c160801834020c74b82c30030680432167058200601060b990e0b0400c020c170d5c16b901834020c0cb82c10110c0f41a0176782c060d0083032ecf05a94060d00831c16085280c020c1738001608018340231605820060d00831d0e7228020060d00831c16b601974020c0cbadc1608019dc020c7
  | 7, 1, 4 => 0x5a820060d008302ce3601834020c0b0d5c16080c00c1a01513854101f07034020c75b82c100306804f6eb601834020c0c859c160801bb01a0106399016080c00c1a0171b00c1a01060642ce0005820060d0093d82a1f01834020c0b382c100375834020c705860065d0680432e0b0400c1a01063a9c2a030680418190b382c101801834026a7
  | 7, 1, 5 => 0x400c1a01060a42ce0b283381a0106065c16b60680418130cb9401003008305c167058203e03068048ae0b0407c1c0d00831c2a0b0f834020c09b82030030680432167058202218068042ce0b31060060d00865c16080183402450cb82c30590183402197058201c0d0083032e0b01b4c1a0106065c2a0b0680418130cb82c10bd01834020c7
  | 7, 1, 6 => 0x5bb830030680432e0b04060064900915c900b04060060200b82c58080183402167058203003068058ae0b34020060d00915c16030680418140cb82022033b804181670002c101806804a4c0b5a8201a010604dc101f0c00c1a010b382c060d0b804181670a87c060d0083028e0b0400c1a01063b5c10180183402161aba90e40801834020c7
  | 7, 1, 7 => 0x1502c30030680432e080f80c1a0106059c100306804181414b82c6c0306804183370598810110c03402e0b04044305906805ce4b60400c1a0106382c100d008302629705821de030680418e0005860060200865810a501834020c0b382c060d00830283576b02c060d0083032e0b04044060d0093dc16080c0f40601173b38060d0083032167
  | 7, 1, 8 => 0x3e0200601060b82ce0b2180c1a0106065c10030685c020c0b382c580801834021470580c1a010614832e151500c1a0106065c101f0c164060d00b9e81003068041816705b44060d0083032e15058201c01060b9c540b01834020c14b854101f06804181370000c020c170642cc0005820060d11031816720400c1a010638003e030680418336
  | 7, 1, 9 => 0x38820060d008302ce0b04060060200915c16080c00c022e0b38001601060b8261961502c060d0083032e0b042e40601060b9c160801834020c79385416080c00c040176782c1003008305ce0b04034020c098d5c160801834020c78b82c10180183402337058c810180183402e0b04044300d00949c00150f860060d00b02c10f001834020c7
  | 7, 1, 10 => 0xd8060d008306ac360400c020c17059c160801834020c19b82c10037a834020c715020060d0083052e1f01834020c0c8a5c16080c2a4060d00b82c1003068048a7470582030032483402e0b0400c1a01063d1c16086380c1a01063854163601834020c70a8200601060b82ce0b79820060d00831c540b0f80c1a0106382ca00801880020c7
  | 7, 1, 11 => 0x59881018018045ce0b04060b203008b9c2a0b04004182e09b82c10032e80418c97040607a03068042ce0b0400c4001060cdc16033b834020c0cb82c10182d80c1a017000543e031000418c0b388201a010604dc162c0f80c1a010cb82cc4181e80c1a0175b82c108e0183402eb701834020c0c859c16081e80c1a0122b82006c40680418167
  | 7, 1, 12 => 0x5bd810180183402e4805820b20306805c160801804182e0a382c101801834028c70a87c22030680418e0b019dc1a1700831c2a0807034020c0b3b30100306804181673e02c10031000418eb705834020c09865c2a0b04060062000b80016030685c020c6058d810180183402ee10580c1a0106065c160801834024533380016031000418196
  | 7, 1, 13 => 0xa82c100d0083110e000680418130c8598163f3d020060d00b82c0601060b83229705820060d009142ce0b040381a0106059c16f90400c1a0106382c10f80c00c1a0170002c84080183402c0b1b020060d00831d9e0801834020c0b382c7e080f80c1a0170400c1a01063242ce0b0400c1a01063ddd740b04060060d00b92016620400c1a017
  | 7, 1, 14 => 0x59881003068048ae0b04164060d00915cf80b042e41a010638a8160801804182e70587c0601060b832e0005820060d0092d8160801b541a0106382c58080880c1a0170000016030100432a0b04820300306805c160806804181364b82c860801804182e70002c1003248048ac002402c1003010058160801834023119bad0109401834020c7
  | 7, 1, 15 => 0x5416080180802ccf21820060d00831c2a0b0400c1a0118b82c30030680432a270580dd80d0083032e0b041ac300306805d6c080680418130b38d8100d008302616704060060d00858dae08019741a0106059c160848060060d00b800162c0400c08016310203003068042ce080c164060d00859c2a080680418130b3be8160801834020c7
  | 7, 2, 0 => 0x1834020c0c8a42ce0005820300306891816080c00c1a017f3800101801808021660400c1a01060592ce0b7e820060d00831c16082e834020c09b82d4603068041819705821f8030680418e0005820060200915810ee0c00c1a010b3820060d0083028167058b0101f018045ce0b0400c1a01063edc16080e80c1a0106382c10ee0183402457
  | 7, 2, 1 => 0x5820060d1103066e0b0680418130c8a5c163f04060060d00b80016082d80c1a01621820060d008302ceff05820060d00831c16b6041281a01063ad01608088601a0170002cc43d0183402c0801834020c29059c10d101834020c0b382c100d00830261475a02c060d0083032e0b0400c1a014ab25c2a0b041281a0106382c1011518601a017
  | 7, 2, 2 => 0x5bc0060d0083032e0b04404060d00831c000b04038400106300016080c00c025f60580c1a01060658ae080c00cee0d00859c2a500f80c1a0106387c060d008302c35705821a20d0083026e0004004182e098598540801834020c0b3ae8160825034020c70f80c1a01060642ce000a80c1a01060518060d0083032161ab82c110001834020c7
  | 7, 2, 3 => 0x580c1a010606466e2a01834020c0c8a5c000801880020c0b302c106001834020c705820060d00831cae0b71820060d00831e040b0400c1a01063854160801834440c70582022032e80418e150f80c1a01060cdc166204060063c00b8b0101f01834021671502c100d0083026e0b0f834020c09865c900b0c00c1a010cb82c10030680418b37
  | 7, 2, 4 => 0xa82c060d0083052e000582040010604d817030400c1a0106380016110c034021960a82c30030680432e0b041dc1a010604dc1603008305c190b39201608088601a0170a9f03e030680418e0b160203e0d0084dd9e0b0400d0a01063adc100d00830261670587c060d0083066e0b16020060d0092dc165016020060d00b82c10030680418e67
  | 7, 2, 5 => 0x10570c00c1a010b382d4803068041819700054581f0183402c0b5b060060d00865c2a0b0f860060d00b82c3003068048a197
  | 8, 0, 0 => 0xa82d6c0801834020c85a2dc160801834020c80594010030680418d080002c101f0c00c1a0170002c100306804182970002ca00801804182e705a916c0801834020c80002c101801834021971502c100306804181983e02d6c0801834020c80002d6a0801834020c70002d6c0306804181970a9f0160801834020c800054161f01834020c70005416030680418197058203e030680418148
  | 8, 0, 1 => 0x54160801804182e70002ce20801834020c705820220306804181985b82ca00801834020c8001f0160801804182e75b82c10030680418c585d02d6c0801834020c80002cf40801834020c7000001603008305c1960002c10030680418c8705821720306804181680002c100306804183575d054160801834020c80002c10a501834020c70002d9c03068041819700054101f01834020c7
  | 8, 0, 2 => 0x5d2dc160801834020c800054100306804181670002c1018018340216700000160d00830261960002c10b901834020c70033c160801834020c70002c10030680418c97001f0100306804181670aadc160801834020c800054160807034020c700000060d00830321663e2dc160801834020c80002c10181e80c1a017002dc160306804181970014010030680418167058203e1101834020c8
  | 8, 0, 3 => 0x1003008305c1660002c060d008303229705820220306804181680000016080c00c0401605940101f01834020c80002c10ee0c00c1a01705940100306804181980002c100306804181470002d6c0806804181370002c10032e834020c70002cc4080c00c1a0170002c10182c80c1a01705820067706804181680005416080680418137002d810030680418167000d810030680418167
  | 8, 0, 4 => 0x2c10033b834020c70a82c101f01834020c80002c58080f80c1a017002dc100306804181670a82c1003068041819805820220306804185283e02c10030680418c883e02c101f01834020c83e02c10030680418198000001608008305c1363e02c10a501834020c8000a8160801834020c70002c3e0306804181970002c860801834020c70002c100306804185270002c10d101834020c7
  | 8, 0, 5 => 0x2c10a301834020c705ad810030680418c980002c060d008303216767854160801834020c8679f0160801834020c80002c101f01804182e700000000b0400c0401505940100306804181680002c1003008305c19705ad8e20801834020c8058219c03068041819800000100d00830261666782ca00801834020c8002dc1608068041813705ad8101f01834020c805ad810030680418198
  | 8, 0, 6 => 0x5a02c101101834020c80002c100d00830261970002c10030680418c570582022a301834020c8000203e03068041816705ad810030680418168058d81003068041816800020060d008302c35700020060d00830321670a82c1003068041816805940860801834020c85b82c101f01834020c8002d0160801834020c75b82c100306804181980002c065d06804181973e02c10030680418168
  | 8, 0, 7 => 0x2c2203068041819705820060d008303229800000162c0400c1a01605ad4101f01834020c80002d480801834020c70002d6c080c00c1a0170002c10180183402457000001608088601a0160005416080c00c1a0170002c1003008305c1670002c10030680418337000002a1f01834020c60000016180183402196000a8160306804181970002c101f06804181370012016080c00c1a017
  | 8, 0, 8 => 0x5a1f0160801834020c8002dc16080c00c1a0170002c10030680418d075b82c10d101834020c80002c100d00830261670002c10ce01834020c7059e8101f01834020c80000016080c00c022e60a82c101101834020c8058203e03068041819805a90101101834020c8002e8160801834020c75b82c1003068041816800054160801880020c700021720306804181670002c6c0801834020c7
  | 8, 0, 9 => 0xa82c1003068041833805820229401834020c80002022030680418167059416c0801834020c8001f01603068041819705820065d06804181980a82ca00801834020c8058203e03068041816805820060d008302c35805820060d008303216805a90a00801834020c800020067706804181670002c109401834020c70002ca003068041819700000101801834021660000016080183402456
  | 9, 0, 0 => 0xb04034020c09b000100306804181665b82c10030680418e00058200601060b9816b60400c1a01063854160801834020c73e02c10030680418e000580c1a0106065816500400c1a0106382c101101834020c70002c10180183402c0b0400c1a0106059c16080f80c1a0106382c10030680418197
  | 10, 0, 0 => 0x160801834020c6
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
  | 0, 0 => 0x3cf5e0c03c1800c3560300c060fc0000000000000c3560300c060fff2bf8003fc000f3d78300f06000000071f002300ffffffffffff
  | 0, 1 => 0x1ffffd56ffffcafe000ff0003cf5e7e03c3c32cb764372cc6affffe00002a903f0007ffff55bfffffe00002a903f0007ffff55bf
  | 0, 2 => 0x1ffffd56fc00007ffff55bffffffffffffffc0ffffffffffff000d407ffc03fff0007e372552afffffffe03ffc00f3d7e372f56a
  | 0, 3 => 0xfc0000000000000f3d79f80f0f0fff2bf8003fc000f3d78300f06000000073f402740f3d60300e06003ffe00002a903fffffe372ff6a
  | 0, 4 => 0x30d5e0c0341800fff81c8daad5fc001ffffd56fc000001cfd009dff2dd90dcb31a8000001c7c008c03cf5e0c03c1800f3d79f80f0f0
  | 0, 5 => 0x3fffe0c03e983f0c28607f0f0f03cf5e0c03c183fcb764372cc6a03cf5e0c03c183ffff80000aa4003ffe00002a900000001c7c008c
  | 0, 6 => 0x71f00233f0007ffff55bf00001ffffd56fc00007e372552a00000000000003fffffffffffffcb2dd90dcb31a80000000700008
  | 0, 7 => 0xffffff8dcbfdabf0c28607f0f0ffc001f8dc954a80f3d79f80f0f000001ffffd56ffffff80000aa40ffffe07236ab54000001cfd009d
  | 0, 8 => 0x3cf40000281000f3d79f80f0f0000000723402540000000000000fff2a00002a803fcb77e372dd6a00000071f00233f0c2860720f0a
  | 0, 9 => 0xcb2dd90dff31bc000001c8d0095ffffff8dcbfda80f3d79f80f0f000d226f234ce57ffcafe000ff0003cf5e7e37c3d7fffffe372ff6a
  | 0, 10 => 0xffffffffffffff2cf7e637fcf6ffc30a181fc3c3c000001c8d0095ffffe00002a90000000007f000f00001ffffd56ffffcafffffffbf
  | 0, 11 => 0xfc30a181c83c2bffcaffc8dff9503fffe7e03ebc3fffffe372ff6affcf5f8dcbd5abfffffe372ff6affffe00002a903fffffe372ff6a
  | 0, 12 => 0xffffff8dfffdbc000000000000003cf5e7e37c3d7ffff81c8daad503cf5e7e03c3c3fffffffffffff00000072340257fffffff80fff0
  | 0, 13 => 0x1ffffd56ff2cb76437fcc6f00001f8dc954abfffffffffffffffffff8dcbfda80fff81c8daad5fc001ffffd56fff0007ffff55bf
  | 0, 14 => 0x3cf5fffffd7fff00001c8d009503df7efe37cfd4000001c8d0095fff2bff237fe57ffff80000aa40ffcf4000028103fcf7e637fcf6f
  | 0, 15 => 0xfc30a181fc3c3c000007cff059f03cf5e7e37c3d7fffffe000ff40cb2dd98dff35bfffcafe000ff00fffffffffffffff0007ffff55bf
  | 1, 0 => 0xd22072348a54000001c7d008d03cf5e7e03c3c0000001c7f008fff2dd90dcb31ab2cb764372cc6a00000072000243ffcafe000ff00
  | 1, 1 => 0xcb2dd90dff31bffffff8300fa60ffffe00002a900000001c8d009503cf5e0c03c183ffcafe000ff00fffff90dcbb9a8003501fff00ff
  | 1, 2 => 0x3cf5e0c03c18000007ff8055b0cb3df90dcb39abffff80000aa4000001ffffd56fc0f3d79f80f0f000000071fc023ff0007e372552a
  | 1, 3 => 0x71fc023c000001c7c008ccb2dd90dcb31abf0c2fffff5fbfcb2dd98dff35bffcb764300cc6000000071f00230000001c7c008c
  | 1, 4 => 0xd407ffc03fff082040720c0afc001f80015403ffffffffffffffc001ffe0156c00fff80000aa400000007234025400c281c8d0a95
  | 1, 5 => 0xfff2bff237fe57fffffe372ff6acb2dd90dcb31ab2cb764372cc6a000006f23446572cf7e4372ce6afc0000000000000ffffe372ff6a
  | 1, 6 => 0xfffffe7e03ebc3ff3d7fffff5ffffcf5e7e03c3c3fffffff80fff003ffe00002a903ffff80000aa40ffcf5e0c03c183ffcafe000ff00
  | 1, 7 => 0xfff80000aa40fffffffffffffc00000607f050ffffffffe03ffc3ffffffffffffffff2bffffffeffffbf7dff2fcfa
  | 1, 8 => 0xfff2bffffffefffffff9f80faf000000181fc143ff0007ffff55bffc001fffc956e800c2800000a00fc001ffffd56fffffffe000ff40
  | 1, 9 => 0xfffffffffffffffffffe000ff40ffffffffcbffebff3d7fffff5ff03ffe00002a903fffffffffffff0030a000002800000001fff00bf
  | 1, 10 => 0xfff2bffe03fec3fffff9f80faf003cf5fffffd7fc00000007f000f03ffe00002a90000007ffff55bffc001e7e0142c00035000000040
  | 1, 11 => 0xfc000000000003ff3d7ff80f5f0ffcf5f8003d503ff3d7fff2f5fa03cf5e7e03c3c3fffffff80fff003ffe181febd3c0035000000040
  | 1, 12 => 0xd407ffc03fc00007ffff55bf00001ffffd56fffffff9f80faf0fff2bffffffefff0007ffff55bfffffff8003fd0000000007f000f
  | 1, 13 => 0xfff2bf81fffc3fffffffff2fffa0000007ffc02fc0ffff9f80faf003fffffffffffc00c28607f0f0f000000000000000fff8007faa4f
  | 1, 14 => 0xd5ffffd57fffffffffffffff03cf5e7fffc3fc0000000000000fffffffe03ffc000000000000000030bffffd7effffff80000aa40
  | 1, 15 => 0xffffe001fea93c00000000d0005fff2be7e03eac3fffffffffffff03ffe07ffeabffffff80000aa40ffffff8003fd03ffff80000aa40
  | 2, 0 => 0xfc001ffffd56ffffff80000aa40fc001ffe0156c3ffcafe000ff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa3cc1e7e43c1828e3071790f0f0fe88144b2ffffe8e3071790c060f3f01fa093fc028f3078f10f06051740bf5f0023005dfaed340000
  | 0, 1 => 0xbb4d3fdabcfc07e8240000a3cf1e7e43c3c32cb364772cc6afffff44b2c0003fa2cfffff0000fffcd44b2c0003fa207ffff0000
  | 0, 2 => 0xa2881ffed0000000002ed34fffffffffffffc000005dfaed34ffff0c0fe05f6c03ffea2cfef760095f3ff1ffed3ffc28f307ef34ff6a
  | 0, 3 => 0xfe88144b2c00028f3c79f90fffff3f01fa093fffe8f3078f10f0f055740bf7f402328f3071790c0600177e00003ffffeff37ef76ff6a
  | 0, 4 => 0xa38c1e7e43018015d301089ff6afa881fbdd8000155dcafdfd009dffacdd5feffffd45d02fd7cffffa3cc1e3c43fffe8f3c79f900000
  | 0, 5 => 0xa3fcde3c43fda970c38606f0f0fa3cc1e3c43fdabfeb3757fbcc6aa3cf1e7e43c183ffffd12cbffff0177e00000000145dcafd7c009d
  | 0, 6 => 0x55772bf7f40233fa207ffffffff00000bb4d00000100cafdbdff6a0000000003fffffff37ffff0000cb2cd91dcbfffd55dcafdfd0008
  | 0, 7 => 0xfffcdffffffda970c38606f0000fa881fbdd800028f3079f90f06000032bb4d3ffffffffd12cb0095fbfcd40908025545d02fd7c009d
  | 0, 8 => 0x147000003fffe9f3cf9f99f0f004032042240254000c800000095fff8144b2c0003feb37ffffcc6a51740bf5f003fd70c38606f0f0a
  | 0, 9 => 0xcf2cf91def31bc100c010890090fbfcdfbddbfffe8f3078f10f0f0005322a010ce57cfc07e824f000a7cf3e7e67c3d7fffffffffff6a
  | 0, 10 => 0xfbfcdfbddbffff2cf3e6776cf6f5c30e181bc3c00000c800000095ffffd44b2c000030038004b000f00000bb4d3ffc3ffe07ffffff00
  | 0, 11 => 0x5830c181983c2bcfc07e824ff95a3fffe7e43ffffeff3fef76ff6ffbcc1fbddbc183eff37ef760000fbfcd409080003fffffffff0000
  | 0, 12 => 0xfbfcdfbddbfdbc100c810890000a3cf1e7e43c3d7ffffd12cb0095a3cf3e7e43c3d7fff37ffffff6a0403204227ffffcffc7ffb40000
  | 0, 13 => 0xebb4d3ffff3cb36477bcc6a00000bb4d3fdabfffffffffff6afbffffbddbfffc15df81089fffff2881ffed00003fa2cfffff0095
  | 0, 14 => 0xa3cf1ffed3fffffa2cd12cb0095a3df3efe53cfd41000010890000f7f01fe2b7fc03fffc512cb0000ffcf144b2c00037cf3e677fcc6a
  | 0, 15 => 0x5c30c181bc3c28100c870ad0f9fa7cf1e7e67c3c3ffffffaefff00cb2cd99ddb3dbfffe07faefff00ffff1ffffc0003fa23fffff0000
  | 1, 0 => 0x53200000ce5555d0afd7d008da3cf1e7e43c00175d3afd7f008ffbacdd5fcb31ab3cb3e477bcc6a04032042240243dfccff8adff00
  | 1, 1 => 0xcb2cd91dcb31bfeff378f52f0605d77e0012ffffc0000000000095a3cf1e3c43c3c3cfc07e824ff0ffffcdd5fef31a8303f817db0000
  | 1, 2 => 0xa3cc1e3c40000000002ed34fff0cb3cf91dcb3dbfcffc51280000004032bf6f7fffe8f3c79f90f0ff5d740bf5fc0233fa207ffff0000
  | 1, 3 => 0x51740bf5f0023d75d3afd7f008ccb2cf91dcb31bffae3fffff0000cb2cd99ddb31abceb0757b0cc6051740bf5f03e3d45d3afd7c008f
  | 1, 4 => 0xc0fe05f6c03c170830406b0c0afe881febbc0003fffc7fffffff0f2881ffed0000005d300000ff6a0403204224000010cf810890f9f
  | 1, 5 => 0xf3f33fa093fe57eff37ef76f060cb2cd91dcb33ff2cb364772cf6f000322a010ce572cf3e4772cc6afa88140908000005d32ed34ff6a
  | 1, 6 => 0xfffffe7f6fc3c3ff3c7fffff0f0ffcf1e7f6fc3c3ffffffffffff00177000003ffc3ffffd12cb000ffbcc1e3d4bc183cfccfe824ff95
  | 1, 7 => 0x3fc05df80000ff00f3ff1ffed3fffc0000060240000f3fffffed3ffffffffffffff0f0f3f01fb4d3ffffffbf7dffbfcfa
  | 1, 8 => 0xf3f01fb4d3fc03fffc79fdbf0f000000180903c3fca007ed340000fa881fffd8000000c3800000000fe881ffffc3c3fcfdffe824ff00
  | 1, 9 => 0xfffffffffffc03cfdffe824ffffffffffffffffebff3c7ffffffff0177e00003c3c3ffffffffffff00030e000003c3c00000051000ff
  | 1, 10 => 0xfff81ffffffc03fffff9fdbffffa3cf1ffed3c3c0000000000000fa3fff44a0000003003aed7ffffffe881e7f6c0000001f8000000ff
  | 1, 11 => 0xf288144a000003ff3c7fffff0f0ffcf1febbfc003ef3c7fff6f0f0a3cffe7e43c3fffffffffff00000177e18093fffc001f800000000
  | 1, 12 => 0x7e0144003fc00002ed34ff0000000bb4d3c3c3efff79fd2f0f0fff81ffffffffffa23fffff000fffffffebbffffc30000004b0000
  | 1, 13 => 0xf3f01fa093fc3fefff7fff6fffa000000144000028ffff9f90f0f0a3fffffed3fffc00c3860240f0f0000e00000003c35df8004bffff
  | 1, 14 => 0x7ebb4d3ffffffff7fffffffaa3cf1e7e43c3fc0000000000f0fffff1fffffffc030038004b00000030ebb4d3ffffcfdfd00000000
  | 1, 15 => 0xfffff44b2c003c1000800090005fff81e7f6fc003cfdffed34ffff0177e01443ffffffffd12cb00ffffff1febbffc03efff512c20000
  | 2, 0 => 0xfe881ffffc03ffffffd12cb0f0ffe881ffffc0003cfc3fe824ff0f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 260 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 260 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 260 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 260 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 146
  | 6 => 1063
  | 7 => 1819
  | 8 => 586
  | 9 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc5d174cb4a53eb4f
  | 5, 0 => 0x6d10a9866a8df0c66939d16d67c049af67b0df5a650d24f26403262862f1d636611cd3e9606a67f55e97cafe5d00b44c5b364a355a671d0e599ff16e5462d1f8545e13f551b4a151519606f35007fcbb4e9c9ef74dd3503547ce59bc46c58a1644f31e6a4475304941a2070a40c89e2e3f2d22e93e4086413d51a1523ba474aa3b39ee17386a014e3826de54367cf9f235ff31cb34c55d8b34bb1a3d331b7929303e71d02ace65ed27357c042715f31f23f243db23d3fb3b20cc7794206ae5ee1d944a3b1c55ed751a34110f187ed3841827c5c41826216017ecfd68175e770212e82c7a0d7bf6480ccfbd3f0c7b008c08cca8d707a070a50667cff000992ae5
  | 5, 1 => 0xe31a4182e08aae6eded11505dec7d564dcfafcf7dc9a5d65d998989ed6eac442d653e8d3d55c6718d4de78f7d4dcd493cfdb9d71cea3579ecb41d6d5c9b20fa6c8902702c7349872c41394ddc3c5aaaabd75da35bd27da89bc88c667b1ab5c1eb0be4850af50dc71abd63b28a715358ba597f29da5672beaa3fbd4e4a2aff99ca2258569a218a61ba0df4fd9a04abf04a00bbd119fd78c649f426e4f9c6f73ec9acc23c79591b89093eee14d91ab23688db72cd08d4f1f5b8b03135888297a848668c2d9826e5f8281e5596c810451bf809847747f79aff87f50319b7c5827747a397e0478ec26297641aa3c75fe874274590a327454a2e0732a1fc672803c04
  | 5, 2 => 0xfebbf488fdcccbbcfd624529fc393f30fba37f6cfaf73974fa00c460f8001c75f51ea4f4f3cc6a8bf17c10beefd1ecc5eab7c401e8d052ffe7744cbae561f2e8e4076eaee33e1fec
  | 6, 0 => 0xf1609200efd143c0ee643400ecfc0130e2146200d70a1550d4a590e0cf917c00c964caa0c9149740c6d14150c5be1980bf100b40aeb395d0ae180a10abc77530a67cf9d0a3762640a25de820960ce1e09443cfa09369f2808c61d2e087eefb0083473a607eac930079652990740f1640716311d0655ef6c05f74ccd05e4405105718b3f0547b0260540190f048c0a93046f0e0303f887d5035a2eed03231e69031d55f4030b74070309759202e4f96702dc66c60244dc75020d69e101e272b901d15d540198154a016a1de901203e0f011953e8010ee3b300cbf3fa00bf18a700a295fe00a0ec8100871b910074076c00710e41005dfcc8003609f0000980d9
  | 6, 1 => 0x1eb7cda31eac3ca61e9156fe1e7b1a5a1e06cafd1dde58651dddb8281dd4f4591d99d8991d699e501d559f791d08bcf21ce857b11cd9d9451cbd4d2f1c4478291c4095ae1bc984131bb9f6c01bb968751babd9e31ba3bd6c1b89468d1b1ee1621ae554351abff7cb1a46ab791a31cd9419f0853419e1bf871956607a192ae4a3191751fa188d11b818878ac2181d042f1809011617ed733d17ecfd6817b2e01917802805177c24c6174e6e951711d2be166599b51649ad4316034669152a424c1485e532144fa668142572b414211fe51416c73013da03e713845c741362ebad1307212712b7be21126dc1e912446c6e10d32c4a10cab8c41058854810192e3f
  | 6, 2 => 0x2e791d0b2e6739dd2e5e23e02e1e44a62dfc6c812d4ce9c52d1c918b2cdcd6d62cc8926b2c5db5132c4600972bdfacd72b74f4122aaba55029d43fc129b038ba28e6e9f828e22ae8288899a12884ead1284a6fc12838ca4e276b3e5e2753c4a4272a26b126a1ef9c266a1d9e26355ac82608addf25eb7b9e25e1dcf9258aa809257bcddb25292e972520de9124a4250f249f7c7824937b2e24709f70241bfa77240094d823edd93c23a42b1a236024b323478eb222e4e37422cd78f922cae15922c34837227c8dde2236e6bf2230caa4222ba514220e161921c74a502192c1232117efbd21157c192100d4852049d87a1fefc46e1fde28751fa919ab1f284a17
  | 6, 3 => 0x3b113cfe3af0e5d03ac76f003a5775a339bda60439a77766399b6110395acc263950009438e9715a388cacc0383c4dc5382bf0e73817fcb637da53f037bf4350373f7229372174c136f0090f36d9cc6e36c4d18536a6dd223661a87436371b3b362f7c21361706683614391c35c1415f358f475d358a7c85357ab6d1355d2eb43504882134cc972734bd92e3346b7a0233ebf30433eb4c4033e864cb3390e857335dddf03357302d3335bc75331fcdc433049af53302fa8b32fc7e7c3277168d32124cbd31e9864d30b17a1b30abcf95305c72c1304df455303dd86330368a472ff990432f795b162f6e85102f1df02d2f120cc92ed3c6c02ecbd3622eb1aa0b
  | 6, 4 => 0x4e812cbd4e302e364e2fb9304dd85f284db60a2d4d87d1ea4d8450564d83fedb4d3824334d25cff34c55f1934c3d162c4c361bb44bea62a54bd38f674ba645034b3e78734b0ef63b4aa6a39b4a8f88e54a12ba4049b4186d49355c6f483f788b482d47e547ea9e3e474286be47061bd346681b1f45f7fc1c456dfb8745496846453eb60d44fd82e444f29b4144be5af2445c9492444942ba44119ad84408d6254390f97c43143ea741c60dd241b7289441ab9c104199a7a64131d7db40fac7573ffd9d6f3fba1ba73f1239653df477883db908bc3d7b28073d5a0e033d57a6463d3b31793d08f82f3cc117773c8c2a583c6cfa353c0909523be654c73b6b2d46
  | 6, 5 => 0x5e2458da5e2181685e1f1a8e5d80c2995d7bba265d6ac5f55d13c21b5d090c085d013caf5cfff3055cba79485cb2cc325c9b8e235c9a30d35c74b7ff5c64e4eb5c5cc6105ba8ddc45b9c53af5adaca6b5abd99c55aa9e4ea5a49d706597b665a5960ef7b592f1eba58cda01a58bcfd235897a0b958551faa58330b1f57ff6f0f57b6ab025630385255ae65f85516221a54e97bac54dbc891545aec69543d42a35434a69c5421563153f95e0353d84dea539da6c45365257b5324c0545319617e5306af2e52f1e7bd52ed94bc52e33c0752b66d1452a6430a527e24615278874b51bee76f519139f950deca154fc134884fb7725c4f7e264f4f4be36e4ece1b47
  | 6, 6 => 0x6e1c9e916e17dbc16ceab97d6cbebd2b6c50c5f96bde8a776ba94bad6b35f9a26b073fb76a79c2cf6a67855f69904ec9698fb10a694e741d693eace568d768d36866b170678cdba367735bdb676894d767479e87673453ce66ed77e766e2c39166d14bf466444e9065eaf1d2653d59ad653c2494652b6d92651094496501cf9f64db4fd3647145b46441c68c63e8e7d063e056cd63c81e3463b8e5aa63b1cb8163aa1a14636250f7634f199a633d144762d8cb5d62a1e25d628562b1627d0b34621642806108626f61059cc860f819eb60e0cc9960c081b760a1bfe5600f00355fe7a05c5fac232f5f9bb6895f8dc4f65f2e62145f1c9e2a5ed87d735e97cafe
  | 6, 7 => 0x7be36d2d7ba2fa0a7b91737d7b8911997ae0a11d7adaf76d7ac203ee7a98c06579f1ee4479afaf877973f537795f935978dc9ab678cb254c789859bd78725b5c77af39df77a7ff59777a01e477608325770682a87706196e76a45dd97620850d761952a67603a2dd75be51af75a4fd08757b19ed755c77a1755488987508f17674e8dd0b74bec6fc7456f15c74398a0074391d8f74297a2b741d6f2b73a501df73706ce4736872647366f04b734b4dae72ef6dca71f9a07271b0c3777193359e715349d87121a04c70d8730870c7a0b870991e12707f0d577062bddb70004d4a6fc691696fb03dcb6f8aa9246f47b96b6ef5db166e8f40da6e8378836e31b4d5
  | 6, 8 => 0x8b476bb48b02f4388ae84b1d8a62581e8a24ad128a0dc4a289d81eac89d6c2d489c28f93893602bd890e811788ef34fd88cde93f88cb7c2a887dabf888385d3187c5b6b287aa1471878bc15b87191cef870ba0f58700d75585c2472c85bd06fb84a5323f84a17ee3847d16f284570cd58443a6aa84437937843fc40d84075be383fd8bd483e5ff0f83dbe37d8347d26682ca442f82be7ae082861d68827b08b5821e84ce8208bae9820158f181e5596c81d378e881cce64b81cc2c0f817a2bf7814e198a81191fb98103978980ebe795800599bc7fb3dff97f8721497f85c0f17f6598f57ed868587e5373427cf92a927cec619f7c96dd647c8d4d017c2cfebf
  | 6, 9 => 0x9d735f779d6ac3709d1dfea59ccb545c9c9b257a9c6f73ec9c18e74f9bf6c37c9bca97099baea41f9b86ee1f9b3150679b05ece89afc16759ac4d5509a4d39039975d02c995b41a498d0b39298cd01bc98a7e9389886466e97e3a7dd976c677b9687e59d962cc89896053d6d95ecd03f95929fde955658319532bc31952710f094ffbc7194d7dd4894b1cd8f941e3ad293ca2cf29329a46392ff7a9c92edcb089285b7c9925112999180cfe5916364b9913abf449092080d906fb056905167b68f68e2e78eaebfef8e5497a18e1c90338db4c4808d9764628d8f1b4a8d830c3a8d238c5c8ce399ae8c95ff338c95f86c8c4842408bf435dc8be983a38b98a7a1
  | 6, 10 => 0xad670fc9ad291660acea8cc6ace7e855acd99b96aca67351ac3cc68dac3b18ecabd1fba6aba97eb1ab952728ab500cc3aaf6e492aa93b566aa54e7aaa9dbad5ca9c27285a98398f3a97a21bea915f1b2a870cb7fa859e116a737f872a732349da70aed3fa7024a59a6dbca33a6d9b5a3a6b9cdcba6b34128a5f4d802a59a6641a59a5c9ea56621dca537c8f4a50df199a50bfcbca47d430ba46b4488a4301398a3ebcb72a3474164a2b2f8c1a2aa5cbaa2258569a1ee7d73a1e10df8a198d748a11bc242a0ee3d69a0a6b813a02e50679f98e5a49f76cefd9f2c17d29f2795069f1a8c4c9eddd8b59e682b609e626cf09e486ad59e07c9529e00144a9df2a169
  | 6, 11 => 0xb903f315b8ebd6b4b8c0c5f8b8b2a05bb8ac20e2b8a46e08b899acdcb894af09b87dd63fb8406a0eb819809fb7fe176eb7cc6de2b78692ceb73c7505b73b5148b729352eb721fe26b6b77793b6b443a4b6a2ce3ab6995dfcb67baeb6b67002abb64a044ab64676bbb6399ca2b5e063ceb5d4ff1fb586e2cdb574b6a1b4de2b96b49c96a5b494477eb47c06c7b466f35ab45ec53ab431d2f6b4043888b3864a67b3458114b334208fb2d68814b2928489b2425b01b23f27e3b22b98efb227819fb15e32ddb136c4eab10769c6b0c2f877b082119db06edd17b05428d4b03b1c5fb01a55f8b0105607af9f64dcaf6ade8caecbdfe5aeb01bf6ae74dad1adf26c1d
  | 6, 12 => 0xc87e467ec845ff30c83a010cc82858ebc7b3b6b0c7290989c65d40efc6444418c62e1294c61c1e2ac5e06f22c581bd5fc55d80dfc50d5079c4db6abcc4c111bbc3d3384fc3901555c2c94393c28653dac25e6102c22eb5c3c202d537c1a87830c173979cc152923fc09d3170c01a8e61bfcb71c1befce039bec6bda9be9ce290be320dccbe2c1361be005f42bdf559b3bdf1ffb6bdc4406dbdbd6f89bd89220dbd6fa6d4bd371080bd34b210bcf420c7bcc96a90bcb01146bc998c1ebc01578abbf62fd2bba463c7bb59c1d8bae78f97bae3eb25bad1c46dbac40a8dbabd6cdbba173859ba04a7adb9ef37f4b9720104b9653685b91fed18b91bb4b5b91a75ee
  | 6, 13 => 0xdc373847dc0a1699dbca4a57db8ece4adb6529d8db3a829cdae0771bda7b18f6da4b50dcd9a47bd8d9a1e256d99f0ae4d8f58840d8e9728dd8dd62edd8a895d0d88beba2d881f9bed87d7c81d849406ad6e4557dd6c95db9d6b7192fd678110cd677fd7ad64c1ee4d6025af9d3d0f18cd3167cb1d2ffdc7fd2e34c82d2e32d08d2dbad68d2a224bdd1f6193ad1ee4dc7d1932a44d127fef6d03d85a0d02fd990cf179588ced4a5cfcebea3bcce931fa6ce5c1ebbce4c4105cdcfd350cd830333cd2f9a87cd13906fcd0b3e0bcc744706cc56b118cb4022ebcb3762b2caeb0311cae0aa5ccaa746c2ca535851c9cadd59c9a8f46dc987eda0c91612c3c8b5adaf
  | 6, 14 => 0xeac6c514eab31fb4ea72c6d3ea6529e0ea58708dea0101ffe98f0720e92d84fce8e3a96be86b5e54e86a619ae85db1dae858688ee82c1e27e7da4d8de7d0f644e7ce4f75e774e6dce771bc43e731f723e711460ae707d935e6c94f4ce6c8add3e685be1ae65dcb42e61dc4d5e5b8e12be50fa160e50d3a86e5074554e4e827d2e49176b9e47f8570e3a6ba02e38355d7e34ae608e345f310e3311f07e2ea0945e2a22ed1e254ebf9e221f6fbe1dc1dfde112c699e10fdf91e0addab3e064be65e006af77dfbf5008df5de049df5aae1bdf40fc55df366f26df311404df049731ded069d8ddd75ab7dd4686c5dd03c0c0dcff3df4dca52eaedc5a3506dc3fd44e
  | 6, 15 => 0xf91cbf3cf8b0c930f8a96d5bf7eee147f78d3acff74a4b16f70ce02ef68ecde1f5ea5557f5d5c05cf5a416d0f572ab53f5360610f524d58ef5013144f45357a4f3ff75e0f3df5b78f3cc6a8bf35ff75ef32980b0f311b75ef29016a5f1bf33b8f18ffdeaf17c10bef146473ff0e1a6f5f0d21214f0867af2f06100fbefb9adbeef8f6d4eef7540d7ef696b86ef44e89deed16f34ee70be08ee6e57a9ee5d4244ee366141ee12c54dede4c676ede0eb80eddb106dedbd5ca7edb5bad5ed9d4b24ed770dcaed42921eed29d796ed24fa29ed2150faed04e5beecd3fc62ec89fdc7ec545fb1ec4582deebe74499ebb45d2ceb7f65f9eb64fb86eb2a0786eb0cd6e0
  | 6, 16 => 0xfff8ae24ffe15fceff83fa73ff80211eff116814ff0316fafec3b137feb4816afe80f1f0fe47cdabfe30dc64fe0eabd9fde209ddfdd944f0fd76da79fd442b92fd3b5006fd0ca56cfce46231fc69f58ffc42960afc3c1babfbc3b6e6fb69eb0afb3f1514fb0992d0faf73974faec178dfab503d2faad2b10fa994f51fa861961fa7767bafa2ae233f9deee25f9dc156bf9d90078f9cdd8c0f967c93b
  | 7, 0 => 0x867d6f50835910108028ac807c6446507a09209078902d307850d32073f35800735b00806d1977a06d133fa06a947f106a471e506442e6e0635ff2f05ca5a1905c0e5f605b8ad5a05b2eac5058b4e1e0560aa720558e7430533fba604fa6d9d04ded43204d7a42704d064d104b07f4f046cf47e04327979042e843a040190be03f28e3f03e0152903ddb4b703dc30aa03db925d03d42f3f03bf5ba30371f1e10342ee7a031870e003094ad702e65fec02afeddd02a8664802889b7e02463e47021a30de020d94da01be086c01b3c5c5019f51af018c5de9015f4010013fd0a800ed33c200d3768400c5072300bcc88900a8eff100252651001c45a10010041b
  | 7, 1 => 0xf2e5edc0f27162b0f250b2c0eeac9300ede5bb70ea161b30e7d04180e6b54840e68bc0a0e61175a0e5a0b6a0e5684bd0e41de8b0e063d670dfa82c30dde4b6f0dc46a8a0d7b98300d6a41550d4b6ee40d37803a0d2e0ffc0d17b4460cfdf2310cd494d50cd3e9650c5be1980c3025590c0fe2340c0ce0890bfab2b30bf1fbec0be15d200b7a8be00b78bd8d0b70e1e80b7063db0b56d81a0ae66c630aa4f3ca0a61674a0a5db90d0a5222730a49c2db0a419f590a3643350a200d4a0a1e6d7c09f0a3aa09d41c9d09baeccb09b40235097f4255095537f9093db6800931d2630928a4bc090ca4c608c88bb708c04d1d08a115d80895d519088ec9d5087d4564
  | 7, 2 => 0x18f0e8f318b26e2218ac6e25186b8f5c18601674182077a417ecfd6817e2109e17bee38a17bc20f017aaac9617a485a01783a81817744cf816a0d74d167ebc1d1674e95d1656f99b161ad83315ae5cd71599514b1585bdc915613a26155737d01511ee6314deecab14d74d9114bc0a8c147387c81423330213fda56313f695b11370e8061357233a133bd655131fe96f12ffc0f81293c474122391de1210978f1200824011ff019d11eba8b811cd590511aa52141182c6e91158bc8d113fcc3810c79138109959ad106615e510391595101cf3101017f6990fd8b3870fc043d60fb89c5c0f9f8c4e0f856abc0f5e8c8c0f549abe0f52f7e70f4059630f3c26be
  | 7, 3 => 0x2254b62c2250555b223fc74c2238caec21da66e821cf85c721b04d1021701c6821677a512161cccc213b82992118d8ca20fb4f1320b6d828208cb3242089863820654c812051b98a2016bee31fb5a0c21fa298c71f90ec081eabde4b1e6e6ef41e30823d1e1b2e8b1e0c97d61e0058df1df5c4f81ddddd6f1dc7c5df1dc0ed751da1c6791d64beba1d5858811d3526381d2962ec1d1a31a91ca1fc5c1c90119b1c60da2c1c1695531c02e4e51bf4b44a1bec3f701b96e8611b8240731b77905d1b5aa7ce1b0cee2b1adb9ef91ac4e12f1a9c1ed41a812e9f1a1046591a09085a19729319196c97d4195e483819570811192fd8e01924cda4191c880718f4e10a
  | 7, 4 => 0x2ce31b062cd7ffa62cbfb75d2c2bd04b2bcda1632bb7e6892b411ce62b3e9fc02b351a482b2a190d2b18b8892b13444e2ae868082ad101ba2abf74ef2aa9255c2a8f35402a7f6c962a71ab6e2a71985b2a4e16732a2da5722a1cd32229fa197129ebd86a29b4905c2989f1ec295bd86a293af7802920d6ee28e07b2128afe98f289b7f9328874da7285be9dd282ec36b27de3d82277d40ea273a51312737a5c426b85e482608ac442597e2692586cd152549209625438452252ce78025029ba324fc8f4624c4815c24bc32c923f139b623b0b5072363757d231e048e22f2103122eef0d822eebb1f22e4e37422abdd7d22a39c5a228611c72284b33322670883
  | 7, 5 => 0x3509393735017f8434c730bd34c3851934b3dda734986d8f3457b942343029d734173658340528fa33c0d8fd33bdf38a33b8069c33513a603344a17a3326806b3302bdd932f5b1f632dc780c32c927a13291f3ec328aacd0326f2842322304cc322057b6321b134a3216e77831ed8c2731c78dc631c132ee3199b92d318b0d77316e3c87315ded4a3146060b31046c4930f1220030c2219f30a17b26308f3f3f306caa7b306461c7303247ff302c87ea302a0ae3300d73082ff990432ff97cb62fe8bea62f869b852f2b07372ed7b56f2ed106232e3e0f752e1f778a2e1d68462dfd8d012dd5e4112dc79c922dc1e02d2dba570b2d7eac952d1928f62d0b08af
  | 7, 6 => 0x3e2a98cc3e294fff3e24e9a83e2424c43e1439d73e066e433dd633843dac3f3f3d71fd593d5db2783d3fe51b3d1bf2473ced2cc43ce794db3ccec9b43cbf200e3cb7623b3c9e943e3c771e663c3ec45b3c2894093c0b81023c05e1c63bfbc27a3bbb8b303b9f59253b1c896f3b1437703b089bdd3ac9ad803a9cdd1a3a724be13a63d8b13a6372fa3a5db21539a4e61139956045393fefff38e99df938879a07382d9ac2382d8f773805db1037f1618c3799ffed37808de03754d5b5372a87ed36fcf11a36fc687836d57b42364194093622fc1e3620a03035db239335d968a535ccf2f835ac22d8358231293576bc2135672767353f367835389f973532e67c
  | 7, 7 => 0x46d957714697f60b465ec409463afb6e45eb319d459ded5345806f5a457ce1024566e491456621344561370c4559b20f4516de6e4516096f450d58f644ec2000447f5f9c4421a80f43ff470e43f9671443ce667f43ab4909437f917b435447e2434b430f43327a6c4323cd3742fd434042dd4d49429786a64288283d4266f78e42599cf1420a226741e4e5b741e0677f41d3439141be98b941953c0c41951fa4414b42c94149b3cd41499acf40ff46db40fd5c8940fbfef940d524be40c36ce540be13f040b7d67f40b04b794087a18d4045670f4000b0da3fea51e53fc6f07c3faa646c3f9feb5b3f9fabee3f84df773f633f803f36e8fe3eb6d1a53e8f71cc
  | 7, 8 => 0x508168075073a02550039fe04ffb3acc4fee5b804fb750c94f961a4d4f6848214f5a6fd74f26c42a4f1775264e9f63764e3c11704e327a944e2ff7f04e2926384e10be834def8adb4def43ed4da171e74d7df7ce4d5415874d37124a4d1a63024d121f5c4d11af314d10dd8a4d0e53624cefaf374cd1a6274cc021bd4cba35bc4c7de44c4c5b541d4c2e2dab4bdde6554b8b4c2a4b550f714b50da444b2fa7b24afc9a304ad286cc4aacdde34aac883f4aac3dc34a8512674a48e1604a41b4d34a07ce474a058ddf49b03c2b49a0cb71496209e848eaf000489e7dbe488d1650486b9cc5485e935b483be7674808953047ef597b4799d6f1476a8e8b473a6d92
  | 7, 9 => 0x59a266a459825239595bb8d458f9f4ac58d6963f58cd54cf58c2ef5958a7d39958871ddb58814a3c587cc77057bd5dca574a3c075747d3d3571a2ccc56f73cc156f51c3656e9dbc556d76f9056cabbf056aa0645569e151f5697a5a05662ddc355fdc57d55f8209255eaa3655593c9de556115e6554c2f49552fcc095529dc49550243ad548cc5b55478803b54617bf95431b23f540efd8e53f8e5f453e77d7f53dc75bd53d8dd92537ad372536d4d26535d66b75359b3fb53561912530f7a3a5301942652ca6be052bc8da352b0740e52afc2575288c9f25257801552368d0152131f6c5205fd8a51d54e51513f899f510c32c4510b374150f4e59f50d58166
  | 7, 10 => 0x63b72ebb639a5bfb63687ec1632a33a46302ac7062ef45bf62d8cb5d62bc2e5c62adb27b62acd9a3628562b1627d29de6245d479622d0e0961f7222a616b91fa610ca97860e5b79460d6c195608d2adc607ce25b607b4a58602ebcf1600f00355ffd0eec5f6459b65f3975ba5f13a1b05f0fe0325f00935f5ee296365ed1d7c75e4f53365e0d6a655dd275755da496675d3dd4805d1815015d13824f5d0c7e285cb2738c5c8c99095c8704475c7c04cf5c5ee7c55c4617e25bcd8fcd5bb9c0fe5b996a2d5b96d7675b8b47325b60eb4b5b351e715b26af105b1b4a615b04eb6c5afc5b5a5aedd26d5ab8a9c85a9fbe915a6232f15a4eb54a5a27dabd59d8d2e5
  | 7, 11 => 0x6b2686b06ac4e77d6aae48df6a9c074c6a9a4b056a5e2e496a4ef8b06a3a5f1d6a161b426a0ced6c6a01125f69904ec969901c8d698f8f7769759a3369506ea26944a1726930df5d692befcd68ff83c268fbc66e68f8d82168f4974668ddca6368cc7e8268a3fc9b689eda76684bfce06821124f67fb2dab67f8c41b6780426e6773c1ad6767de4a6742a7d36722c013671593f366f87fdc66c18c7966c0728d66bb724e66aa643a66606e586653a3d96640f86d663392cb6625159d65f2b72965e93dc065df9c0165dd7ad365aa768265a72849656b230a652273bc64b7656c646ed773644c16fc64499c766430b85d640d61ef6403261763d45e7463d1e199
  | 7, 12 => 0x74c0a3d674ad2430749239f27480d24774730a6574391d8f743129e87426f6d77412504373e7ee5673b59d9373b111937394462073722950736c6ac3733f6cb2730fdeb072e868d872bc21e4729b2e07729292347274b948722f62307224cbf9720d40d571fe46de71faf6d871faf0d171ebea7c71afb55271959c78717d774a7121a04c7114f9d6711403f870f8e40970e551cc70e0f81a70d1106770cd5ae4707653cd7060cb4f6ffedde16fea646b6fd0e1206fc2e2136f6efb416f3596386f03c5776ed13d906e09f0ed6e07b1dc6de2735a6da035b16d96b3616d567dbe6c6b07056c4a4ff06c0ecbaf6bee9c076bdf06bd6bcc8d236b9ca6a46b9b9cb6
  | 7, 13 => 0x7dec58af7d752d6f7d315dcf7d0c8cbb7ce0aeae7c9a72d97c85f1297c2d2eed7c1e75fd7c1294e07c11f4fd7bde17317bdb86447bd8a2127bd6da417bc5d0157bb3936c7bac4d1a7bab75987b81fc207b19970c7afdaa9a7aaff6907a9eb29b7a5716df7a166d4979fc07f679ef6f1079d94eb8796200be795af538794b99897928a43078ebe05e78d8d13c78c1b50e788a7b697881ab047860e639785ddb127851b1f17836797478355b0377cbd18277c666a7778e15127774d32c77540ede774aca6077496a0976bbf7e3765f42f5763327937630f0817603a2dd7594ba697590c5d1758859847581b5ae7571a8db755e1631755c77a1755689f474d49a08
  | 7, 14 => 0x8778745f874f8de987499d308738119c8704a19986fe488586e6c53d86a3fbbf869ca7628668c2d986485c5286453eb9864345b385dd836685b2a22d85aa1bc985a7cc838594be758574e5528549cd2084f2d5e084cdc56e84be92878453f5e7844d313284366cf783fc792c83facee083f6625883e19bc583b31a7d8352a486833e3f82833dca228319913682e87a7982e3654682dab2978297589f82771924824705c4823fe56f823c15fd8232e66481d378e881a81cec819b4b0881704eb8816d22cc81573a698128f3f380df133980de33ee80d3e75480b4f6378084d4d28057bac3805199b4802b755c7f1a8fd67eff65357eeda02d7ede64a67e6282e3
  | 7, 15 => 0x904a09fe902f2903900e35ef8ff96af68ff3586c8facd3798f6f7fe28f69047f8f578d638f215ec08ee6b5b58ee5aa948ed6728c8ed298248ecc8e8d8ec451bd8e902fad8e8c556a8e5f8db58e5910f58e4b49138e47364c8e3d634f8dff31bb8d8425078d7869e68d0a84aa8cec58a78cbb13f68c7cbb378c5147e38c50b5c68c39f18b8c095adc8bd6858c8b9580158b8fb9c58b79a3c58b4a96cf8ae474e18aa94f158aa3ab568a7a9db88a2c7b6989dea0d689dd480289dcda8889bf680789b8b80d8952d79488e8c4ce88d4431e88b87acb88b703e6888486d18869664f8856635b8838fbc388195dc18818a7748813d62687e29fff87d4a50f878a6a05
  | 7, 16 => 0x990ffb6b990e95b29897bb259886466e9832ad979811ba83980dc99297fd6b5a97c4975d97a18d08979e957997941ecf976c8913976897689747c8749728c2da9725a7af971329b996d0132196ae3f2d9667cfd8965c9589964ecda79646efc496444fef95e626af95d1069e95b4b595955f4903955cb4e895546bd0954a07bc94f1d5ba94e16e1294b701b2949a118394726a86943a86b193cfe37993c2cfe793aa486f93a98caf935a14d493384e8a932d1a629323d8379307cc0b92f9ae4292dc81ee92646ea3923d794b923924e7923619c091ffdd0791ecb7d991b813ea91b41eab9180cfe5917a50eb915f1cdf9144f6149121918a906c05739063d3a4
  | 7, 17 => 0xa2a0d34ba28a69a4a26fa34ca241a4fda218a61ba1c22db6a1bcf586a1b2e444a18ed7a9a14a8c27a13530fba101dc92a0f982e0a0c6eeada099dd19a093d74aa0855b69a065d146a05049a0a04acc1e9fcdc2749f7bf9f09f31eb719eb1c3c19e8fb9389e7167139e7058289e60f45a9e0665df9dfb72369debb0569dd4b7da9dbb82759daa7bcd9d185a189cee05e09ce83a339ce503cd9cd9df3c9caed7489c3e0b459c3461a49c0945a09c029e899bd4a9df9bc1bc499b5bb1f19b53791e9b0132a19ae4adc09ace43989aa928fa9a9588419a7d7b9d9a79d8fc9a67f3379a43ff869a01934899ba47d099b7a33f995d02aa995be1e1995097ba99487aa8
  | 7, 18 => 0xab1c1876ab141e4aab1250acab0e0fa3aafe8288aadb85f3aab8de38aaaa4cddaa9b79a9aa918118aa6e8fe7aa6547cdaa452991aa0163e3a9dbad5ca9bbb7c3a99ef500a9925c3da9887bcca987160ea9744f92a930a090a927f774a8eb5723a8cd2faea8ca7341a89c906ba89b05bfa89a1b07a8866956a82ed5cca826a19ea82101fba81ce379a7c8dcf2a7c38a13a7153f15a70aed3fa6f77aefa6f27d8ea6bea662a697cd48a6964205a6768364a6292ecca5f1ecc4a5ef34eaa58d63cca56961e6a53f8738a50d5bbea4d4300ea4d35194a4900469a44dcee1a4234630a406231da404d723a3c7f93da3b74bbea34a1e4ca33be304a304b735a2a47072
  | 7, 19 => 0xb40748eeb3ffe0c5b3aebd22b3686ebfb35a2bf3b341a868b334208fb3162dc0b2bcfba5b2a359d7b28f99edb28e70d0b24a1316b246a08cb2466a4cb23ccd8fb1e9f931b1a60c98b1838f47b177d426b176d427b171e4e0b165918ab0f3df0ab0e9a2f8b0c57697b086c2b3b0621298b05f3adcb044ba39b03b1c5fafd5efccafcf6e61afbe655dafb5dacfaf9eea97af9173f6af552038af196d51aef64097aeb8f7e5aeacd1bbae7c8ff5ae7a07f8ae762809ae58c01fae448bcfae0c6870adf95653adf6097badbb5be8ad4fc582ad3d93c1ad13ee5aad09eef0acebc603acddd889acb391a9ac9e9b95ac9defa9abbb61dfab63b88cab5d2e1cab377bdc
  | 7, 20 => 0xbae435a9badf09b7baad25abba721bc7ba606b29ba0cfb48ba04d7dbba004ba2b9e99debb9e2540cb9c476c0b9a82248b97a58bbb9720104b95c1f28b954389eb9369238b8cf998fb8b8baf5b8ad606fb8997bc3b8879f7eb87f0377b867cf20b850fbe2b82ebfcdb809b3d4b80431b8b7f96484b7eb87e9b7d3b0e4b7c1e9f1b7a8f6efb79d59b0b79143fdb7901f62b785345db758a4ccb6d59dc0b6cf96beb6c7113fb6c2e426b6a9ab77b675ad37b6622457b6468ad3b64186c5b6358400b5ff4747b5e1844eb581834bb5737b2bb55eea9fb558942eb533f09fb52bb7ccb4c08736b4b27f72b4734b87b46b6fb3b46a988ab4603763b413d836b40a363c
  | 7, 21 => 0xc58dfe2bc5825014c57fd30dc532c1fdc51c6308c50fba8ac4f17c22c4cca2acc4c59645c4b98e87c4828b8bc46e9559c45b15b3c44fb3e0c4076ef9c405f0aac3e5b604c3e00f3fc3c143e6c3bd0207c35d868cc2d317e5c2bf3383c2a56e5cc245b8f5c2085c6fc191dab5c18d7171c18ac36bc159350cc157bd32c0f87e5ec0eb8503c0e7a473c0e46e0dc093a4c1c088584ac06f018dc0324461c02871dec0178e5dbfad3a07bf8fc338beaa4635bea8933abe38e2a8be05b1b9bdd67ff4bdcd0c10bd5c6ceabd54d102bd26a352bcbe7409bc885194bc7850d3bc3b9256bc242858bc1d1430bba8b75ebb9f5d81bb7e3a56bb6bf353bb48f462bb37a523
  | 7, 22 => 0xcf73c5f6cf5eaabbcf2707bccee27a34cec07d71ce8368cace43ae61ce4058d3ce113cf6cdefb0f9cdc8ba32cda1149fcd3ae17accffafb3ccf40ad9cc86101fcc67d89bcc5e9a47cc5c5391cc1edf3acc0b3171cbe85125cb7d8f0bcb7c3922cb5012d4cae7dc61cac188fccabe2c2bca5c2e9cca5a23e2ca546425ca285eb4c9c45eccc9adb7b2c98e47ffc96e9684c932e57dc91fbe5dc918fa9ec8f98b0cc8c9026fc88bdcdec85246a6c81b12f1c7fc285cc7e93d08c7d827a3c79e44c6c796669ac76ab8eac75c52b8c746e14dc72fa268c72a8082c722d832c722c4afc708d5a6c6f2e5cac6d90c65c64c00a3c640aeaac62abf24c62a8d91c5d7cc46
  | 7, 23 => 0xd7dc7141d79f52b5d7899138d7809995d7806269d7781e3dd74112a8d73f0427d734ab98d732ea92d6fafcddd6e7a459d6bc1690d6b0802ad6a4388cd698d3ddd669bb3cd64732f5d6350c3fd61a4d78d5f21c86d5d51448d5a576d8d57fac65d57f7a4cd5484081d5443201d51f7162d51d4f6ed5092c8ed4f8efd6d4e3be7bd4de78f7d45e380ed43a869fd438ecc3d430d163d41e742ed41890d1d4152a35d3ff0dd7d3d505ffd3c51035d3921646d36ae462d35f5289d342b7c3d2f274dfd2d4b27bd271ba71d257e8b9d1c7e360d1bac628d1b988ced1adc1ced17225bbd11415f4d10ff778d0b2fbe9d092986ed0670528d05bd242cfbacc1fcf9edfad
  | 7, 24 => 0xe0783363e03fe6bae02d5405e010dfbae00d90b2dfe94487dfce5343dfbf5008dfb96348df99d6a4df5de049df51b9fedf4ac80fdf0554ccdeeb28eddedfda73ded551a2de9a374bde89313ede8035ecde786353de53bb01de49630fde27f28eddff65f2dd9fe76fdd8fb99fdd22f5f6dd13c356dd06e3d7dca985b1dc7a461adc633736dc47429bdc3a310bdbfc6670dba0175fdb94eee6db61cf48db3dab48db27b5cbdabfe321da868036da7ab10fda61dd2cda5606efda551605da50817dda4f6143da34e9b4d9ef6694d9e0ee8ed99f0ae4d984ba31d96c09f3d95bb36bd94804e8d8fe4c15d8f56457d8910bcbd880d1e8d87d7c81d841a5abd83e9696
  | 7, 25 => 0xe8df33d4e8d96715e8ce8d80e8bab8e2e881f5cbe854581de8538ae5e8336057e818f2fae7ec0e6ae7deeac6e7ce4f75e7baf5ffe7a7b2fee7578fa9e75621b1e6e489dbe69551c9e6929aa0e6341ff9e62b425de626c786e5f2c308e5465ba0e529538ce50d3a86e4e40a1fe4a63fcce4966ad9e4930f01e48f5f95e46f7636e466500be44e9058e42ad462e414a759e40d1f0ae3be56abe38f2d78e3764d97e30df211e2d1c9bae2c0314fe2b50a36e29df188e259f54be2435519e20b1b97e1e4d452e1caefd9e1c04b04e1b9431ae1abb9bde18f7b56e178769ee173acfee1730888e150abc4e12ddecce1284933e102d44ae0ab69b0e0a8f70ee07f591b
  | 7, 26 => 0xf1bbfcddf1aef297f18668c1f1195156f0ddb18af0be3d76f09b91cef0857a5ff07b02c5f071128bf0666687f05897d3f0564861f04f03a7f047ce9cf01156c3efaeb364efa703a7ef7db586ef57b8faef335fc1ef015542ef0056b8eee479c7ee803053ee2ae944ee12c54dee091011ed8d83bded779183ed6973f8ed691ce4ed580631ed2d3eceed26731fecf958ccec99ef6dec7da42fec452a34ebfd1c1cebe8a748eb9651bfeb9304d6eb80d15beb7e1f2aeb584f55eb2cdabeeb222eefeadc87a5ead78333eac36ef1eaafa4b9eaa78c21ea90d0f0ea8b3a97ea6a2fdcea5edef2ea181b8bea0101ffe9a4ea40e9a376e3e9930acde97494e8e935373a
  | 7, 27 => 0xfc697111fc6939e5fc485e58fc41aa09fc2978a8fbc7748afbc60337fb88fb78fb7e7c6afb3e6e67fb2abd33fafeec60faea6e76faac740bfa9321d7fa546e3bfa504f7afa4e962df9c44b15f98d80d1f989d721f91c22e6f848f742f8272205f821a1bdf8037aa5f7f54a0af7c46fa3f7813a1af760f6a9f75b3d8ef6b0d286f69b49fef67a3bf7f6782e31f65e2a99f654bea4f61649e1f60f6f16f60c94a5f5e05daef56ca178f55470a7f542c7dcf4fa9005f4f17eb3f4c930adf4b303e2f4a423e9f4a1f9dcf4329316f4037259f3f82decf3d19ff8f396896af3733036f34b2419f311152cf2c6f385f2be98a0f2945584f27e8dc9f25261f5f238c863
  | 7, 28 => 0xffff0634fffea3a6ffd17f63ffbe385cffbd4d89ff9838c8ff86098aff7f6c7fff640b3dff63888bff3d1588ff1f3ecefe971ab2fe813061fe7e7e7afe6b4daffe50eb1bfe47cdabfe24198cfde47742fd90ee05fd6a713ffd676c26fd00d541fcaa14ddfc8bca0cfc7614e9
  | 8, 0 => 0x1983ef5b195241561917953718ed5c0818b98c20178028051741648716c885cc167ebc1d167506e1147be17a140ddc32134220d9133606d912d88d17126f593f122bc8a9117fcfcb1101c9f510dfc44d109989db106f5f360fb8102d0f970d4b0eb2ba8a0ea161b30de1f81f0db6ae630db3a33c0d359d660d31a8270cf6d6570cd4669f0cd29d6b0cc838990cc27f900c5bdf350c11c00d0bedd9ed0bacb27f0b8bbf6b0b203b970ae68dfb0a4a180909efeca509d69a7109c8d28f07f0d0240790ca2a07852a5a0769545207540f080626d89104be9b5d0451cc9a0402104d03e572760396e73d02f5fddb01c0cf2f019bcd0d01737d88011dc73700f26ece
  | 8, 1 => 0x36aa15773661bf2535efa54335db23933582615735672767352b3a5934d1c21a340528fa33e83ed833dbc03533c0c90033ac494933833edf33513a6032c96d1e3265f79931dfadd331b30d7c315f0dca30b17a1b30a941482ff1212a2ee5f83b2eb1aa0b2dbb214e2d6782ad2cf45da32b7a0cc62b5379482b3beed92b384c952ad2a9b42a5066c527a4a97826dddbc7268e2ccc25e008592563fe192547379b24f1d90e241a19e723a42b1a2238b79e2232fccd21f40ce021d460ea20bd10b41dbf2e791da0f8bb1d43fbd41d3ebfa81d22f2e51d0c61251cc1ea541c7f660e1c4478291c3bd1d81c1160c61c02e4e51b9b06e31ad3e37a1a51558f19959b0d
  | 8, 2 => 0x50a840dd509cfade4fed6a864fc5f4ae4eb1e7524def43ed4dcff4e94d2e4be94cfebf194c8d80f44be20cd84bba97004b8b4c2a4b43cfa04b0d465449dfd61949c137dd490e14d748be36e947e56217479c68b6479295b946d9577146cd9c5045d1eda145c5716345a5e8304541e848452bb7f6449d41de43fdcee443cfd02243cc419643cb072843a4cbbe438a0115436b49e542ed440f42a809fe414c6349412582f040b9cff8409e34a4408d4406400015073ff1a89f3fd89f2f3fc0243e3f521ef63eca17bc3e22f7d83da2639c3d88f5423d41059b3d0bb5b13d084ce73ce7d84a3c8ae61d3c79d3023bec8b093bcc4b8e3b9517d93a4a87f9392a1219
  | 8, 3 => 0x705b213270519bba70227bd6700149d46f36b6b86ef5db166ec8ad956ea16f056e3ca8b56d97aec66d42739e6cd46e566c96dad26bf88c416bf5ec266b3d020a6afb3f026ad542766a314b076a0e5a8069904ec96986998d6952e2d9690b0d3968e6a66067360e8c6716b47367108e526640f86d660e5a6c6608c413651094496438425e63ff7f4763e020e4621b7fc5611f6657604bbc7e6013f4555fecffb25ebd6c475e4f53365e471a635c6c86d75c5597f65b1760205a9a336259a57c0a563d6c9d563a3637560409b2555e780a552f3dc753fe5b6453fc1e2653ad13b6532b31af52c6dafb52b2351452652dd552377d0751529dc45123e01950c1bb7d
  | 8, 4 => 0x8b9a7c8c8b3625d88b1d15ca8b02f43889941c668969c35588c8f86088c3fb858899f1fd881c49d6877f470c86f6470986ac8c48861b4d8585db428985b3ccb1859d96c684fccbd184d2c17584135e958402ce3783b31a7d83199136824f20f6824ebd76813e6f7280b185228077f719804dee4d80067e947f82a65d7f1e4fa97e2a903d7dd7bdf57dc3c7c37db0481d7c42909f7c3a52057b7c8fb07af98ef17ac297f57a5bb7ea79fc07f679e8d72b7985c0977937382478e4f5a2779b444e76cf8eee76b73a477651891876374ac775b7bbb0759045d8740279ad73f742fa73be14ec73a4843a739f2b3973793d2471801e44712a2db970e422b0706ffaba
  | 8, 5 => 0xa5ef21d7a5c5513da59a5c9ea4c92733a451de4ea404d723a3d3d878a3ac4ce7a2729855a184c90da0bdc985a08ce91fa05927dda039bc459e9b8e0a9e626cf09e34edaf9df24a1a9deb9d439de491ff9dc6e8679d3b975e9c4dfd449c26fc249c0a3ca09b87d20b9b237b579b2022439b0e75849a7af97c993e76f198a7fe4398a6ec6897de63a897a2ad88979476b89790a9e0977c745d97181da996f519d99668f5c095feb81b95cb9afe958aec4594ea215094dbd1b49492ddb29406f9df93a06ffc923c7675917f8e97913e368f90dec3a290970119909436918f95124e8f66a91b8f0252678ed4acb68ea1b5b78e9d72eb8e3118c78d452c7b8c27a784
  | 8, 6 => 0xc242cba7c2157f87c18ac36bc1522335c11b76cfc0edcc81c09467eac08ae272c026c9e4bf942fc8be05b1b9bd95ab3dbd880469bd87abe3bcc7244bbb553d6fbab4727aba11faf3b96ac126b9653685b940c30cb8db3bf4b8b93da7b806c79fb7a61d85b7794bf6b6c414e4b5e0fc76b535655eb401a675b399a266b25ec8e9b1f1f8aeb19e29acb158ad0fb14a7c74b0b62913b0b06ff8b0316723af8e44b8af7aafbbaf359018af1d0a4eae5dd3faae46b11dae08364cad1f9a1caba7945fab858806ab042501a9bb98f1a99d0106a9536d8da91c00b9a8fc3611a8f48ae1a8aceb64a888922ba8558922a7787976a6bea662a64e8b36a643b4c5a61c3eed
  | 8, 7 => 0xe183f5d5e03fa7b4df0b1436deae0fc1dbe0235adb747efcdae1e332dabcacbbdab6ff36da70651bda025fd3d9e2caf7d99ad6ebd963f390d7c3a15ed749a837d71460e3d6a4388cd69e5019d676da41d6363344d58f793dd544585fd4c65289d3f12e28d304bc80d2c7c583d2b37aa2d277431ed271ba71d175aa0ed118e234d111535acff609b7cee4c42bcedaf033ceca0d03ce63f497cd79adfbcd52d7cdcb78c448cad7f953ca94fea2ca93785dca8c625dca1e5d15c9ad816cc98e47ffc972257ac92fe007c90dcec6c88323f1c87c4895c7fd48dcc7abb727c76b3ee8c75b6fd1c6579413c629c73fc58557c3c492f2f4c3753fb4c3101f35c2d474bf
  | 8, 8 => 0xfbcfa734fb3c38d9fb1f7172f8efc2edf87f3071f8037aa5f779aaaaf75ba0adf6b22f67f593f6c5f4ed8e48f4da989ff4b6683ef46969daf452118af42e45c1f3b2e47ff36e4cfcf1de1c4af1dccc71f179c596f0ef3257f0715766f0522384f02aadacef2e9b0feeb98278ee9a4055ee18b783edacebaced6973f8ed1325f4eccf062fec4ae460ebf3dd49ebeba476ebe13684eb6b0ca8eb5bd121eb5881baeb406b8feacf38b1eac36ef1eab31fb4e9f6ba3be9877a69e95ac8b5e892c0b4e78c552be72b167be6c3db03e6918e0be68136c5e62388c3e5856fa9e5563db7e50d18f3e2a22ed1e286305de27df1c3e2760958e2182b15e1c02f6ee1b11c47
  | 8, 9 => 0xffcabaaeffb3f673ff652815feceb7ccfebb539efdf7bd66fdf4a2a0fd76da79fcd4c3e5fc327fb3
  | 9, 0 => 0xfe971ab2f9554771f92dd199eab44034c708d5a6c68acfd0c43bc065c0a94172ba47a138b91fed18b749d50ab158ad0fa0e187959437159c8ff96af68f8b65ae8302b3d669904ec962a89ff75d017f514e31041e44efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf17a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6ea28a2102802004350c020c0c000000c0710143584204124018cb084081c80200000c902880b88c0a1807200801885050c303eaa1aa21028031c35544205005b82a81409200000003200a202000006810a404004350c214c0312c22828620080000314c42020023060810607d5460d52050061ac228286200b75180588140100000649904040043544430c000000000000010010d4308430086a18a210280315460d5205006386c90203200800003200e202ec21a0b218800002100e048c03aa8628840a00a14d815412400
  | 1 => 0x501c4040021548434c0000a202c40980c74d4510814010021a04024607c43648103900788c0a180520080055214123008cb084082480200000c903880b88c0a1809200f11815250c401000006400c4040061148434c01b2c210207200f610d0590c401cab08408248021e360550490032ac210207200800000180a2020002a428146000015485038c03b28602c86a00000002400e202e2102070248020000104324808000002203101000152100a3008c3086a902803c456081435004008681007181f119520412401
  | 2 => 0x1b240824602000000000000c00000000508180118204123010023264824600002050d018c0400428aa09180435842040e4010f2306a902802006210d210c010a8c1aa40a0080085450c9300003088a1926011c36481039004008c192421800000803812303e228286a18802000008521080ba886a8840a00801444350c3006ca188a102803d943016435004002a90a051800001905885300e21b24082480200460d5214c00004281c091803658420412401c222a6a902803d94311420500400c221809180000851540e300
  | 3 => 0x1026a90a6020000000320408000001407100000000000000000232a29026020043544204c040000228649018000602812300000006a10a4000035544204c04006c90a071808000025012203003284081c602001540a038c00006c0aa09180800d815412300001322a81c600006110d038c0400000100710180000454852000000005024406000014843480c000002c40900800005050c2030021a0501c600006110d028c000000190421000000002802203000000001c204000000021440800000006208100000000c5102
  | 4 => 0x4201c400002050d048c04008682c861808000042484200000000000c2040043416204c040086288409808001a5050c3010022a8a01c602000001502880c008c90207180800810180e301003084081c6020045514324c00000302c861800000043412203000b20b1026020045544204c04000010809100001592050c301002326a902602000001643480400c421a031800000a03812300000140702460200460d5204c04006a288409808010d4300a30000302a621260200000550288000000000090818018420412301
  | 5 => 0x31086824600006110d048c04000000064881000002140e2000000086908400006210d430c00008680c0518000000215092000021a0b2186000015485048c040000180041018008545481301002326a024602000000003840c0000000000008018435481301000008681c406006210d314c00002c82c629800010d01812300000aa070246000036514204c04000010805100000004350c20300290a221a6020061141430c04000028886100001154500e300000000b10a4020020485038c040000000050810000603812300
  | 6 => 0x8a1924000046485048c0000c222a64980001582050d3010000042824400006150c028c00000028a861000019443406301000140b2186000065081018c04000010a05100001944340a300000b26a024600000010c02080c00000004208100000434852000028286a18602000180a048c0400ca90209180801844340a30100102070246020046055038c0000c2a18091800000035485200000344081c602000000602880000ca81c0918000158204c53010020a050246000046485048c04006a9a8409808000034484202
  | 7 => 0x21a0301c6020020515314c0400c0a1807180800990590d30100310a2a1a6000020514214c04000021a04101800d9154123000021a8600c602000000a048800006c82c40980800d92040e301001b2428246020016416324c00000021a05101800d92140e3000000004024406004340a048c0000ca90207180800000540a200000002a814406001640e048c0000c6a1207180800812141230100310a6a0a6000046481018c04002c82c8698080085058813010020a2a824600006250d430c0400c4a82861808015820505301
  | 8 => 0x1320b21a6000045514204c04000022842900001852040e301002306a90a6020046016204c0400628aa07180000190590d300000aa050246000043016434c00008c9920318080119350813010021a82a186000026455048c0400c421a07180800190590530100302a4a18602000010002080c000021a01101801845250d30100218a421a6020006416314c04004281c09180800590590d30000232408246020020406048c04008a82c4098080114510813010000007024406000010102080c00429aa409808000605881301
  | 9 => 0x3108680c6020046149314c0000a4a8886980000d921412300000004a01c4060062115314c000003014071800011932412301003088681c60000354d4048c0400c421a07180000c50280e300003108a98a6020060514324c040086288869800010c5210d300001b28a01c600000001402880c00c0a1803180800594500e3000021a0501c602000000032040c006281c09180000590590c3000000062a18400006110d048c000086a180518080000500c9203000344082460200000c130080c006c902031808010d03812301
  | 10 => 0x8621a40600068d5204c0400ca21a0518080185204123010031a8281c6000051416204c04000d22840980801854350c300001322a8246000063505038c04000012a07101800000280e203000000b18a400006210d048c0400c2a1a86180800002500620000102a221a6020020416214c04000012a091018010d0180a3010031086a0a600006050c028c04002c82c849800018445481301000008610a4000043406048c0400c0a18091808000042084200001aa6a0246000000016414800000021842100000d505881301
  | 11 => 0x21a8a192600006510d018c00000002464901001182040e3010031a8481c600000014042480c000028086901801894350c30000310a2a1a60200000c921080000002180910000000244c42020000082a18400003140a048c00002c82c82980000190590d3010000064192404000010d430800008c9a80918000184454c93010030886a1860000000c932080c0086228071800010d0281230100000429904000052144434c00000029086900000d951481301000320b10a6020021455048c040040a1a861808000003812200
  | 12 => 0x2186a0246000043545430c00000301c09180801845250d300002326281460000434c5430c000040a1a4298080115354813010020a070246000043144434c04008c102031808011932406300001b28a01c60200464c5028c04008c98a09180001191540e3000021a0301c600000000042040c008c98a091808010d43006300003028610a602002050d038c0400a2a90869800010c0590d301002188a1026020051548434c04000002c4290000085450813010021a8610a6020000006048800000010a649000000021508200
  | 13 => 0x868244020000081314804000021a86100800002050520100000a210240200001150388040000000600818000020406201000006a024400000000002040c00000008688180000454c5200000008281c40000000812148040000102869008000043006200000000501c40200000164348000000192031010000042508203000008a1824060052544434c04004c8aa07180801192140e3000021a0702460000000c102080c00030140718080081454853010030a8601c600000010140080c008281407180001192140e301
  | 14 => 0xa221a400000000032440c000022a4090080000000c8100000000301c4020000095048804000021a05100000000000e100000006a8244020000109048800000018a05100000001540e200000008681440200000c5038804000010a071008000053105200000006a024402000000043040c0000014091008000003812201000008680c4020000095048800000000c07100000004300e201000008601c4000000016424804000021a091000000042406200000006a90a40200000d504880c0000282861008000031412200
  | 15 => 0xb192400000010502880000002928290080000058c92010000086014400000000042440c000018a07101000003440a202000008600c4020000115214804000000001081800004141220000000408244020000095038804000021a829008000043012201000008481c402000011403880c000029262900800005210d2010000040a184020000095038800000022a629008000051481201000004081c40200001142148040000218071018000021412201000008a992400000011403880000001aa09100000005110d201
  | 16 => 0x86014402000000004840000002120310080000414122010000000200206000010c214804000019207100000004340e20100000a2992400000000602880400000aa07100800004300a203000002a82440200001150388000000000860800000000006100000006481c40200000d421480400000008088180000454c920100000a4a0a400000014543080400000aa091000000001812201000006a102402000009103880800000000508000000450c5200000006a9024020000114204804000022807100800000590c200
  | 17 => 0x64824400000010d018800000002c6290080000324122010000086a0a40000000c901880000002928610000000434c9200000000b2124000000016414804000021282900000005310920000000a621240200000002104000000292861008000042412201000006480c4020000105324800000020a0710080000524c52000000062814402000010d038800000021809101800003240e20300000628244020000109038800000029286900800004140a201000008481c40600000c50388000000228629008000053509201
  | 18 => 0xa2992402000010d314804000028a8490080000424c52000000086a1240200000c50288080000192629000000000009103000004281c404000010d324804000000060881800005350520100000a4a1a400000014d424800000000084080000001440a202000008690a40200001454348040000228649008000000085100000006a02440600000d0028808000002c86100800002140a202000008a81c406000014543480000001920910180000434c52000000084824406000014c414804000021a849000000053505200
  | 19 => 0x19220000000000484040000000648808000000081101000000018a2000000000314404000000005080800000010c101000000020a20200000004344000000000030808000000105100000000021a202000000021440400000000708080000001091000000000212202000014542480000000a207101000005250c203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x701b068190600b05c0d05815050130480b0441003c0e0340c02c0a0240801c06014040000300801
  | 5, 1 => 0xcc32060310c0040a42f0b82d0b00302c2b0a8290a01e09c260942408c09088090842007c1e04c1d
  | 5, 2 => 0x108410f4400fc180081d09c16094250f800094240f4030243c0c03b0e8390e0090dc360243500c34
  | 5, 3 => 0xfc090a4161282e1404f1384d0244c0a01402c070084b12849120471182504c151142d1101810c18
  | 5, 4 => 0x1642c160570945601c03154090245414c520bc4c04c51
  | 6, 0 => 0x1cc721c4701bc251b86d060131b06b1a8691a0671986504c6418c621841d1805f1785d1205c16c5a
  | 6, 1 => 0x1f08721885210832087e18c791b081024801fc7e1f4761f07b1e87918c781dc761d4741c06302c09
  | 6, 2 => 0x2c9c26c9a26498024970246b25895250930fc92244901788f2388d2308b1b48a22425220701b47c
  | 6, 3 => 0x198ae2b4090b0ac2acaa2a4091f01d2a0a70247c298a5290a31f0a2284482809f0244618c9e1809d
  | 6, 4 => 0x1f0702e0b71e4b60f4822d47c1f0b4188b3098702c80b2c4281e8892c07e0a076288af26c6b24ca1
  | 6, 5 => 0x31cc6314c402cc3308c11b4c02fc6a18c8d0249b2a409074632f8612f4bc1b4bb284801b4ba2e49f
  | 6, 6 => 0x34c61220a9348a62dc1d344933409b284cf33826274cd178a12a0cc32c8e194ab328c93209f0247c
  | 6, 7 => 0x398e5390e31f0e23845e380df378a6374dc2f47e36cda364d81c02635c8e2646a24ca72f0d6354d4
  | 6, 8 => 0x1c8d4284f2024f1350bd1e8f01f8591f0cd2f8ef024ee3b43f200ec3ac7e3a8e9220e81e4282fce7
  | 6, 9 => 0x3f0ef02cfb024fa218f93e0853dc6824ccf2a06d060d1024a534493330f623ca23d47c3d02c3cc93
  | 6, 10 => 0x391094206d41ca83bd0621480234e51a09b4150440cf9209024049b28500284143bcd83fcfe3f468
  | 6, 11 => 0x44890444801f0bd390ec4406343ca52100943860434613810c42c7c024e818c09428a02349317860
  | 6, 12 => 0x2842518c5e3bd1845c802848d458a92043d2c89b1e915184f9024782a0092011425113234633a0a1
  | 6, 13 => 0x2f4a54909b48c0948863188bd4847c4806a47c7e3711e474fc2851c0491b3b0ef468f7464db1a4ef
  | 6, 14 => 0xfc094b88618ca02950b1f11836d2d4592c1f92b0252a1f5294a0a1024823ad271d9044988018d25
  | 6, 15 => 0x40c9b1c07c4e0934dc8818d3632c704d5342849331d334c9314446b1b40b328b2284094c12f45cc5
  | 6, 16 => 0x390ea5040918c5e381404fc680248d024a13453e3713d27d3c4ec5e1a40b264a13053a0b06324d39
  | 6, 17 => 0x218b14113751080024091c49b1c0843f07a2845d1847d20125371313a0ed1f8611f0a118d4317d42
  | 6, 18 => 0x118c625d4918d1b18cef5206d2848f26c2651c7e010b13442643cbc518eb514820b0791c0931c870
  | 6, 19 => 0x418852391b0a86354d52545001a07c4fd5053d4e344ab1f07a534091843329080220485314b1a94a
  | 6, 20 => 0x1f0b02c55d5715b2a0093b15a18cd121959194685609b1c15729861558931a955550b11c06334493
  | 6, 21 => 0x335660248045965591631e4c61f8132acaf2847c1f1032dd621f1615815f18c3d578822842817828
  | 6, 22 => 0x5bcb13bc7e1f096370db5b96d5b0091c16b5a863234093ad1e34ca10256904c7c24d68550f659ca1
  | 6, 23 => 0x284091d8805d12c49931411031a41a28470539732a49b1e8bf5c8ea1f463200683e43f5c5235c152
  | 6, 24 => 0x348a51895d36c7c18577219760e14459863538934dc0b1b5750fca1074ec284781a8a10247c18cb7
  | 6, 25 => 0x284614997f1f97e1817d34ccd024f626d542853a238093d17c5ec6326c931f17a19979351781cc72
  | 6, 26 => 0x61cb11e496619851988240584284f15c18326c6b550933e476265086088f239392a1811f18004c7c
  | 6, 27 => 0x2d58a200092003d420c63b1542c5651e8993bd6109963024466257e26caa2bd0827cd157d88478eb
  | 6, 28 => 0x18c883054e3d840204d22fd912a19061461550d163d8e5115d231170b06a47cbd1898d2018c62c6b
  | 6, 29 => 0x3bc091b82666c093b07c668902c493664b11f0091a59865d1e6590329921655941b4d158193648c4
  | 6, 30 => 0x689a124da01151f4d5664619f6787e285160fca1200821a8b76740b27ca63598c620ef0240967130
  | 6, 31 => 0x2980918c636990e2856e0243618c9618da50a0f62a09b024131d8806908e5840968c6845cc518ccf
  | 6, 32 => 0x288840256e4d4706b45e3a93602468345ac6adaa321a94b0f9219a84c0bd40cf126da704c80498bc
  | 6, 33 => 0x19624c46201436b930
  | 7, 0 => 0x6f4b16f4606ed6e6f0a16d4696edba1a1b96e0636ddb66d4b1175b46cdb236db10d9606c1af178a1
  | 7, 1 => 0x1a43f1f5c9178c85b9c871d601adba719bb0245d715c470dbb709c1701bf6f8df18cb2178b26f009
  | 7, 2 => 0x2c4a118c632c809024c8739cd2a09b025cd73009594a87309b581821f8b1025cb6b47d705823c5ca
  | 7, 3 => 0x77d6077953775dc025b6739d71f1db768bc204a8765d875dd6755d4739d37489b205d1741cf714bd
  | 7, 4 => 0x741827a4db175ce6bde8705e7705e66ec7d319e5728c62042c731ca18c095801d791e370de2785e0
  | 7, 5 => 0x6e1c41ddb71a1af024687b87d26c5e7b5ec749601785e7385d2c8a1714bd6d1dd7ade77a98576c61
  | 7, 6 => 0x4a9d97a85e7d0f62c88a7cc813185d1a1ce7c8813180b725f11a5757c05e7bdc058175025cf40de1
  | 7, 7 => 0x25b8285b17e8092f5d57307d78dcd7a9da7e5e87e05e750a1205d67dc1a02481178097d9f52c9e4
  | 7, 8 => 0x2c46379dcc02e038080980409801ff18c5e7f87e7f45e609e77f05d790b23d9ce6fc091887c7ec90
  | 7, 9 => 0x2481319b581cb20fdf76c00981a0574d82789bc8109b204f61787c7005e7287918dbb7e8a10245d
  | 7, 10 => 0xfca12c86983009780df82c5e6bcbd18e0a6da09024811808161463821d06f5cc825f582182179e4
  | 7, 11 => 0x84e12205c758211725bb77e102c4b26085e0b1822060f81df3025d683809754bd750096ee026d60d
  | 7, 12 => 0x1a6088645d024621f20f0249b825d18618e1f9f879e1779c9b85a083d9af206153187e4aa14204f6
  | 7, 13 => 0x84c7e2c616799b387809875822f46b341f2025da1f5bd6f4a17cdc12061c3186286c7d6ee1a6d5bd
  | 7, 14 => 0x7cc818140b1f1db6ea090246918c7c02621881f56c4818261f7d609476121b1b51789b1f1f4025f3
  | 7, 15 => 0x580f67200926d82024a1820bc318097c1fc5d45e778b28905e025de88e076c87c6c9bd8885e20616
  | 7, 16 => 0x175b8820db204a1860772c8c88a1c189dc1366267908a1fa19026251f8097be010260b6f4096edfe
  | 7, 17 => 0x8622a6d5cd1f85d7346c3d9e08a5ce17603581bd07602178c6739ba7ce1f5b9bb7ec8173e0f78dc1
  | 7, 18 => 0x3d9d289daf859de2c4098b5d450a2d18dbd7e85e8b1ce582098ae228a9db18a008205d175c16cc26
  | 7, 19 => 0x8007e1f87c284d96c0b1178b16ec5d8c1bb79e0a8bc5d8b87c2845d7a222789cd724f649cb25b9f2
  | 7, 20 => 0x2c9eb1f0b2024b10a2015ba318be2b76836739ae72dcc4a89b79c3f18c616e0a858009364b202616
  | 7, 21 => 0x889af6c82c84db32047d5516e2c8b2581f218232810b16f47c738092c8091f5603d8c617860789b7
  | 7, 22 => 0x5b87d735c602463752368d609284a1025f373c09189851de347512a204b21a47c6b4091a1ea8ccb1
  | 7, 23 => 0x8e4b2845e7025f72f05e1b0bd7b07c808817ea318e2121f8a11a2376eca11f0b176de4175b7785ba
  | 7, 24 => 0x247c178b22c5858be3c205df2c9d581560894630263b7345e7e23a5f5fa874b1730637640972409
  | 7, 25 => 0x25f3811cb8f86375c096bc7e789cd8f4bd024bd1a469885756b87e60a15321db5b9ff0fdb7204a1
  | 7, 26 => 0x904f65b9d42f0098595426e408fcdb1f4a16c4b20241d60a3c54cd02c86272542845bf2c62a6edf3
  | 7, 27 => 0x8bdd3025d1639e740db380e07285f48085e205dd1f2126fca36e1bb285fb8b4632c82c7e8091785d
  | 7, 28 => 0x6d4db18dec7016579dcc2c4146f5ae024bd5b8d18de43724a3178a17007c6c80b909de8156e02c5d
  | 7, 29 => 0x8fc5e778b218c09845df6ddbb26d828c1e01f0692f47e582441f1ef59463581f0319ca2c5fe7245e
  | 7, 30 => 0x87c5e731ca7cc096ed8e8f2466bde375de2025da54d546c8817545e915db831bd7592a0263d5b9cf
  | 7, 31 => 0x705c58200918c7e751608c87c179b2026427d05d6bdb61f9bf715e7730815807d6f47e320a17e87d
  | 7, 32 => 0x7cc5e2c503785c01f1e17c9608ccbc1a4810685d786272c5cd40dd475d03870a15b9f58720086213
  | 7, 33 => 0x286153d8097661604cb28f0a176c5e1f603285de808097f8631f1d3765c177dcb815fe6c5ef7e9ca
  | 7, 34 => 0x25b42c9b72c9cc73a48755da76c637c9b61745d581d48d1e76c9d41fa2b6d0b291e248663e1f224
  | 7, 35 => 0x739ea2c5cc024bc2c5bb7024a1741d2c9f46e0f61ae0079dbd7a1c92c89b924096d85e20554204f6
  | 7, 36 => 0x3d9ce28d65908636c809024a1026088c9bd205e21f0f69324b2847c7b23f26d8e782011aa0c1f409
  | 7, 37 => 0x80e3b6ee4e7aca17fddb1f009474b26bdce1f20c615d57764d6087e2c9d0875fe205b82c45e18cdb
  | 7, 38 => 0x849bf2c80971c637a5de26c7c536166f1c15b8636e86172081739fa70c3f6e07d6ca4f79e0f37c5d
  | 7, 39 => 0x8ddc16d582204b2715cf1f0b285a0e825b8942087362a608c6731b60a2321823384c099185e58208
  | 7, 40 => 0x609b17ae152049b7d87c7d89b2c9b536de38c46b285cc2c4b2814d9204818c1557a5cb6d05e7187c
  | 7, 41 => 0x791b91f9f3789f37d1dd18c696d2136bca1875606ee151f0691ac63345c173a1c6c9b577a0e40dd3
  | 7, 42 => 0x2c45d821ef729f3891c001221864696e0a1945e873a3a345be026096d8b17d9ae6f881824c6025d9
  | 7, 43 => 0x24bd18e09474813205e2c85d730a1731b81a47e824bd6f605861ec026301b1fe17860609ce1f64c
  | 7, 44 => 0xfdb6318816cd1d7ed542c8817343318e2a77c818da0c8887e7a86b6d618179be1f96e1f46394809
  | 7, 45 => 0x899ba70ddb025b56fe5379c7c2c8a17f0632c9af735af6d9f35cde8724093d8bd5b9c92046918cf6
  | 7, 46 => 0x25f6609e6724b173632174621f06151cf602c7e5b88126c2c7ddf3745cf178db318bc774096e1bb
  | 7, 47 => 0x769bb8a87c5b9bd175608fe09844631a5da28463935d3955d486c818f8bd724bc3d8636edf26ca54
  | 7, 48 => 0x1a4b2026338aa227c9cc0248195dd45b9b27c9ea1f24002608178f670c095b9bb958287cc094a96e
  | 7, 49 => 0x7387c9645e805d11b009854db6d9b3719d426e3283a5879e135b80976df3364b293c9b5806371dfa
  | 7, 50 => 0x284626f5e2595bb8e9e17d9037365a1f9b52298e024b218e266f5d48c45e6f07e2a1d4024771f1b6
  | 7, 51 => 0x80e5b825cc821da7387c285b15b869024df639e97245d80cb254dc9509d1182181b1545821d2bc63
  | 7, 52 => 0x26db773dc91f5b7889bd8fa497c24928409825cb8d1b218ca173d603d9ce50a3902481179f32c5ea
  | 7, 53 => 0x28cb27d481179af18e1620609286395086376e5c2c5c971560746152ca4c8da37581602060728575
  | 7, 54 => 0x3da12934b1780f61f07d725fb0985d979e718e266e8a81822c1885e87dc42065d075dd1f5b2285c1
  | 7, 55 => 0x1f16e2f47c1f05d3463e97d822285e6e9c86f64e594a1811f47b21276e447307d2c8a1764b21f5eb
  | 7, 56 => 0x1601806394e03705c9024b27520877809989038c1e70262d9856e9823f6b8a176e0a
  | 8, 0 => 0x9a8099b26b0247c9a26a9a66376268996671f1de99a1e99a652c6641785e6d6641f26317a1e179d8
  | 8, 1 => 0x17a056d61e878099ba6a761d818e1e9c66787a6c0245e17a6f9a2709be659905e9ba6d2c8b22c64c
  | 8, 2 => 0x24bd932719b85e9ca718405e1f2720266987a05995de9ae6377a6f9b89b1f2728145d87a6f18db5
  | 8, 3 => 0x9a0b19c0819a00998c7c026719ae719ae7217a119324c176651785e762101f1fa9b4b187a6999c81
  | 8, 4 => 0x98e4c98c637e9fa1766e762719a05e996729947e8461e2c61e9ce679ae1028409762709c8099c862
  | 8, 5 => 0x9b0099ba6e98c5e9966687a4c99e67204092064c2c46087a6d9c27287a0502611814a19ca668466d
  | 8, 6 => 0x996699905e73a1e760099ccb22ca4c9aa4c77a70178b102669026709cca199a4c9cc091785e2f605
  | 8, 7 => 0x9b2119ce6f9c80917a6477a6518e1e1785e9aa669a9d86d6111f1d89305e845d89ae6c025d881670
  | 8, 8 => 0x9ca72026722f5d8760099bdce2ca639c5fa9cc6273a6a73a739ae6b844b29a26f994b2879d899a6c
  | 8, 9 => 0x995d826cb19ae639927398e6a180099a2649b66d995d884210994a118dd81766a1f267026649c673
  | 8, 10 => 0x9a2709967187a679a85e87a119a26e9bdd89c9fa0266f99e4c9a862878bd98e64840819326a9ce6f
  | 8, 11 => 0x8161e1f26f20409206659321e9aa689ca10998b1026728785e9327199c810266e9bc5e1f26c99a64
  | 8, 12 => 0x9a2698145e17a05762679b2109987e9c26498c092845e026699966c8426c87a6617a630261099665
  | 8, 13 => 0x17a0518e6b842682c47c8785e17a739a85e0266b9a21e024099ba1017a689c26b99a6999e6c9b85e
  | 8, 14 => 0x8166e998099cc09992699b60517a6818a737609b9ca1187a4c87a729a5ce931d82c6662ca729ca1e
  | 8, 15 => 0x9c8b29ae6418e717627281460992659be6b0266f994a19ca727626a1785e8466798e1e930819b5d8
  | 8, 16 => 0x1fa711785e996111fa637626f18c092866d879d8996729a8091826f992111785e2f5d80266a76270
  | 8, 17 => 0x17a7176266990b29b87c87809206739b205844099ce6799671762676d6709c26d9b05e846102845e
  | 8, 18 => 0x7626c9a2731f2119945e17a6f
  | 9, 0 => 0x92c4b12c45e1787c2c47c1f0b1178b11f0091f07c1f0b12c47c2c47c2c47c0247c1f07c1f05e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 76 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 76 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_464 : ∀ i, 464 ≤ i → i < 471 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 464 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 471 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)))))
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
private theorem z7_592 : ∀ i, 592 ≤ i → i < 598 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 592 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 598 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 160 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 14 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (18230515078199836671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [4]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129249__k11_aux

theorem PEqualNP.Outside.V_meta_129249__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230515078199836671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230515078199836671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129249__k11_aux.upper, PEqualNP.Outside.V_meta_129249__k11_aux.lower⟩
