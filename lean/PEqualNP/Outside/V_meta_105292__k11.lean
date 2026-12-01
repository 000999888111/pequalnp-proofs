import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105292__k11_aux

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

def dom_113 : Nat := 0x30003000300030003000300030003
def goal_113 : Nat := 0xffffaaaaaaaa0000ffff000000000000ffffaaaaaaaa0000ffff000000000000
def roots_113 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xfafafafaf0f0f0f08080808000000000fafafafaf0f0f0f08080808000000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffaaffaaff00ff00cc00cc0000000000ffaaffaaff00ff00cc00cc0000000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffffafafafaf0f0ffff000000000000fffffafafafaf0f0ffff000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffaaffaaff00ffff000000000000ffffffaaffaaff00ffff000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfffafffafff0fff0cc80cc8000000000fffafffafff0fff0cc80cc8000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffafafafaf0f0ffff808000000000fffffafafafaf0f0ffff808000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffaaffaaff00ffffcc0000000000ffffffaaffaaff00ffffcc0000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffafffafff0ffff000000000000fffffffafffafff0ffff000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffafffafff0ffffcc8000000000fffffffafffafff0ffffcc8000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_113
def pairsG : List (Nat × Nat) := [(16, 48), (17, 49), (17, 81), (32, 48), (33, 49), (33, 97), (65, 81), (65, 97), (80, 81), (80, 112), (96, 97), (96, 112)]
def r1sG : List Nat := [16, 17, 17, 32, 33, 33, 65, 65, 80, 80, 96, 96]
def r2sG : List Nat := [48, 49, 81, 48, 49, 97, 81, 97, 81, 112, 97, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [36357995057456]
def xsM : List Nat := roots_113.map (· &&& dom_113)
def goalM : Nat := goal_113 &&& dom_113
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x86b2e8ff
  | 4, 0 => 0x33225868
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x20002000200020002000200020002c000c000c000c00000000000000030003000000000003000300000000c0000000c0000000c0000000c00020002000200020000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 114 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf6fc0c383070c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5f6fe4ebbb5f5e4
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_113 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_113 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_113 == dom_113) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_113 goalM u ys) : RunD dom_113 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_113 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_113 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_113 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_113 roots_113 goal_113 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_113 goal_113 := by
    have h0 : isConstB dom_113 goal_113 = false := by decide +kernel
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

end S_113

theorem low_113 : Lower dom_113 roots_113 goal_113 5 := S_113.noCircuit

namespace S_103
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 70), (7, 39), (7, 71), (33, 97), (35, 39), (35, 99), (36, 100), (37, 39), (37, 101), (38, 39), (38, 102), (64, 68), (65, 69), (65, 97), (66, 70), (67, 71), (67, 99), (96, 97), (96, 100), (98, 99), (98, 102)]
def r1sG : List Nat := [4, 5, 6, 7, 7, 33, 35, 35, 36, 37, 37, 38, 38, 64, 65, 65, 66, 67, 67, 96, 96, 98, 98]
def r2sG : List Nat := [68, 69, 70, 39, 71, 97, 39, 99, 100, 39, 101, 39, 102, 68, 69, 97, 70, 71, 99, 97, 100, 99, 102]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [73697933615428, 73817722930273]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x74d8df8a
  | 5, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff00000000aa000000aa000000aa000000aaf0000000f0000000f0000000f0cc000000cc000000cc000000ccaa00000000000000aa00000000ff000000ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x56a05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 104 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0ff006c6fa003e3f9c6370003707fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e4ff42ecefaa6febf9c6b71647747ff5b7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_103 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_103 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_103 == dom_103) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_103 goalM u ys) : RunD dom_103 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_103 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_103 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_103 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_103 roots_103 goal_103 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_103 goal_103 := by
    have h0 : isConstB dom_103 goal_103 = false := by decide +kernel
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

end S_103

theorem low_103 : Lower dom_103 roots_103 goal_103 6 := S_103.noCircuit

namespace S_107
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (33, 97), (34, 42), (35, 43), (35, 99), (40, 42), (40, 104), (41, 43), (41, 105), (64, 72), (65, 73), (65, 97), (66, 74), (67, 75), (67, 99), (96, 97), (96, 104), (98, 99), (98, 106)]
def r1sG : List Nat := [8, 9, 10, 10, 11, 11, 33, 34, 35, 35, 40, 40, 41, 41, 64, 65, 65, 66, 67, 67, 96, 96, 98, 98]
def r2sG : List Nat := [72, 73, 42, 74, 43, 75, 97, 42, 43, 99, 42, 104, 43, 105, 72, 73, 97, 74, 75, 99, 97, 104, 99, 106]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [73715117271624, 38531282061354, 73817790236769]
def xsM : List Nat := roots_107.map (· &&& dom_107)
def goalM : Nat := goal_107 &&& dom_107
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd9cde658
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f00000000f0000000f0000000f0000000f00c0c00000c0c00000c0c00000c0ca0a00000a0a00000a0a00000a0af0f00000f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 108 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0003c3fce03bc0db372ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf93fd4a6fdbfce17bc5db372ffea6b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_107 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_107 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_107 == dom_107) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_107 goalM u ys) : RunD dom_107 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_107 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
  scr dom_107 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_107 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_107 roots_107 goal_107 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_107 goal_107 := by
    have h0 : isConstB dom_107 goal_107 = false := by decide +kernel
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

end S_107

theorem low_107 : Lower dom_107 roots_107 goal_107 6 := S_107.noCircuit

theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x300030003000300030003000300030, 64, 68)] (by decide +kernel) (by decide +kernel) low_113

def isoMv_121 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_iso isoMv_121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117

namespace S_111
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 70), (7, 39), (7, 71), (8, 72), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 76), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (33, 97), (34, 42), (35, 39), (35, 43), (35, 99), (36, 100), (37, 39), (37, 101), (38, 39), (38, 46), (38, 102), (40, 42), (40, 104), (41, 43), (41, 105), (44, 46), (44, 108), (45, 47), (45, 109), (64, 68), (64, 72), (65, 69), (65, 73), (65, 97), (66, 70), (66, 74), (67, 71), (67, 75), (67, 99), (96, 97), (96, 100), (96, 104), (98, 99), (98, 102), (98, 106)]
def r1sG : List Nat := [4, 5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 13, 14, 14, 15, 15, 33, 34, 35, 35, 35, 36, 37, 37, 38, 38, 38, 40, 40, 41, 41, 44, 44, 45, 45, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 96, 96, 96, 98, 98, 98]
def r2sG : List Nat := [68, 69, 70, 39, 71, 72, 73, 42, 74, 43, 75, 76, 77, 46, 78, 47, 79, 97, 42, 39, 43, 99, 100, 39, 101, 39, 46, 102, 42, 104, 43, 105, 46, 108, 47, 109, 68, 72, 69, 73, 97, 70, 74, 71, 75, 99, 97, 100, 104, 99, 102, 106]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [73831077601604, 38548462062122, 73732343874633, 73860807017569]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 2
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x4cffe2c804709d5d
  | 6, 0 => 0xb1606fc2b0028674a3f1d6579fe18c577f2c80566bd49741277dd493
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000cccc000000000000cccc00000000aaaa000000000000aaaa00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0ffff000000000000cccc00000000aaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | 0, 1 => 0x333300003333000033330000333355550000555500005555000055550000000000000000ffff0000ffffffff0000ffff0000cccc0000cccccccc0000cccc0000cccc0000cccc00000000ffff000000000000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x436505432105
  | 6, 0, 0 => 0x7431d067439c06b7439167439506743a10643918067436106
  | 7, 0, 0 => 0x7439106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00ffffe0000e00000e3c00000000cc1ba00000000ff001ffe00000f0fc1f81ffc0000e3c0000039ccc1bb965affff000000000
  | 0, 1 => 0x1c1fff1c21863fc6333e4469a50000fffffffffffff00e3de79ce3e000e3de79c03ff00001ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe10ffffea288e20055ebca2882610cc3ba8208914aff415ffe048a5f0fc9f81ffe10ffffea288279ccc3bb965affffaa9635d77
  | 0, 1 => 0x1c1faa1421863d86333c4469a500005569ca288fffffffffffffe3e055ebde79c01ef000015d77
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x8166842f3eea6ff43cb3cd0b2c92a7901a971b4c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xe
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 1 => checkCutEntry dom_103 roots_103 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 70), (7, 39), (7, 71), (16, 48), (17, 49), (17, 81), (18, 50), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (32, 48), (33, 49), (33, 97), (34, 50), (35, 39), (35, 51), (35, 99), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (38, 39), (38, 54), (38, 102), (64, 68), (65, 69), (65, 81), (65, 97), (66, 70), (67, 71), (67, 83), (67, 99), (80, 81), (80, 84), (80, 112), (82, 83), (82, 86), (82, 114), (96, 97), (96, 100), (96, 112), (98, 99), (98, 102), (98, 114)]
def r1sG : List Nat := [4, 5, 6, 7, 7, 16, 17, 17, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 32, 33, 33, 34, 35, 35, 35, 36, 36, 37, 37, 37, 38, 38, 38, 64, 65, 65, 65, 66, 67, 67, 67, 80, 80, 80, 82, 82, 82, 96, 96, 96, 98, 98, 98]
def r2sG : List Nat := [68, 69, 70, 39, 71, 48, 49, 81, 50, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 48, 49, 97, 50, 39, 51, 99, 52, 100, 39, 53, 101, 39, 54, 102, 68, 69, 81, 97, 70, 71, 83, 99, 81, 84, 112, 83, 86, 114, 97, 100, 112, 99, 102, 114]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [38582821671216, 90259377833041, 73766653092165, 108105457291568, 71559043819332, 73817994113121, 73766705311825, 90448356388945, 38583071420455, 73817993261153, 40773255123760]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 18
  | 6 => 76
  | 7 => 32
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe3967c41da06bef4d847ee58c8f31281c6c614c0be25f344bbfb399cbaf3f9afbae2c957ad00af075646545845065d9c41527a663dbaf0c02b40f7e32552aaf119155983123bbce2
  | 6, 0 => 0xdf952a18df491448dd3a5a7edad3e392d4318a8ad3ddc970d2e2d68ad1b30fc8cf58402ece091d8cccf1c942c7d30d1ec6ff8b21c6679bf5c466781dc2f193cec225d223be25f344b91d70d1b71f78bdb70e4865b443b7d3b17ad1a5a92c2e15a26530749ea0b56b9b19da83972d9cf291f2af2b90e1f06f8f4cbc8c8f4822598b91996a85c3903d7cbf2a2f79e044d47763797b6e45840f6df2181b6bfe2a8468a04e18672788f1601281e75dac0afb5b2866925abe33c84edae85f4ccbc53549d7b28a439299fb3fe5aa683c11297639e66fce38df2fe12a08eb2923558415219dfea216ac5a9814f38f5d149cbd6a0fbffe3308b97201086d8eff04a07877
  | 6, 1 => 0xfcb86c3dfc456964fad757b1eda32f29eb787581ea310bede91da5e7e76519b7e6b72efbe224a7e0e1d11418e1bfe3c0
  | 7, 0 => 0xfee325e5f8ad5c21f8739231eda32f29e1bfe3c0d3ddc970c5580fd0b99b7f08b81bd132ae8b23179c3a8c3992f883ab8dbc531287baa2dc7ec2570e7364ddb36c19aef86ad3d40866c2c4d164980b2963548af5623d3b8f5fd6c4a35fbc4a4a5b2202474c026c324728b3343c112976292c55cc14543f840e7a6fca0c0f5fe5
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa0088008800000000ff00ff0000000000ff00cc00000000aa00aa00aa00aa00aa00aa00aa00aaff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0aa00aa00aa00aa00aa008800aa0088ff00ff00ff00ff0000000000000000
  | 0, 1 => 0x5500550055005500550055005500550f000f000f000f000f000f000f000f00000000ff00ff0000000000ff00ffaa00aa00aa00aa0080008000800080f000f000f000f000c000c000c000c00000ff000000ff000000ff000000ff0000000000000000ff00ff00ff00ffaa00aa00aa00aa0088008800880088
  | 0, 2 => 0x220022002200220022002200220022ff00ff00ff00ff0088008800880088ff000000aa000000ff000000aa0000aa00aa0000000000aa00aa00000000550055005500550077007700770077cc00cc00cc00cc00cc00cc00cc00ccf000f000f000f000a000a000a000a0aa00aa00aa00aa0000000000000000
  | 0, 3 => 0xff00ff00ff00ff00cc00cc00cc00ccff00ff00ff00ff00ff00cc00ff00ccff00ff00aa00aa00ff00ff00aa00aaff00ff00ff00ff00c000c000c000c0aa00aa00aa000000aa00aa00aa0000ff00cc00ff000000ff00cc00ff0000ff00ff00ff00ff00cc00cc00000000880088008800880088008800880088
  | 0, 4 => 0xff00c000ff00c000ff00c000ff00c0ff00ff00ff00ff00aa00aa00aa00aacc00cc00ff00ff00cc00cc00ff00ffdd00dd00dd00dd00dd00dd00dd00ddc000c000c000c000c000c000c000c0cc00cc0000000000cc00cc00000000ff00cc0000000000ff00cc00000000330033003300330033003300330033
  | 0, 5 => 0xff00ff00cc00cc00cc00cc00cc00ccff00ff00ff00ff00ff00ff00000000ff00ff000000000000000000000000330033000000000033003300000000ff008800ff008800ff008800ff0088aa008800aa008800aa008800aa0088aa00aa00aa00aa00a000a000a000a0ff00ff0000000000cc00cc00000000
  | 0, 6 => 0xff00aa0000000000ff00aa00000000ee00ee00ee00ee00cc00cc00cc00cc0000000000000000cc00cc00cc00cc000000000000000033003300330033fa00fa00fa00fa0000000000000000ff00cc00ff00cc00ff00cc00ff00cc000033000000330000003300000033aa00aa00aa00aa00aa00aa00000000
  | 0, 7 => 0xff00aa00ff00aa00ff00aa00ff00aaff00f000ff00f000ff00f000ff00f0ff00ff00ff00ff00f000f000f000f0ee00ee00ee00ee00ee00ee00ee00eeff00ff00ff000000ff00ff00ff0000ff00ff00ff00ff00ff000000ff0000ff00ff00f000f000ff00ff00f000f0ff00ff00cc00cc00ff00ff00cc00cc
  | 0, 8 => 0xfa00fa00fa00fa00fa00fa00fa00fa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x80c11300a101922241418b0a34028406084005080840a00a1018b10014203163c0289080c5855080c40e00a0c1081a0142030430028416145005121018210a101820e0143030414028406080805
  | 5, 0, 1 => 0x203045882950448a005
  | 6, 0, 0 => 0x1010540280300080c11800418000080c58500a00203047c2806001011f0a280300080cf8b0a0180043c0c10500c00e830448a006001018238140300080c11236018004340c10500c001820a606806001018232140300080c1181e018004060829600c002030414b806
  | 6, 0, 1 => 0x1010530280300064828e1a0180044e0c10500c00203243c700600101822498830006092851a0182030448a0020e00484064828e6000c1121e340300080c1240a018004048c28a00c002024414500600101820a200300120c1120a358009080c1121ec0022106082806
  | 6, 0, 2 => 0x11903043c0300001018210014009080c10540c00203047c400600101823e3c030012119030415800406082b100c004840608f856001018224c00300080c12f0a01802e06089055ac0020304156006001158304140300080c10554018004060892900c0020304a02806
  | 6, 0, 3 => 0x101121e28030008c81851c018004060918f00c0020304887806001019f0a380300121018224158003041500d00c00484044828a60024203048c2b00640c1051a018009080c1220ac004840609a85600101821e800300080c10568018004060890566c001823e146806
  | 6, 0, 4 => 0x109051c2803006e0c1120a018009080c10530c0018224146806000890514340300080c1360a018003048c28d00c0020304942806000c1220a340300080c1241e018004060890800c0020304487806
  | 7, 0, 0 => 0x80c13c24140384640c1120a01c004060890500c0020224145006761018224140380080c1230a018004060910500c101823e48280708e818224140380080c10540018004640c10500c00203047c280672101822414039d080c1120a01c20304482805aee020304482807
  | 7, 0, 1 => 0x101920a38030407001120a01c23f060890500e00182241468060010182243c030012101822415823e060890500e1018224140107080c1120a500389080c1120a01c203044930500e101822414680700101820a60030406f41120a01c203044828f00eb820304482807
  | 8, 0, 0 => 0x20304482806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xee00e000003f000383c00000000ee1ced99b6bf0003fff8000003f000001fff8000003fc07f81f000ee00e199b63ffffc00000000
  | 0, 1 => 0xfff11e31266497ffffc03f807e003fff0001ffffc003b80006001800000e001e0073f03fffff8001f00000ffffffffc003b803860618
  | 0, 2 => 0xe1c0c1830bffffc0386061800000000199b000000073b00000fff11ff1e7e79f8e3c383c7871c000001c0198068003b800000000
  | 0, 3 => 0xfffffe0f1e1c73fffff83c7fffcfc0eeffff99b6bfffff8007801c000001ced99b038fc0383c7ffe0fffffe0f0000000038003860618
  | 0, 4 => 0x3f00e001ffff3ffffc73b666dae3fffe0f1ffffffffc78fcf9f3d00000e001e00738000383c00000e0000e0f00000071c3c7c3878e3
  | 0, 5 => 0xff8f0e0f1e1c73ffffffff80000fc000000000000700007c38000003fe000e1fffe000380038666d8000ee1c019806bf000383c00000
  | 0, 6 => 0x1cec000038e3fb83c7871c00000e0f1e1c70000007c3878e3000ee0000000038ffc383c7fffc1c00f1f0e0000c003b873b00000
  | 0, 7 => 0x3fee1cedfffe80fc03fc07fffffffffff01fe07f8e3fbf3f7e7defff00fffffff83ffffc0007ffe0fc000fffffe07ffe3c3ffff871c
  | 0, 8 => 0x3bbffb7fedf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x249ee34e991a6bf9223fffaab68249ee3ced99b6bf9223fffaab6893f444957fff81248cffc87f81f249ee3ced99b6bffffe4a255497
  | 0, 1 => 0xdb611c31266496db730037807e001b7700015525c927b8d2a6449a49233f621f407db02eedaa0001f000006d76aada0927b8d3a6469a
  | 0, 2 => 0x410e180c1830bffffedba7569f92d444957bbf8090220f3b22248db611cb166e5978e3c393c7871c49233be21dc07c927b842244492
  | 0, 3 => 0xffffff6f9f5e7fffffffffffffffedeeffffbbfebfffffdaa7d49f249cc3ced99b23cff13b7dfffe8ffffff6f9f5e7c8238093860618
  | 0, 4 => 0xd3f74ed77ffff3ffffefbb776dfe3bf7e4f1f5e7fefbc79fcf9f3d41030e421e00738820393c28308f2480edf6aada071c3c6c3878e3
  | 0, 5 => 0xffcf8f6f9e1c73ffffffffffffffe488928800000710206c382860b3fe46df7fffe082790b39666d8249ee3ca99926bf9223dbe28308
  | 0, 6 => 0xb64887dfeaada39e7fbd3e7c79e000006470a0c2000000241828606dbff92895525fcffd3b7dffffc0c00b12080000c927b8f3b666da
  | 0, 7 => 0xb7fee7dfffffeb6fddffddffffffffffffa9ff27f9e7fbf3f7e7defffccfffffffa3fffff6f7ffff7ff6bbfffffedffff3e3ffffaf7c
  | 0, 8 => 0x1b6fffffb7fedf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 65 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 65 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 65 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 65 then wireAt i else 0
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
  | 4 => 2
  | 5 => 11
  | 6 => 54
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf4a7a41e957031e0
  | 5, 0 => 0xf18f5c43e28fdd26d4f3285aba47449e855f559982f347ef4e5d931042a1e64442736e3c3fe5aa680ba2655e
  | 6, 0 => 0xfee325e5fcf6bc6afa5d9ca3f7f725b7f610c9ebf3ddb0d9f08528e8f03fbeeeedca253fedbd8510e422cd46d52f0985d20785f6cbef90f1cb057a63c9410d48c077cac1b73a2bf3b54694ebaf903807a78444039e8b45489d85a9549283a9868dbc531282a477147970313566c2c4d164980b296390cb3c623d3b8f610e3e3a5fd6c4a35fce0b355ab8087f54e35e654e043fba4c026c3249811e6348fcead847f3807d4728b33444fdf98c442625c73b0fcc9425dcb426234e585713cd5754135bf42111ac30631001225c0e0204c60a5ed106096162bb
  | 7, 0 => 0xfe93ff06fdf919b2e37a9bc3dcd4d7f1da8dfe87b16773e6ab989b5c85e85c638381e5777fb5030879675eb66fad8d066981f9dd6502e0db200bb9b715eddc02
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc01000c100
  | 5, 0 => 0xc0101000000000000000c01010c1000c100c0100000000000000000
  | 6, 0 => 0x100002000020000000002000020000100000000020000000002000020000200002000010000200002000020000200001000010000200000000000000200000000010000200000000020000000002
  | 6, 1 => 0x20000000000000020000200002000000000000001000000000200001000020000100002000010000000002000000000000002
  | 7, 0 => 0x1000010000000000000020000200000000020000200001000020000200001000010000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 1 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 2 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 76 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 76 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 32 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 9 := S_119.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (16, 48), (17, 49), (17, 81), (18, 50), (19, 51), (19, 83), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 48), (33, 49), (33, 97), (34, 42), (34, 50), (35, 43), (35, 51), (35, 99), (40, 42), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (64, 72), (65, 73), (65, 81), (65, 97), (66, 74), (67, 75), (67, 83), (67, 99), (80, 81), (80, 88), (80, 112), (82, 83), (82, 90), (82, 114), (96, 97), (96, 104), (96, 112), (98, 99), (98, 106), (98, 114)]
def r1sG : List Nat := [8, 9, 10, 10, 11, 11, 16, 17, 17, 18, 19, 19, 24, 24, 25, 25, 26, 26, 27, 27, 32, 33, 33, 34, 34, 35, 35, 35, 40, 40, 40, 41, 41, 41, 64, 65, 65, 65, 66, 67, 67, 67, 80, 80, 80, 82, 82, 82, 96, 96, 96, 98, 98, 98]
def r2sG : List Nat := [72, 73, 42, 74, 43, 75, 48, 49, 81, 50, 51, 83, 56, 88, 57, 89, 58, 90, 59, 91, 48, 49, 97, 42, 50, 43, 51, 99, 42, 56, 104, 43, 57, 105, 72, 73, 81, 97, 74, 75, 83, 99, 81, 88, 112, 83, 90, 114, 97, 104, 112, 99, 106, 114]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [38565641802032, 107868697209416, 107864939122992, 45188481504048, 38600251551786, 90311407784240, 73818060632161]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xdf0605d7d717d1f47dacd9be569c0c2d04401c8f
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000f0f0f0f000000000f0f0f0ff0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xa0a0a0a0a0a0a0a00000000000000000000000000000000f0f0f0f0f0f0f0f5050505050505050505050505050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x54370a69543716543780643716065432106
  | 7, 0, 0 => 0x5437106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe38f003e3c38f00fffc000ffffffc000fffc000000fc00000fffc000000fc03fc0ffffffc0f8f0e3c000eee39b336cbffffc00000000
  | 0, 1 => 0x3b80000000000000fffffffffffc447193324d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe38f027e3c38f006ddc000aa92bfe488fffd55b524fd11253fffc049233fca3fc0ffffffedfcfaf3f249eee39b336cbffffe484aa92b
  | 0, 1 => 0x927ba08488922000006ded55b536d8447193324d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x3301f9ec
  | 6, 0 => 0xcd1a06919f9a649661c9809d60d528e841e4e9c037f61ac4249a578420203355
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xa505
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 2 => checkCutEntry dom_107 roots_107 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030303030303030303030, 64, 68)] (by decide +kernel) (by decide +kernel) low_121

namespace S_127
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 70), (7, 39), (7, 71), (8, 72), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 76), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 48), (17, 49), (17, 81), (18, 50), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 48), (33, 49), (33, 97), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (35, 99), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (38, 39), (38, 46), (38, 54), (38, 102), (40, 42), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (64, 68), (64, 72), (65, 69), (65, 73), (65, 81), (65, 97), (66, 70), (66, 74), (67, 71), (67, 75), (67, 83), (67, 99), (80, 81), (80, 84), (80, 88), (80, 112), (82, 83), (82, 86), (82, 90), (82, 114), (96, 97), (96, 100), (96, 104), (96, 112), (98, 99), (98, 102), (98, 106), (98, 114)]
def r1sG : List Nat := [4, 5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 13, 14, 14, 15, 15, 16, 17, 17, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 33, 34, 34, 35, 35, 35, 35, 36, 36, 37, 37, 37, 38, 38, 38, 38, 40, 40, 40, 41, 41, 41, 44, 44, 44, 45, 45, 45, 64, 64, 65, 65, 65, 65, 66, 66, 67, 67, 67, 67, 80, 80, 80, 80, 82, 82, 82, 82, 96, 96, 96, 96, 98, 98, 98, 98]
def r2sG : List Nat := [68, 69, 70, 39, 71, 72, 73, 42, 74, 43, 75, 76, 77, 46, 78, 47, 79, 48, 49, 81, 50, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 48, 49, 97, 42, 50, 39, 43, 51, 99, 52, 100, 39, 53, 101, 39, 46, 54, 102, 42, 56, 104, 43, 57, 105, 46, 60, 108, 47, 61, 109, 68, 72, 69, 73, 81, 97, 70, 74, 71, 75, 83, 99, 81, 84, 88, 112, 83, 86, 90, 114, 97, 100, 104, 112, 99, 102, 106, 114]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [107915938062692, 38617431552554, 90449367818577, 71593569300561, 107946053354600, 38600001540400, 71662054025825, 41933146768423, 107903103485025, 88241753764433, 108105457291632, 38617181407274, 38617431158823, 49603707884336, 90289392542024]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 34
  | 7 => 450
  | 8 => 437
  | 9 => 34
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xf51033d4e6c9c847e2a4db91df893440df4548b4dacfebbcd896a68dc405e489c2944a6ac001035dbe88a894b7b0db5ab7494b62b1c02771ab83590aa2587cef9c1542779bda2ff18e4fd9a88c54d1df8b72df238af7b1db772a0d0b6b13c86d6207cdfe5e0cd01e594311d453c848164ac9933543341a853cc1350c279c7a210d87aafc0bb50235
  | 7, 0 => 0x1c71e4881c463f541c4519d01c1b4f211b06643c1abab825197640ee18a60c7a17bf34b417ac0ee3179f56e0175808f0166030cc165248d915e1007b15bdb967159a4f2c158a5a4a137d159a133976fa1320f996127d7552125300e0122a507610c2f5051066cc860f5e0e0a0ee06d2c0ed0b87e0e41ea2f0e18e35e0e04d67c0d783e9d0d5877940d576ba70bd989630b37ca880a8910280a5779500a43a2c80a3cd9290a35e04f098f4acd0979dcf509717e6809380fd4091783d6085e96e207bd204807b3f6a5079d593f07778738076ca8b50703f3cf067e8d70060a6a3f04bc7839037b898703652a7201520e1400e7463600ddacaa00bd3370002bd691
  | 7, 1 => 0x4387f5ca433bbc60428bfec1421dfd19419f93924164619d4062af3140383abf3ffb2f713f61959f3f4cc78b3f4b221e3b56b80b3afaf7193a52722a3a06c17839b52a9d39ac2e7f38a299ca37b3f1923782deef36c9134d36b585e2366f70bd3652973f35c4d8d833ca805633007504316ec9ce31400f672fc6405a2ea2529b2df7d7e62d9751912d8598e42d72c6fd2d13142b2c8965cb2c2992942c09cb8b2bf70fc82b6264c42a994cca295b615628e7344628a985ec2822d25f2757f5d626e44d4726bde4b62686edaf2604191425c807b92558506a23daaaca2378220f236cd5f920ae55401fd36d2d1f989a2d1ed15e401e14bd7d1dd37b561cadccc4
  | 7, 2 => 0x698111ae68f9e0c368e334806841a67f6782860066fc8cd3669225b266028f3c65392d3d63a10d9562ccf2c4615a61ae60fd27c8600736a45fc85b925f4c0a025ef28c9d5ed23b835ebee4765de5ef405dc52a045d9a97c35d2738d75c9bc5635c6f06355c539b3d5bc1c96e5b2f385c5b21f82e5aca6fb35a5ddc5a5a25d20559b50b98591de2bb577cac4657258dd656f9ffcb5665ddbf55e5b37355cf124055bcbfe75566d9d9537e13f95354a5a5533d8a4952b2bba45283bea752437f5651f3d5ae500285445000f1064e5c30d94ddd2f934bc4682249485ef2492d7257491384b748f1714b48eba98648a074f048471d1644a83e894434ab20438943f4
  | 7, 3 => 0x91c5569d910866ae909417778e9fe9448d31ab898b7232308ad8f9228a6c67b38956a05b89517772892ff27388f93b3988afa992884118f687f5ddf0875bae1686edd94586a577988676cf7185ab3a8685325e86847892e4841c76e0841b593183fc51d981f99a1680fa3ff280b9fb4580b988577feaedc87f7740317ee6df907ebd748f7e9f91a07e61588b7e1cc0b37b3f20127b2246947b205a2c79d4591d79c76d92796f7775789757187618654276178cb075fe789e75ab53c27567283f74ffc07c74cdec9b7316609d7199e6aa70d40c7e70cca952706079156fb786d66df680d76da735336d71e4736cf2899a6c27a52b6b34f9f16af397156aeacc3e
  | 7, 4 => 0xb739b4d9b71603e4b665f7e0b633bef0b5f12616b5a3bbd3b564c3ebb530286ab525092eb30d6536b2df2d80b2de4f3db1bad7c1b03607c1afe89d7eaf7c2f46af750a15ae98a93cae59e497ae30b330adb2e3d5ad29ffa9acf5c393ace5c93aac65e7a8ac523555aa59f037a9ff5d3ea7f7c580a6d67604a5ecd2b1a5b70c88a41daf15a3fbf24ea3676284a2cdcad7a2ccd645a26a4718a2587cefa1d49452a0a7792f9ef5815a9d94ea5e9d65f69e9cf576d99cc227399caf28c39c833c3a9c7cc1539c5cfa4a9bed21319a9a9c9d9a0adbb499f0740999d39a8b993a63059876011e97c0d07d96c38503960ed426958a33a094b35c5a91d10b0191c74ca4
  | 7, 5 => 0xdaeafa2fd8b711f5d8b3a6c1d85866f3d7cfe505d74fbb92d74b9fccd6e6c563d685be2cd682427ad62b2b33d5f04245d4a27a0dd4550fcad41d58d6d3e17c61d28a48fcd240b5b8d0497d0acfc95142cf121335ce6bcf8ace4c8b89cd2dcdf1ccf611f9cc88d239cc6437cccb82671bcb7526edcb214f4fcb03894cca148ff1c8a88f48c68757acc61e73d1c5ba0898c56630fac537b917c510c30fc4a1cf13c47709d4c3246cf4c2ad4645c29a8a82c1daae58c11b9b0fc0e45179c0c99b53c03691f8bfec9735bf57f4fcbe31eb63bda6d551bd67066dbc5b4d60bc1796e1bbc864ccbaa00935b9b1511cb96e7122b966b376b89a4bd5b7ae08a2b7789a57
  | 7, 6 => 0xfc792c06fc3b2686fc09642efb626c70fb3de12afb2c27e1facff10dfaa06856fa979d7ff9f4b883f9b12052f8d8aad7f8b68fc1f7aedcd5f7ae3510f7a0f4e2f766e720f7410804f64e45d9f43e127df3324ae0f2a5904bf2523cd0f1e5d68df1b5788fef237065edc280a3ebfa5a3aeb7388ebeb5b6847eb477ce2eb1eb0d8ea86bbddea43a18aea267ae4e9d2a346e97db2a0e8f75c4ae8975068e7d97a98e72f4d8be651a75de5fe8281e5eb0704e5abbc3ae592816be3d9d697e1ed1569e16874dae0943642e02ea024e01c9ac7df0681a5dedefa8adec6529adebad3e1de50faa1de096a95dc3351e5dc198727dc185a64dbef145fdbb721d9db8828b0
  | 7, 7 => 0xfde2aba2fcef2995
  | 8, 0 => 0x24582c842406283b23d8dc0a224ab559223364cd20e76f1520d53b2f2073dbac1f6c42e51e9031351d48f2521cf51ab41cca14431c4f9d401b7a5e6c1afe2ed51a69146e19adf71318f69717179e92531526407d14e4c63813e03d4013c22d4213b9b29913a622901398ef50137f559c136fccfe136e7e031147512f1134d98b10cf47f70fd78a7a0fc3b1df0f3ad1d20ea2ab780df8ccb50dcb36fc0dadfa5a0cd5cba30c7be21b0bfe0a830b006cfe0ab35a530a7b81a90a6e173a0a39349c0a332f510a165c0409b19a3508f35af207c4f17b077787380703f3cf069910f8053879fc0335e21d02c61e3b029f3d0302073845018e46f801203cb500ddf2a3
  | 8, 1 => 0x47fa03ff47aa8650479eb2bf4747e7a84729fcca467d24f3465f8381460f7327451c491b44bce07c4464ac9d438943f441ee016441a5e610416b83fa4129e34b41063c8740c7e7073ef803273e70b6583d79f0be3c5a87423bef7fd43b20111c3ab903833a4adc8f38b598033842a06a37933a553758d8c136b8da2f36650291351f28e73517af453415ef49340a2dc3330faf9230ef0df92fed1c872ee480802ecb0af82e4d59812de250752dc2dfc42dbc729b2dba14ed2d9095e52d85324f2d3e919c2b61d0852b1fd4852adb030f2a709c152a6571862a4383fa29c14690292cd5a02788a41f2770017726bb18582603f20d25eb3ab6254a64ef24ebbc02
  | 8, 2 => 0x6ecbe70b6def1a866deb298d6ddf9bf86db13d6a6d2938e66ccea5ed6c3fb0cc6c2af9786aad1ab56990f2506905f1de687be4eb66ecf7c4668492776673a3f36633c4bb65386bc5649c97a16342d33f632cf89862e4a82462c0d36d61c4ca09619d587e61437d3a611f4c9560de9ed75ffebdc45f4c0a025f2c42f95ec4e5225e76f40d5d9313835d220a4f5cf92bd15c2d37a15c09abb45b4549cd5b104e755a3189ca5a04d7e258afec955863acf85709eed655802c5952f4ce4052c7434052bb119b52307e3350a5f51e4fd860234f3dc68f4eca5aec4ea4dd984ddd2f934c197ce34beff0934bc883e84999d4f84982a83a4974c04748c49ed048729a87
  | 8, 3 => 0x8d8d8c8c8d7d2b808c564a1f8bf8ef468af699a08af104c38abc432d8a31c07589e55ab8891d8b7388895147878f7c0086ca8c4986b12f5d869920c3866a8faf863e8dca8584a56f8552cf1784515c62843c7a358335bccb8315e72a80bf2f2980761e00805cdfa17fd0a08c7f07cb617ee6df907eb1fcf27e439ce07df89e587d6c23487cd1c3137c9d6db97c5139427c35fc257b6994847b34b1e67b0689127b0410d47a915ed17a7d51517a55ec8978bbf1df789c2ad6781bbe887761408c771805597703944875ae762f7546e97a748f851c7433b9e7741e585273f1f2d173d6544573ce2ab6739aba4d712e11c7709f29e06fe72bac6fbcfbd86f3bee46
  | 8, 4 => 0xb6e81122b6e1f9a3b6c6f64cb574d8fab3a73663b2eae545b1c03c6db1835a13afb0ccd5aedf1bd4aea6f46eae42d19aacf5c393ac0707d9ac040c56ab623f55ab5143c1ab31a285ab2c30bbaaab0016a990779ba8cdcb30a87d0737a854886da8249728a7b45779a7451c10a7325707a707e295a6132c8fa5bb94fba5b90342a35d48d6a0580e3a9fdffdca9f9d36f59f7083209e5286c59e2ebeaa9d74f3089d4346a79cc887c49b35b8879a1ae87b99e605dd9980045f99563c299953801d98a02c339856c76d973ed5bb961097e3943c37c0924c0e4492271bc391e15be4913b183990bdf7528fac9e2b8f7e85b78f76f72b8e6174548e446f9c8e158a82
  | 8, 5 => 0xda67937ed92f797bd886ad6cd76b586dd7575791d744e4e4d70629ebd64c5e49d5f04245d56e1b5dd4f48d21d4a43cbbd134612bcee4c0d7cdfdc547cd75390ecd12eb77ccf611f9cb9ed109cb82b72ccb4cccc0cb29cfb9cb0bf4d2cacc134fcaada87dc9c2ec3ac93813c2c8056c20c6961c3bc665ab70c5abd254c51ebd74c4fea445c4c3a943c3fbbc62c3b68ee5c35c2706c31a71ffc2838668c24a4dcbc2054b3fc1c961a3c1a17268c15b53dbc068b8e9c05ae385bf203be4be9151c1bdfb7090bcfc50b1bceb6dddbccc0212bca839f7bca76cc7bc234ea6bbe65413ba7e2584ba193071ba1050b3ba0d321fb917cd8fb8e99161b8c5c946b7f3667a
  | 8, 6 => 0xff86af3aff350b83fe2600bafcfd74c7fbd7cab9fb443382fa3b72c5f81e769cf7cc7253f5cfbdb3f4e5aef1f4d53b27f43e127df3f7ad9df3b5d1abf2d80fa1f0ca0198f0c94cbff0c136c1f08bbb4af023cf4bef7f5168ef602a22ef463ff4ee5c5056ed4cb68cecd2ff23ec49cb77ec02065cea6b2033e956365ee8975068e7b46f4be715d5c7e6c9add1e6b6c017e6666fb2e646e807e5439b84e4fa4eb6e4f1973be3e7eb29e267e2dce0d994a5e052c65fdffc3c88df995cf2deea97d0de2301cddd2676c2dc11c6f9dbed03a1db9cc1d4
  | 9, 0 => 0xf98822def7e6f7f4f1b3c92fe0183b01ddcd7784d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c45d8fa7be137c31b398956eb2f317faaa83b7faa11191f4904481bd85e9baae7be7163e7b9511f55c4f4d0e586cdc5d4d8b8bdc3f2081f13dd5d1c130be63352efa422719d93785158a5a4a13753dcd120d0f3e0ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffff00000000ffffcccc00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0faaaaaaaaaaaaaaaaaaaa8888aaaa8888ffffcccc00000000ffffcccc00000000aaaaaaaaaaaa8888aaaaaaaaaaaa8888ffffffff00000000ffffffff00000000fff0fff0fff0fff0ffa0ffa0ffa0ffa0cccccccccccccccccccccccccccccccc55555555555555555555555555555555
  | 0, 2 => 0xffff0000ffff0000ffff0000cccc0000ffffffff00000000cccccccc0000000000000000ffffffff00003333ffffffffffffffffffffffffffffcccc00000000ffffffff000000000000000000000000ffffeeee00000000ffffcccc00000000aaaaaaaa55555555aaaaaaaa5555555500000000ffffffffffffffff00000000
  | 0, 3 => 0xcccccccc88888888cccccccc88888888aaaaaaaa00000000aaaaaaaa00000000ffffffffffffffffcccccccccccccccc55555555aaaaaaaa55555555aaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa5555555555555555
  | 0, 4 => 0xffff0000ffff0000ffff00000000000099999999999999999999999999999999cccccccc00000000cccccccc00000000ffffffff00000000ffff000000000000ffffffffffffffffcccccccc0000000000000000ffffffff00000000ffffffffcccccccccccccccc3333333333333333ffff0000aaaa0000ffff0000aaaa0000
  | 0, 5 => 0x555555555555ffff555555555555ffffffffeeee00000000ffffeeee00000000aaaa8888aaaa8888aaaa8888aaaa88885555555555555555aaaaaaaaaaaaaaaaffffffff0000000000000000ffffffffffffccccaaaa8888ffffccccaaaa8888f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0cccccccc33333333cccccccc33333333
  | 0, 6 => 0xffffffffccccccccccccccccccccccccffffffffffffccccccccccccccccccccdddddddddddddddddddddddddddddddd444444444444444444444444444444440f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affffffffccccccccffffffffcccccccc0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffff00000000
  | 0, 7 => 0x33333333ffffffff33333333ffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ffffffffaaaaaaaaffffffff000000000000000000000000cccccccccccccccc33333333000000003333333300000000f0f0f0f0f0f0f0f0f0f0f0f000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 0, 8 => 0xffffffffffffffffffffccccffffccccffffeeeeffffeeeeffffccccffffccccffffffffffffffffccccccccffffffffccccccccccccccccccccccccffffffffaaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffeeeeffffeeeecccccccccccccccc3333333333333333333333333333333333333333333300003333333333330000
  | 0, 9 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000ffffffffaaaaaaaacccccccc88888888eeeeeeeeeeeeeeeeccccccccccccccccffffffffffffffff333333333333333300000000000000003333333333333333aaaaaaaaaaaaaaaaaaaaaaaa88888888cccccccceeeeeeeecccccccceeeeeeeef0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 0, 10 => 0xffffffffffffffffffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffccccffffccccffffccccffffccccffffeeeeffffeeeeffffeeeeffffeeeeffffffff000000003333333300000000cccccccccccccccc000000000000000055555555555555554444444444444444cccccccccccccccccccccccc00000000
  | 0, 11 => 0xffffccccffffc0c0ffffccccffffc0c000003333000033330000333300003333c0c0c0c0c0c0c0c0ccccccccccccccccffff3333ffff3333ffff3333ffff33330000000000000000ffffccccffffccccccccccccffffffffccccccccffffffffffffaaaa00000000ffffaaaa00000000aaaaaaaaaaaaaaaa8888888800000000
  | 0, 12 => 0x11111111111111111111111111111111fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0ccccccccc0c0c0c0ffff0000ffff0000ffffccccffffccccaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaccccccccddddddddccccccccddddddddffffccccffffcccc0000000000000000
  | 0, 13 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffccccffff0000ffffccccffff000011111111111111113333333333333333ffffffffffffffffcccccccc88888888ffffffffffffccccffffccccffffccccffffffffffffffffffffffffccccccccff00ff00ff00ff00ff33ff33ff33ff33
  | 0, 14 => 0x333300003333cccccccccccc0000cccccccccccc0000ffffffffffffffffffff0000ffff00000000000000000000555555555555555500003333ffffffff00003333ffffffffffffffffffffffffccccccccc0c0c0c0ffffffffffffffff555555555555555555555555555555550000000000000000
  | 0, 15 => 0xffff0000ffff0000ffff3333ffff3333ffffffff55555555ffffffff5555555555555555000000005555555500000000eeeeeeee00000000cccccccc000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffccccffff8888ffffccccffff8888eeeeeeeeeeeeeeeeeeeecccceeeecccc000033330000ffff000033330000ffff
  | 1, 0 => 0xaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a055555555555555555f5f5f5f5f5f5f5ffafafafaf0f0f0f0f0f0f0f0f0f0f0f0ffaaffaaff00ff00ff00ff00ff00ff00aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffccccffffccccffffcccc00000000eeeeeeeeaaaaaaaacccccccc00000000eeeeeeeeeeeeeeee0000000000000000
  | 1, 1 => 0xffff0000aaaa0000ffff0000aaaaffffccccffffffffffffccccfffffffff0f0f0f0f0f0f0f0c0c0c0c00000000055555555555500005555555555550000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e000000000ffffffff33333333ffffffff000000000000000000000000ffffffff
  | 1, 2 => 0xf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffff0000ffff0000ffff0000ffffffffffff3333ffff0000ffff3333ffff0000aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ddddddddddddddddccccccccccccccccfefefefefefefefeccccccccccccccccfafafafafafafafa0000000000000000fffffffff0f0f0f00000000000000000
  | 1, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffffffffffffccccffffffffffffccccffffffffffffffff000033330000333355555555555555557777777777777777aaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa00000000000000003333333300000000cccccccc00000000cccccccccccccccc
  | 1, 4 => 0x555555550000000055555555555555555555555555555555ffffffff55555555555555555050505050505050aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8ffffccccffffccccffffccccffff0000ffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000cccccccccfcfcfcfcccccccccfcfcfcf
  | 1, 5 => 0xffffffffffffffffffffccccffff0000ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0ffffffffccccccccffffcccccccccccc55555555ffffffff55555555ffffffffeeeeeeeeccccccccccccccccccccccccccccccccffffffffccccccccccccccccffffffffeeeeeeeecccccccccccccccc
  | 1, 6 => 0xffffffffcccccccc0000000000000000ccccccccccccffffccccccccccccffff000000000000000033333333ffffffffffff333300000000ffff333300000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff5555555555555555555555550000000000000000cccccccc00000000ccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 1, 7 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffff8888888888888888cccccccccccccccc33333333333333333333333300000000ffffffffffffffff3333333300000000ffffffffffffffffaaaaaaaa0000000033333333222222223333333322222222cccc0000cccc0000ccccccccccccccccffffccccf0f0c0c0ffffccccf0f0c0c0
  | 1, 8 => 0x333333333333333333333333aaaaaaaaaaaaaaaaafafafafafafafafffff0000ffff5555ffff0000ffff5555ffffffffffffffff888888888888888800000000333333330000000033333333ccccccccccccccccffffffffffffffffffffffffffff0000cccccccccccc00005555555555555555ffffffffffffffff
  | 1, 9 => 0x33333333303030303333333330303030cccccccc44444444cccccccc44444444ffffffffffff0000ffffccccffff0000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a00000ffff0000ffff0000ffff000000000000000000000000cccccccc0000000000003333000000000000333300000000fffffffffcfcfcfccccccccccccccccc
  | 1, 10 => 0xeeeeeeee00000000eeeeeeee00000000ffffaaaaffffaaaaffffaaaaffffaaaaffffffffaaaaaaaa0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ffffaaaaffff0000ffff0000ffff0000ffffffffffffffffcccccccccccc0000ffffffffffffffffeeeeeeeeeeeeeeee
  | 1, 11 => 0xffffffffffff00000000000000000000000000000f0f0f0f000000000f0f0f0ffafafafaf0f0f0f0fafafafaf0f0f0f0fffff0f0fffff0f0fffff0f0fffff0f000000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeeefafafafafafafafafafafafafafafafaeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
  | 1, 12 => 0xffffffffccccccccffffffff00000000fffffffffffffffffcfcfcfcfcfcfcfcf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffff0000ffff0000ffffffffffffffffffffffffffffffffffffaaaaffffaaaaaaaaaaaa88888888aaaaaaaa88888888ffffffffffff0000ffffffffffff0000f0f0f0f0f0f0f0f0ffffffffffffffff
  | 1, 13 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffaaaaffffaaaa00000000000000002222222222222222222222222222222200000000000000000f0f0f0f0f0f0f0ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 1, 14 => 0xffffffff00000000f0f0f0f000000000ffffffffffffaaaaffffffffffffaaaafffffffffffffffffffffffff0f0f0f005050505050505050505050505050505fefefefefefefefefefefefefefefefefffffffffffffffff0f0f0f0f0f0f0f0000000000000ffff000000000000ffffffffccccffffccccffff0000ffff0000
  | 1, 15 => 0xffffffff88888888ffffffff88888888fffffffffafafafafffffffffafafafa33333333333333330000000000000000ffff5555ffff5555ffff5555ffff5555fafafafa00000000fafafafa00000000fffffcfcfffffcfcfffffcfcfffffcfcaaaaaaaa000000000000000000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 2, 0 => 0xeeeeeeeecccccccceeeeeeeeccccccccffff8888ffff8888ffff8888ffff8888f0f0f0f0fffffffff0f0f0f0ffffffffffffaaaaffffaaaaffff0000ffff000000005555000055550000555500005555ffffaaaaffff0000ffffaaaaffff0000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaa
  | 2, 1 => 0xffffffff00000000aaaaaaaa00000000fffffffffcfcfcfcfffffffffcfcfcfcffffffffffff0000ffff0000ffff0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffff0000fafafafafafafafaf0f0f0f0f0f0f0f0fffffffffffffffffffff0f0fffff0f0ffff0000ffffffffffff0000ffffffff
  | 2, 2 => 0xfffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x580c14090d8698080301004320660580c04010486182e0200858000660180802000a8198280301004001360900c0401000198060200824220660800c04010480180a0b01828120060200c04000781980803010041c0660680c0401060198160305024100660200c04070001980a040180802006
  | 6, 0, 1 => 0x580c140903069808030100410066018080209000ad85403010043c0660200c04290001980602008a0000661380802160001981603010044c0661000802250f0198062401004460060182812001101981603010040021610008021f0f0198080301004000660580c141d00019806020082438066
  | 6, 0, 2 => 0x1700c0401168198160301004122c6
  | 7, 0, 0 => 0x2c06020b0001e067000141603010e412007000141603010ec000f70002c060200800740670002c06021c824700670002c0602008dc000670002c0602008d8000670002c0602008d4680670002c0602008241c06700014160301024520070002c06020480066067000c81a0301004000670002c04010e820620670002c06020082418067000c04e0200824001370002c0602008245e067
  | 7, 0, 1 => 0x2c04010b00062067000141602008ec003170002c8c0301004000670002c060200914000670002c060200910000670002c4e0200894000670000c04010490c440670002c06020087c100670002c060200908000670002c04002083c620670002c060200800800670002c4002008243c0670002c0401000fc620670000c04011f0f444067000f00602008243c0670002c2e020087400067
  | 7, 0, 2 => 0x2c8e03010001e0670002c06020087400067000c0060200824101370002c060200938000670002c0602009341006700014162001004120070002c40020087c0006700014160301004004c7000c006021c824001370000c04010012c440670002c1a03010001e0670580c04010b0000c1a80002c060200874940670000c0401248004406700014160301024004870002c8e03010041c067
  | 7, 0, 3 => 0x15c60030100412007001584002008243c0670015408030100400067000080209040c4440670002ca803010045a0670000c040104864440670002c060200800a60670000c041d14800440670002c060200874325270002c060200874a206700014160301004a00070002c060200940700670000c04090403c4406700014060200894002270002c0602048009e0670002c0602008f85a067
  | 7, 0, 4 => 0x2cbe03010040006700158060200878820670002c060200820bc067000c0060200800821370002c060200968100670002c40020089400067000141602048001e31700014160301004ba00700014165c0180802007000c0060200940001370002cb60301004000670000c04010e82044067000140602009680022700164060200894000670002c060200824b00670002c0602008e082067
  | 7, 0, 5 => 0x2c0602008f4ce067001981a0301004000670002c060200864960670002caa03010047006700014160200874003170002c060200994000670000c04010b00044067000140602008ec0022700014166401808020070018c160301004126270002c060200984000670002c060200874006070000c04002083c44067000c8040112800620670000c0401000fc4406700014160301074000f7
  | 7, 0, 6 => 0x2c060200800d80670015406020003c440670002c0602009ac000670002cd403010040006700158aa03010043c067000c0aa0301004001370002c04250003c62067000141603010043e00700014160301004123870002c06020e8a43206700034060200800440670002c0602008ec100670002c06020088c10067001a4060200858000670002c06680087400067000080200208c444067
  | 7, 0, 7 => 0x2c060200800e60670002c0602009c800067000140602048001e2270002c060200824e27070002c540301004000670002c0602009240006700014ac0301004121e70015806020087c3c0670002c4e020087400067000c006020082470137000141603010049a0070002c280301004000670002c0602009bc100670002c060237074000670002cda03010001e0670011c06020080044067
  | 7, 0, 8 => 0x14160301004b40070002c060200800f00670002c06021c874000670002c060200800ee0670002c0602008243206700014060200874002270002c060200858320670002c060200894700670000c04013b0004406700010ea0301004000670002c060200824e81a70002c06020486c901a700014040104800622270002c060200820740670002c0602008dc100670002c06020080096067
  | 7, 0, 9 => 0x1f8060200824fa0670002c060a0486c000670002c06020086c821a70002c8e0301004320670002c040100130620670002c06020e800900670002c0602009f0000670002c0602009d886067000340602008000c1370000c04250003c440670002c06020e800f60670002cf4030100400067001580602008943c06700014160301004005e7000c0060200894001370002c0602009e400067
  | 7, 0, 10 => 0x2c060200a0c820670002d04030100400067001b4060200800440670000c045a0003c440670002c0668008009606700014160301004460070002c060200824940670002c060200a04000670002c040128000620670002c060200874008070002c060200800965270009c04010480044067000080225000c4440670002c400200874000670002cfe0301004000670001416030100410417
  | 7, 0, 11 => 0x2c080301004000670002c06023700096067000141603010043a1970002caa0301004361a700014160301004de0070000c040914800440670000c480200894000670002c060200824a20670002caa03010041c06700008025a000c4440670002c0602008250e0670002caa0301004180670002c0602008250c0670002c060242824000670002c068400824000670002c06020085800067
  | 7, 0, 12 => 0x2c060200825180670002c060200875160670002c060245074000670000c0409001204406700014160301004003a70002c06020080112067000141603010046e0070002caa030100506067000c0062401004120070002c0602009347a06700010060200874000670000c040104801101370002c041d0003c620670000c043904800440670002c060200874105270001416550180802087
  | 7, 0, 13 => 0xc00602048001e1370002c060200874700670002c0602268001e0670002c066800824000670002c04010f800620670002c0401048e0620670000c040128000440670002c060200934361a70002c06021480096067000c00602008dc0013700014160301004128370002cb80200800bc0670002c060211a340006700080040104800440670000c040100130440670002c0602048e01e067
  | 7, 0, 14 => 0x17006020080044067000141603010044a0870002c06020082436917000c0060200824009070015804010487862067000c0040104800621370002c040126800620670002c0602048a4320670002c060200894361a70002c0401048011e0670002c8e0301004006070002c060200820960670002c060203874000670023806020080044067001580602048781e067000141603010043a007
  | 7, 0, 15 => 0x2d2a0301004000670002c06022d0001e06700008021d000c4440670002c0602008f8320670002c06020090c820670002c060200895060670000c041d0003c440670002c060200825280670002c060200a4c000670002c0602370240006700014165b01808020070002c06020e8a410067001580602008743c0670002c060200a4800067000c006020087400137000081200078c444067
  | 7, 1, 0 => 0x2c0602008581006700014160301004760870002c060200875380670000c040104a6d340670002c060200894b00670000c04010f800440670000c0401048e0440670002c0602041041e0670002c0602008207e0670002c060200801320670002c04012d0006206700014160301005300070002c06020b0a4000670002c06024b824000670002d2c0200824000670002c06020003cbc067
  | 7, 1, 1 => 0x2c1a0301004100670002c04011d800620670002c8e03010a4000670000c040126800440670002c060200a2c960670002c0401118006206700000080301004000660002c060204800f60670002c06024f874000670002c040104104620670002c06020086482067000b8060200824000670002c0602049200c1a7002781a0301004000670002c0602118001e0670002c0602008013a067
  | 7, 1, 2 => 0x2c06021b8001e0670002c060200875480670002caa0301004320670002c06020088cb00670002c04010e864620670002d460301004000670000c0401128004406700014160301004004b70000c04010480144a170002c040137800620670002c8e0301004100670002caa03010201e0670002c06020e8641e06700014160301004124370002c060200a8000067000141603010047c3d7
  | 7, 1, 3 => 0x14160301004121970000c04012d094000670002c0602008741c0670000c040100178440670002c04010486c621a70002c0401000e8620670002c060200aa0000670002c04011b8006206700014160301074520070002d1c03010040006700014160301024100f70000c0401048794e0670002c0602008254c0670002c06020486c1e1a70002c0602000e81e0670002c0602008254a067
  | 7, 1, 4 => 0x2c0602008255a0670002c060200934320670002d5803010040006700158060200825560670000c040104104440670002c040104a0c620670002c060200aa800067000141603010043a08700010060200824000670000c040154800440670002c060200894860670002c060200874361a70002c0602009d8100670001416020082410317000c806020089410067000340602008003c067
  | 7, 1, 5 => 0x141603010042c0070002c060200a4c100670000c04012d001620670002c0602128201e06700014160301000820f70002c060200825600670011c0803010040006700014160301004003f700158b20301004120670002c060200825160670000c04011d800440670002cc80301004000670002d5e0301004000670000c040111800440670002c060200875060670002c06ae0082400067
  | 7, 1, 6 => 0x2c06020087400b770002c060200ad80006700014160d01808020070002c0602008016a0670002cda03010041006700154060200820440670002d680301004000670002c060259824000670002c060200824700670002c060200825640670000c04010e864440670002c4e0200824100670002c0401128206206700014160200800823170000c040137800440670002c06020089432067
  | 7, 1, 7 => 0x2c060200825761a70000c040122800440670002c4e0200940000670002c8e030101c000670002cea0301004460070002c0602048a41006700014060200824102270002c060200801740670001416470180802007000141603010057200700014165501808000f70002c060200934000670000c04010486c441a70000c0401000e8440670002d700301004000670000c04011b80044067
  | 7, 1, 8 => 0x2d8a0200824000670002c060200825881a70000c0401128018606700308160301004760070002c060200b04000670002c060200800984b7000c00602008580006700300160301004121b70002c0602008257e0670002c4e020080082067000141603010057c0070002c0602008017a0670000c040104a0c440670002c04010e800625270002c060200801780670002c06021c82410067
  | 7, 1, 9 => 0x2c04011f0f4620670002c060200825380670000c0401128204406700014060200800822270002c060200801920670002c060200b20000670002c060200968000670002c0602008018e0670002c06020088c001370002c400200824100670002c060200820980670002c06020490c1e0670002c0602008258c06700014160301004ec007000146403010044a0070002c06020492010067
  | 7, 1, 10 => 0x2c4e0200824700670002cb80301004100670002c0602048641e0670002c06020088c000670002c060200b38100670000c04012d020440670002d9a03010040006700014160301094000f70002c04010012c620670002c060200874860670002c060200aa4000670002c06020012c1e0670002c060200940100670002c060200825980670002c040104801960670001416030100594007
  | 7, 1, 11 => 0x351a60301004120070002da40200824000670002c040104864620670002c060200b440006700014166d01808020070002c06020e8201e0670002c060200b40320670000c04010e8004452700014aa0301004002270002c041d1480062067000c8060200858000670002c400200800820670002c0602008019e0670002c04090403c6206700014162701004120070001416020089400317
  | 7, 1, 12 => 0xb8aa0301004000670002c06020082548067
  | 8, 0, 0 => 0x580c04016c024000680580c04010e800100680580c04016b8240006805b58060200824100680002c060200824361a70002c060200800740670002c0602008dc0006705808020900020620680580c040104800320680580c0401048000cd580580c040104800bc0681902c060200824100680580c04012d024000680002caa0301004100670580c040104801440680580c0409000201e068
  | 8, 0, 1 => 0x580c040104801b60686d02c060200824000680580c04010486c100680002c060200825060670580c04010e800960680580c04d900874000680580c04011f000820680580c04010488c0006805b5806026c804120680282c06020089400068018080209000880c5281802caa0301004000682b00c0401048004406805809b201048006206800014160301004120870580c04010482082068
  | 8, 0, 2 => 0x6e00c040104800440680580c0401048014e0680580c04010e824320680580c0401048000cdf81902c060200800820680580c040104801bc068028c0160301004120080591cea0301004000680580c040104800e80680580c04d900824360681802c060200824700680580c04dd0082400068059540602008007a0680580c04090d8009006805b70ea0200824000686102c06020082400068
  | 8, 0, 3 => 0x7082c0602048001e0680580c0409000781e06805950aa0301004000680580c04010d800820680282c0602008ec000680580c040104800740687002c060200824000680580c04011b824000680580c040104a6c00068059540602008f8000680002c0602008941006700014160301004004170580c0401048200c7080282c060200824003d805b58060200800820680595406020082410068
  | 8, 0, 4 => 0x580c04010e8003c06872014160301004120080580c0401048018606805b8c0602008240006801808020900089340680580c04010e858000680580c04016802400068058080209000786206801809b2010480044068059b4060200894000680282c0602008f8120081802c060200894000680282da60301004120081902caa03010040006801808020900020440680580c040104801c4068
  | 8, 0, 5 => 0x282dac0301004120080580c0401048204406805809d001048006206831814160301004120080595406020086c000687382c060200824000680580c04e600874000683302c06020082410068028c8160301004120080580c040104820680686a02c060200824000680002c060200874005270580c04e5008241006800014165501808020077082c060200874000680595406020080082068
  | 8, 0, 6 => 0x580c040104801d40680580c040104800e20680580c040104800c40680282c040104800620680002c060200824860670002c0602008f87a0670282c060200824360083302db80301024000680580c0401048000c6080580c04011f094000680282c0602048001e0680591c060200874000680580c04e800874000680580c040104801d20680580c040104894100680282c06020082400418
  | 8, 0, 7 => 0x5b5806020089400068059d4060200824100680580c040100104440680580c040104801e20680282caa03010041200805bc0060200824000680580c040104bbc000680580c04ee00824000680580c04ed00824000680580c040104801d80680580c0401048000ceb80002c060200800960670282c060200874000681902c060200894000683302c060200800820680580c04010480110068
  | 8, 0, 8 => 0x2c060200874100673302caa0301004000680580c0401048200c1a87a82c060200824000680002c040104820620670580c04011286c000680580c040104801e80680002c060200824320670580c04f300824000680580c04f200824100680002c06020e8a4000670580c04011a824000680002c0602048201e067000141603010044a0077080c040104800440680180802090007844068
  | 8, 0, 9 => 0x580c04f200800820680580c040104801340680280c040104800440680580c040104800960681802c060200874000680002c0602001041e0670002c0602008007e0670299816030100412008059d40602008008206805954060200894000681802c0401048006206805954060200800440680580c0401048200c1387082c060200824860681802c0602048001e06801809d0010480044068
  | 8, 0, 10 => 0x18080209000880ca180580c041d048a4000680580c04010e8007a06805954060200800bc0680580c0401001040c1a80282c0602008244a0080580c040104801560680002c040100104620670580c04017b824000680282c06020082400228058080209000f4620684f02c060200824000682b82c060200824000680002c0602008580006700014160301004760077b02c06020082400068
  | 8, 0, 11 => 0x580c04fb00824000680000c040104820440673302c060200894000681902c0602048001e0680580c0401048000c8080002c8e0301004000670002caa03010001e06705808023e04800620680580c04010e8241006805be8060200824000680580c0401001040c13805964060200824000680580c0401048000cf980002c1a0301004000670580c043e048001e0680580c040104801f0068
  | 8, 0, 12 => 0x1902c060200874000687f02c0602008240006800014160301024000f70580c0401048000cfd805bf00602008240006805b580602048001e0680580c04011280044068059540602008000c1a80282cea0301004120080580c0401048780c1a81902c04010480062068330c0060200824000680580c040100104740681e02c060200824000680580c04011f074000680595406027900400068
  | 8, 0, 13 => 0x5b58060200874000680282c060200824001a80580c04012d000440680580c0401048200c5280002c0602009d800067000141602008240031705808020900104620682b02c060200824100680580c04090d8001e0686101416030100412008000c806020089400067059540602008000c1380580c040104858000680282c060200824760080282c060279004120081800c04010480044068
  | 8, 0, 14 => 0x59540602048001e0680580c0401268000c1a83f02c060200824000680580c040104800700680580c04010e86c000680282c060200824001382b02c400200824000680580802090d800620680000c040100104440670583406020082400068018080209000f4440687f82c06020082400068000141603010043a0070580c04010e800820680580c04e600824000680580c0401049c410068
  | 8, 0, 15 => 0x2b02c0602008008206805c08060200824000680580c0401048005a0683302c0602009bc000680580c04f2008940006801808023e048004406805b700602008241006870014160301004120080580c0401118940006805c04060200824000680002c0602128001e0678002c060200824000680580c04011a82410068059d4060200894000680591c060200824000680580c04016c09400068
  | 8, 1, 0 => 0x6b00c040104800440680282c060200874120086a014160301004120080580c0401128000c1387082c0602009d8000681900c040104800440680580c0401048000c9180002cda03010040006700154060200800440670580c040100105d40680580c0401128000c1a80580c0401048020606805954060200874000682b00c0401048003c0680002c040112800620671802cea030100412008
  | 8, 1, 1 => 0x3302c060200874000680580c04090003c440683302c04010480062068059540602008000c5280180802090d800440682b02caa0301004000682b02c0602008243c0681802c0602008240013805b700602008008206805c1006020082400068059540602008000c608000140602008240022701808020900104440680580c04d900824100680580c0401048000ca181800c0401048000c138
  | 8, 1, 2 => 0x59b4060200824000680580c04010e894000680580c0401048f40c1a82a80c040104800440680580c04010e800440680002c060200800980670282c060200824005280282c060200824006280580c0401000208206805808020912800620680180a0a01048004406802958160301004120082b02c06020087c00068058080209000c44406805b7006026c824000680580c04010480176068
  | 8, 1, 3 => 0x282db80301004120080580c04010e800320680580c040104800fa0680000c04012d000440678400c04010480044068059d40602048001e06805bf0060200824100680580c480200824000680580c040104800ce0680580c040183824000683482c060200874000680002c060200940000670000c040112800440670580c04d9008008206805c18060200824000680580c04010480188068
  | 8, 1, 4 => 0x2c06020e8001e0670580c04011b8000c13805809e40104800620680595406026c804000680580c04d9008243c06805b4c06020082400068059d4060200874000680580c04090003c0c1a80002c04090003c620670580c04f200825060680002cb80301004000672b02c060200894000687082c0602008241006805954060200800100680580c0401048781006805c2406020082400068
  | 8, 1, 5 => 0x580c0401001040cfd88582c0602008240006805b580602008240c1a80002c04010e8006206705950060200824000680580c04e800824100683f02c060200824100680580c04090003c0c1387202c060200824000680282c06020082400088058080209000c40c1a84f02caa0301004000680580c04f200874000680580c050a00824000680580c04010486c001a83300c04010480044068
  | 8, 1, 6 => 0x2c06020087c000670002c060200824700677082c060200800820680580c04010e8000c1380580c0401000788206805be8aa0301004000680580c040104c30000680580c04010486c0c1a83182c0602008240006805b70060200894000680580c0401048000c908058080209000c40c1380580c0401048010606801808020912800440680282c06026c804120080580c04010e8000c1a8
  | 8, 1, 7 => 0x580c050500824000680000c04090003c440670580c04d900894000680580c041d048001e0683a80c040104800440688702c06020082400068001580602008243c067000c0060200824001370002c0602009340006701808020900089620681802c4e0200824000680580c0401128001006805c340602008240006801808025a048004406801808020900288440680282c06020082410068
  | 8, 1, 8 => 0x2b02c0602048001e06802b84160301004120081802c06021c824000680282c060200824001e80580c0401048000cb780000c04010e80044067059541a030100400068018080209000880c1a80282c060200800820680580c0401048000c708000080209000c4440670580c0401048021e06805808021d0480062068059540602008003c0680580c0401680740006801809e4010480044068
  | 8, 1, 9 => 0x2b02c060200874000680580c040126824000680282c060274004120082b02dac030100412068058080209000c40c528059540602008005a0680180802094d800440682b02c040104800620686002c060200824000680002c060200800bc0670002c060200968000671802c060200824100680591caa03010040006805c2006020082400068018080209000880c1380595406027400400068
  | 8, 1, 10 => 0x580c04011f024100681802c060200800820687082c060200894000680580c0401128003c0680002c0602008ec000671802c060200940000680580c040104800860680002c06020088c000670580c040104820fa0680580c04011f0007a0688802c060200824000680580c04010e8000c5280002c060200820820670282caa0301004000680580c04e500824000680580c0401048f410068
  | 8, 1, 11 => 0x2c0602008743206705b70060200874000680002c0602009bc000673482c0602008240006801808021d0480044068
  | 9, 0, 0 => 0x7082c060200824000680580c0401048003c0680580c04d900824000680580c0401048001006805b70060200824000680580c0401048000c5282b02c060200824000680000c040104800440670580c04010e824000680580c0401048000c1380002c060200874000670580c0401048000c1a80002c040104800620670580c04f200824000680002c0602048001e067059d406020082400068
  | 9, 0, 1 => 0x3302c060200824000680002c0602008940006705954060200824000680580c04010486c0006800014160301004120070580c0401048008206805b58060200824000681902c060200824000680002caa0301004000670580c04011f024000680002c060200800820670580c0401048007a0681802c060200824000680002c060200824100670282c060200824000680580c04e80082400068
  | 9, 0, 2 => 0x580c040104894000680580c04010480044068
  | 10, 0, 0 => 0x2c06020082400067
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 58
  | 7 => 76
  | 8 => 76
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0003fc03fc0f00e7ffffff800000000000000000000000003ffffffffffffffffffffe00000001e0fc00000000000000ff00000000003fffffff000000000007ff80001fffe0007ff800000003f03fe00ff00ff03f03e0001e79c701cf36666666d965a
  | 0, 1 => 0xfffffff03f007fc03fc03f03f0000079e000003c1999999b61863c000000003c1f80000000000000001e01c701cf36666666d8618ff00000fffffffc0000000000000000007ff87001ffff9807ffebc3c3f00003c1f8f0f0f0e3cf39fffe18638fe30c9999999269a5
  | 0, 2 => 0xff00000000003c3c3c3800007f80000000783f000000000000003fffffffc3e07ffffffffffffffffffe001e0fc000000000000ff0000000000000000000000007800000000783f000000000000003fc30f8e039e633333324d34a01ffffffffffff800000000000
  | 0, 3 => 0xf000f00000f07e30303030c30c000000071c073cc000000000003ffffffc003c1f8f0f0f0e3cf39fe01e7838fe30ce666666d965afffffffe380e79b3333336cb2d000079e000000000000000000000003cf000001e0c0c0c0c30c300001e7838fe30c9999999269a5
  | 0, 4 => 0xff00000000000000000000000787f818e380fc38787878e38e7c000000003c1f8000000000001fe000000000000000000000000fffffff000f07e000000000000007ffff80000001ffffffffffffc3c3f03ffc3e070f0f0f1c30c6000000000000006666666c0000
  | 0, 5 => 0xfffffff1c7f1864cccccc9fffff80000071c7f3fc0000000000000003c0000001e0ccccccdb0c31fffe187c701cf36666666d965aff0000000000003ffffffffffff800780000783f1999999b618600000000003c000f000f003c039e01e07e001e0fc0787878e1863
  | 0, 6 => 0xfff0fc0000f07e3c3c3c38f3ce7ffffe0000783f1e1e1e1c79e73fffff0c71fc7f9f3f3f3e7df7be1e0180001e00c181818106184fffffff03800798033003603207ff87e07fffffffe1e1e1c79e73fc03ffffffffff00000003ffffffffffffffffff800000000000
  | 0, 7 => 0xfffffffff0f81fffffffffffff8787fe71c7f3fdf9f9f9f7df780003c0000001e0c0c0c0c30c31fe01e79fffffff8000000000000000000000f07e3c3c3c38f3ce07800007ff87c0e0000000000000000003f03fe000000000000000001e79c701cf3000000000000
  | 0, 8 => 0xfffffff000f07e3ffffffff3ce787fffe000783f1ffffffff9e73ffffffc003c1f8ffffffffffffe1e1f80001e0fc7fffffffffff0000000e380e79b33333360000787fffe000783f1e1e1e1c79e703c3c0ffffc3e070f0f0f1c30c61e1e001ffe1f038787878e0000
  | 0, 9 => 0xfffffff03f007fc000000000007f8079e000783f1818181861863c3c3ff0003c1f8f0f0f0e3cf39fffffffffe1f038787878e18630000000fff0f81c3c3c3c70c31800079e71c073cd818181861863c3c3ff0003c1f8fcfcfcfbefbc0000001c001c0066006601901a
  | 0, 10 => 0xffffffffffffffffffffffffff8079e7fffffff999999b6596bc3fff00003c1f8ffffffffcf39e1ffff9c71fcff7ffffffff7deff00000fff0f81c0000000000078787e000000000000000000003fffc30c003c01830303020c309e1e1f80001e0fc000000000000
  | 0, 11 => 0xf0ff000000f07e3ffffffff00e078001ffff87c0e00000000618c0000000003c1f8f0f0f0e3cf381ffe07fffe1f03fffffffe18630000000000f07e3ffffffff3ce787ffff800783f1fffffffffffc00000038e039e60000000000000001e7800000f0000000000000
  | 0, 12 => 0xf0f0031c7018040c0c0c10410ff800007ffffffffe01fe07e07ffc00000003c1f8f000f003c03801fe000001e0fc7fffffffe79c0000f3cfffffffffffffffffff800000071c073cd999999b6596bc3fff0c003c1f8f3f3f3e7df7be1fff800000000000000000000
  | 0, 13 => 0xf000000000f07e3c003c00f00e00000007ffffc0ffe1ffe3fe1ffc3fc000003c1f8fffffffc00001e1e007ffe1f038787878e1863fffffff000f07e30303030c30c7ffffe0000783f1ffffffff9e73fffffffffffffff0f0f0e3cf380000001ffe1f03ffff878fffe3
  | 0, 14 => 0xfff0f81c00000000c31f878000000783f1e1e1e1c00003ffffffc0000000fffffffc0000000000038fe30c9999999269a50fffffffff0f81fffffffffffffffffff800783f1e001e0078073ffffffc71fc61933333324d34bfffe1860000000000000000000
  | 0, 15 => 0xff000fff0f81ffffffff0c31ffff861fffffffe66666649a697fc0000071fc619000000000001e000000001e0fc000000000000fffffff000007e003c003803c0787ff80000783f1fffffffe1863c3c3ff0003c1f8fcfcfcfbcf381e01fffffe1f0380000001ffff
  | 1, 0 => 0xf3ce000e0033333336c80d7fff8618fff8ffe67fe67f9bf940000003f03fe00ff00ff03f03e0000001ffe00007fff8001ffe00000f3ce000e0033003300c80d787ffe0000783f0000000000003c003cf0003c1f8000000000001e1e1ff80000000000000000000
  | 1, 1 => 0xff00f3cfffffffc0000000cb2d787ffff800783f1fffffffffffc0000000003c000000000000001fffe00038fe30c9999999200000000f3cfff0ff9f3f3f3f7cf3d80000007007f001f801f807c07803fffffffc3e07fffffffffffe000000000000007fffffffffff
  | 1, 2 => 0xfc7ff867fccffc9fcdf807f80000000001fffffffffffc3ffc003ffc3e07fffffffc00000001e79c701cf36666666c0000fffffc3000f07e3c3c3c38f3ce78787fe000783f1e1e1e1c79e700003cf00000000000000000001fe000000000000000000000000
  | 1, 3 => 0xfc0ff803c003c00f00e7ffffe07fffffffffffffff9e73fffffffffc3e070000000030c7fffe187fffff0f9f9f9f9e79e700fffffe380e79bfffffffffff800079e00000001999999b659680000003ffc3e07000000000001e000000001e0fc78787871e79c
  | 1, 4 => 0xff0c300000000cccccc934d2ffff8618e3f8c33fffffffffffffffc30c703c60033003300d00a0001e79c001cf066606661961af0fffc0000f07e3fffffff00007ffffff80000001fffffffffffc03ffffc0000000000000000001e1ffffe001e0fc787ff87fe7fc
  | 1, 5 => 0xfffffff000f07e3fffffff000000000007ff80001fffffffffffc0003cf38e039e6cc00cc032035ffe1f80001e0fc78787871e79cfffffff1c7f1867ffffffffffff8787e0000783f1e1e1e1c79e73c3ffffc003c1f8f0f0f0e3cf39ffe1ff8001e0fc78787871e79c
  | 1, 6 => 0xfff0fc0000000000000000000078787ff800783f1e1e1e1c7fffc0000003ffc3e07fffffffffffe1e00001ffe1f038000000000000000000fc0ff803fffffffffffffff8618e3f8c3200000000000003c3f000000000f0f0f0e3cf380001fffc701cf36666666dffff
  | 1, 7 => 0xf3ce380e79bfffffffffff8000780000783f1e1e1e1c79e703c3c0ffffc3e07000000000001fffffffffe1f03800000000000fffffffe380e79800000000000078001e7ff87c0e18181830410803c0000003c1f8f0f0f0e3cf39e000000001e0fc7f807f81e01c
  | 1, 8 => 0xf03ffff0f81c3c3c3c70c31800079e71f873ff99ff99fe5fe803fc30c0000000fffffffcd34bffffffe00000f0606060618618000f03f000000003c3c3c70c31f8787e07ffffffffffffffffffffffc000003c1f8f0f0f0e00001fffe187fffffffffffffffffff
  | 1, 9 => 0xf00000fff0f81c3c003c00c01f878060000783f0606060418613fffc000003c1f8fffffffc00000000001c701cf36666666d901aff00ffffffffffc000000000000000000000783f00000000000003c00003ffc3e07000000000001ffe1f80001e0fc78787871e79c
  | 1, 10 => 0xf000000e38fe7f800000000000007ff9e71c073cdfffffffe596bfc03cf00000000000000000001fe00001fffffffffffffffffff0000000fffffffc00000000000007f80000000001fffffff80003ffffffc003c1f8f0f0f0e00001fffffffc71fcff7e7e7e7df7de
  | 1, 11 => 0xffff0000000000000000000000007ffff8000000001fe01f81f800000003fe3ffe6ff00ff03f03e01fe001f81ff007ffffffff81f0000000fffffffc0000000fffffff87fe7ffffffff9f9f9f7df780003cf3fe3ffe6ffccffdbfcbfe001e79c71fcff6666666d965a
  | 1, 12 => 0xfff0fc0fffffffc000000000007fffffffe07fff1ffe1ffc7fe7ffffc30ff1ffe19ff33ff27f37e01fe001ffffffffffffffffffffffffffe380e79bfffffffcb2d000078071c073cd818181861863fffc003ffffffffffffffc00000000001fffffffffffffffffff
  | 1, 13 => 0xf0f0ffce380e79b3333336cb2d7ffffffffc7ffcdff99ffb7f97ffc00003f03fe00ff00ff03f03e0001e7800000006666666c000000fff3c0000000000000000000000001e71c0700c18181830410800000000fc01ff00ff00fc0fc1e1e1f81f81fffc7ff87ff1ff9f
  | 1, 14 => 0xff00000fc0ff800000000000007ffff9e7ffffffffffffffe596bffffffffffffffff00ff03f03ffffe18600e000c8019801201a0f0f0ffcff8ffffbfff3ffeffefffffffffe07fc01fe01fe07e07c0003ffc000000000000003ffffe1fff8000000007ffffffe0000
  | 1, 15 => 0xff00f00ffffffff0303030c30c7f8079e7fffffffff99ffb7f97c3c3c0fc0000000000000000001fffe18638fe30cfffffffe69a50000000ff8fff9800000000000787ffe07e07fff1fffffffffe7c000000000000000000000000000000001c701cf366006601901a
  | 2, 0 => 0xf0f0fc0e38fe7fbc3c3c38f3ce007ff80000003c1fffffffe186003ffffff03fe00fffffffffffe01ffe7800000007ffffffe0000ff000c31c7f1864000000034d2807f80071c073cdfffffff8000003ffcf3fe3ffe6fffffffffcbfffffffffffffffe666666d965a
  | 2, 1 => 0xff00000e380e798000000000007ff87e07fffffffffe1ffc7fe7ffffc0000000000fffffffc0001fe01e79c701cf36666666d965affffffffffffffffffffff0000000079e7e07fc01fe01fe07e07fffffffff03fe00fffffffff03e01ffffe00000007fffffffffff
  | 2, 2 => 0x1fffe001ffffffffffffffff81f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2222145fc0ff883fc03fc0fc0ffffffffc9244a095555552575dc0000001b6ddafb5555556d4511ff11041fffffffaaaaaab6a28888ff41049244a4ffffffff000022221457ff90091fffe0007ff808888517f03fe20ff00ff03f03e2223e79c703cf36666666d965a
  | 0, 1 => 0xddddeba03f0077c03fc03f03f00888f9e71c0f3cd999999b6596be222001b6fdbfb5555556d45102223e61c703cf36666666d8618ff88820fffffffd555555b514433331e7fffdf8d1ffffdc07ffffc3c3f00927c9f8f0f0f0e3cf39dddc18638fc30c9999999269a5
  | 0, 2 => 0x88ff41049244a4ffffffff00007fc44105b6fdbf8a0a0a0c28a2001ddf7c0000000aaaaaa92baefffffffffffffffffffffffffffff8882092489410000000000007cc441077dff7feaaaaaada8a20459a38f8e079e666666649965a00eefbedb6ed7dffffffffffff
  | 0, 3 => 0xf090f00249f27e34343438d34c088041071c0f3cc888888920823ffffffedb7edfcfafafaf3ffffdd32e3838fc30cccccccdb34d2ffffffff3c9f79bbbbbbb6efbf8888f9e410042091111112451484447cf28a069e4c8c8c8d32cb42223e791c6d18eccccccdb34d2
  | 0, 4 => 0x88ff41049244a4ffffffff00000f0f7819c709fc38787878e38e7c202000927c9f8505050614511ff11041b6d9bcbaaaaaab60000fffffffb6dfb7f3ebebebcffff803bbef800000015555552575dfc3c3f0124a1303a5a5a58e8a2911328209248949eeeeeefe0000
  | 0, 5 => 0xeeee3cf1c7e1864cccccc9befbfcc441077dff7feaaaaaada8a204047c4186059e2ccccccdb0c31dddc186e392e7133333324cb2dff8882092489410000000000007c4cf8836dfb7f7bbbbbbfe9a608888516d03ec20fa00fa03f03fe10f03e493e4fc2d2d2d38baeb
  | 0, 6 => 0xfff8fe0b6dfb7f3c3c3c38f3ce7fffff85b6fdbf9f5f5f5e79e73fbfbf0cf3fcff9f3f3f3e7df7bc1c0180083c00c181818106184ddddeba03c0071803b803603b07ffc7f07fffffffebebebdf9e71dc02fbedb6ed6c00000003ffffffffffffffffffffffffffffff
  | 0, 7 => 0xf7f7ffdb60d81ebebebe7aebbf8f8ffe73cff3fdf9f9f9f7df784043c0082049e0c0c0c0c30c31ff33e79fffffffeeeeeeffb6da0000000249723e14141418514407840106db06c0e0a0a0a1800008888517f03fe20ff00ff03f03e2223e79c703cf36666666d965a
  | 0, 8 => 0xfffffffffffffffffffffffffffcffffe77dff7ffffffffffdf7bffffffedb7edfcfafafaf3ffffe1e1f80493e4fc78787871e79c1111c30e381e79b333333641047cffffe534fd3f9f5f5f5e7df783c3c0ff6d836070f0f0f1c30c61e1e061b6c1b038787878e0000
  | 0, 9 => 0xddddeba03f0077c03fc03f03f07fccf9e5b6fdbf9b1b1b1e6db6bc7c7ff29a7e9fcf8f8f8f3efbdfffffffb6d1b83d7d7d7cf5d7700000004920480c141414300000888f9e71c0f3cd999999b6596bc3c7f70927c9f8f8f8f8f3efbc444428be013e1077007701d81f
  | 0, 10 => 0x777df6db76beffffffffffffffccf9e7fffffffbbbbbbfedb6be3fff41b6fdbfbffffffffcf39f3ffff9df7fdfffffffffff7deff88820db68dc1c1414143000078787e000040201414141051453bbb830c517841832323220d34be1e1f80493e4fc78787871e79c
  | 0, 11 => 0xf8ffd506dbf6fefffffffff14e0380017c920480800000000618c8080500927c8f8f050f063c5391ffe87fb6c9b4bfffffffe186300000006db76bed555555b5144787bfef924f93f1f5f5f5e7fffe6622083ae97bf75555556d04102223e7945034f264646469965a
  | 0, 12 => 0xe0e003186018040c0c0c10410ffd54b2fffffffffeabfedfea7ffeaa596db7edfcfa50fa63f53f11fe820db6ed7dfffffffea2881111f3cefb7efff777777fdb6d000000030c0b1c4888888920823c3dbf0c927c9f8f2f2f2e3df7bf1fffa00010080555555494514
  | 0, 13 => 0xf0a0940249f27e3c143c18f14e11110a2fe97fc47fe0bfe1fe07fe3ff041b6fdbfbfffffffd45101c1c006b2c0b01838383860821fffffffb6dfb7f3ebebebcffffffffff87fffffffffffffff9e73fffffffffffffffffffffffffe8888515ffe4925ffff8287ffe0
  | 0, 14 => 0x7878600124f93f1e1e1e1c28a23fffffff6db3797fffffffebaee0000000186c10c88888892208007777ff92409012aaaaaa4aebbfffffffdb6fdbf9f5f5f5e7ffffffffffe79fa71dbbbbbbb6fbefdddc1862090200111111004925
  | 0, 15 => 0x88ff41049244a4ffffffff00007ff7471fffffffeeeeeeedbaeb7ba2000071f8619111111244101e3010414d3f4fe28282830a288ddddeba02d0077003e803c03f07c7ff8836dfb7f7fffffffe9a63c7c7ff39e7f9fefcfcfcfbefbc0e007df2481202000000015d77
  | 1, 0 => 0x1111f3ce301e69b3333336ca2d77770618eff0db666ee66d9ae94cc8a597f83ff24ff00ff03f03eaa89555ffe50a67fff8001ffe01111f3ce201e4933223324ca2d7c7ffe836dfb7f7ffffffff9e73c647cf29a7e9fcd8d8d8f36db5e3e3ff90411082545454495556
  | 1, 1 => 0x7700b2cb6dbb5b00000000db6d7c7ffefb6dfb7f7fffffffffffc8888516d03ec20fa00fa03f03fdddc00038fc30c9999999220801111f3ceba1ef9f3737377cb2d11110a2fa07f841fc01fc07e07c01ddf7d2481203afafaf9ebaee00000000000000000000000000
  | 1, 2 => 0x2222145fc3ff8e7fc47fc9fc4fc47fa0824922527fffffff800023ffd0c36d93697fffffffc00002223e79c703cf36666666d965afefefc334df37e3cbcbcb8f7def9f9ffedb4fdbf9f5f1f5e7ff7ccccfdf64822504aa88aa92b8afff552cb2491282550055015817
  | 1, 3 => 0x2222145fc0ff883fc03fc0fc0fffffff87fffffffffffffff9e73ffffffe4922504aaaaaa92baefdddc186bafcb0d9b9b9b9669a51177fffe381e79bbbbbbb6efbf8008b8e00000001111111245148000000124812030505050c0001e101000493e4fc28282830a288
  | 1, 4 => 0x660c30000000088888802492f7770618e3f0c3266666649a697bbb830c713860033223300d24a2223e79c503cf266646669965af8fffd06dbf6fefffffffff3ce7ffffffc9244a095555552575dc01ddf7c0000000aaaaaa92baefe1ebfb4493e4fc787d7879e7fc
  | 1, 5 => 0xffffffffffffffffffffffffffa2221457ff90091fffe0007ff804447cf38e079e6ccccccdb2cb5fff1fc1ffffffffafafaf7e79ceeff7df1c7e1866eeeeeedbefbf8f87f0534fd3f9e1e1e1c79e73c3dff7c927c9f8fafafaf3fffffff3ff96dbf6fe7c7c7c79f7de
  | 1, 6 => 0xfff8fe0924894128282820a28a78787e7924f93f1e1e1e1c7fffc000000124812030505050c00011f10041b6c9b4baaaaaab600002222145fc0ff883fc03fc0fc0ff7770618e3f0c3266666649a69401c1f000000000a0a0a0828a282223fffc703cf36666666ddf7f
  | 1, 7 => 0x1111f3ce381e79b3333336cb2d0808780124b93f1a1a1a1c69a603c3c0ff6d836070f0f0f1c30c7fffffffb6d1b83d7d7d7cf5d77ffffffff3c9f79bbbbbbb6efbf878481e6db06c0e1a1a1a38410a03c1000925c8f8f0f0f0e14511f155280db7edfdffaaffb7e29c
  | 1, 8 => 0x701f4920480c3c3c3c70c318888f9e71d8f3ff99bb99fe5b6a23fd34d2491293fffffffc924bfffffff65936f275757569df7f000701f0000000028282840c31f8787e036dfb7f7ebebebdf9e73ffff0c2db7edfcfafafaf14511dddc186fbfef7dbbbbbbb6ebad
  | 1, 9 => 0xf0a025db60d81c3c143c30c01f870460124f93f0e0e0e0c38e33ffff0c3ffffffffffffffd45102223a69c703cf36666666d921a7700befb6dbb5b00000000ffff8000000124b91f0a0a0a0c28a201c000824902404000000000001fff5fcb6dbf6fe7d787d71ff9f
  | 1, 10 => 0xf180820e79fe7f9515151a51444cfff9e75d2f7effffffffe596bfe67cf249225048888889228a5ff11041fffffffaaaaaab6a28800000006db76bed555555b51444cffe186592672ffffffff80003ffffffedb7edfcfafafaf3fffffffffffefbfeff7f7f7f7dffff
  | 1, 11 => 0xffffc3092489412aaaaaa40000002ab4d00000000015401201580cc8a597fe3ffe6ff44ff4bf43f55feaabfa5ff59fffffffff81f0000000249321a0000000051447ffcffe7ffffffffbfbfbffdf78cccfdf7fe3ffe6ffccffdbfcbfe323e79cf3fcff6e6e6e7db6da
  | 1, 12 => 0xfff8fe0ffffffffd7d7d7bf3ce7ffffffff6ffff9fff5ffe7ffffbbb871ff1ffe39ff33ff27f37f11fe820db6ed7dfffffffea288ffffffffbedffdffffffffefbf888879071c0f3cd898989961863ffff0c3ffffffffffffffd4510444428bfb7ff7dffaaffb7fa9f
  | 1, 13 => 0xf1f1ffce389e79bb3b3b36ebaf7ffffffffe7ffcdffddffb7fdfffeaa597f93ff24ff00ff03f03e2223e7986018c36666666d145299fff3c82008412aaaaaa48a29008081e6180600c181818304108000000006c00db0055006c0501e5e5f8bf93fffc7ff87ff1ff9f
  | 1, 14 => 0xff88820fe4ffc91540154050047ffff9e7ffffffffffffffedb6bffffffffffffffffffffffffff999810400e000c8019801201a0f3f3ffdff9ffffbfff3ffeffeffffffffff27fe49ff55ff27f5fc0000f3c000000000000002baeff1fffa092589c9ffffffff4514
  | 1, 15 => 0xff98f20ffffffff575757bd34c7fddfbeffffffffffbbfffffb7c3c3c0fe49024040a0a0a1030c7ddfe9a6bafcb4dfffffffe69a53300820ff8fff99551155251047d7ffeafedffff7fffffffffe7c440208208021040000000000002201249c703cf366226625921a
  | 2, 0 => 0xf1f0fe0e79fe7fbd3d3d3af3ce4c7ff8834d2b7e7fffffffe186089ddf7ff03fe20ffaaff93faff33ffe7996499cbffffffff145266000c3145a1020000000034d2ccffe1875d2f7effffffffa0822efffdf7febfff7fffffffffcbfffffffffffffffffffffffffff
  | 2, 1 => 0xff88820f3c9f799111111241047ffd7f2ffffffffffebffdffe7fffff0c36db3797fffffffc0001ff33e79e793ef36666666d965affffffffffffffffffffffffff9999fbeff07fe49ff11ff27f17fffffffffdbffb7fffffffffaff11fefbe9248949ffffffff5d77
  | 2, 2 => 0x1ffffaebffffffffffffffffa9f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 273 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 273 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 273 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 273 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 33
  | 7 => 503
  | 8 => 569
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xab94f136
  | 6, 0 => 0xf5ef671bf1c26d44f1135703efced604e6aa2290c98b5632c31623a8b02c35a4aada023ba7f29fa9a763cdfa941812cf862d3f277d498184724630206ec2e246674b419866169b51660a52e65efe8c3c5e982d8d58dd0f385084b18a4cd26ae93d552bb139de84f1319ed20f2d3482bb27e7fc841e572e2b1df5ec8119c87e380ae0a36a
  | 7, 0 => 0x1931313f191c3bc918c949bb1841cfef17c27b88174d79111656649f161db57d1598aa301581e159154b3fed15192c5f14e9bf2214d7ac8414a2713213a9910b13207f3a12d1ff7e12373fbc12244500120d0f3e11ed677b11a83f7a11925abc118ed725105fae6e0ff995ac0f6354fd0f61ffad0f3ad1d20e51954f0e1b81cd0e150fb00e0758090dd501a00da73adf0d9fcfca0d6560e50d5a67ef0c7697f70c51f0e90c09eee00bf9b96f0a91bd8309e815d9099da510097a4108090bc32608d2564308574190080ed280053fd1390539131c04dec94f04c9cdcd03b6601303a37668039ca40c02dd72760211cb3201d9bbc600e345410099c770008cadbf
  | 7, 1 => 0x38c026b3380140bd37ffac0336c2c6103636526735fecd0834fe19b334d6e723347febe2346607f8341697003313e5fc328181fc327e91ab32607e9c31d1d33130e893b330e7574830be63352f9746aa2f8cbdb42f3605002e5488252d62ead42d121e5d2cc663a72cc34e332cb24ee02bb7946e2b51879f2b1cab072ac8d3692a9d14172a6230c029e3487529cf483329872c7129460327289969d027c49a3a265d765725b64e9e255a329a254d36b024a7126b22ee6797226d897321fc0c0b20f3be7620a9d5a3208cfc252086e9f01f732c101ebb6f221df8bd821d1043301d0e8a871caf01861c7cdbcc1bf5e1041b556d811afada881a8ed1bd19352012
  | 7, 2 => 0x5bb0e8485b5bdba75b4549cd5b0e71645a9addfb59b96e7759a76ea1574878fc56e1778d56b5173b56b3e7e0566de42455e5f96d5525312453fe5022531d996652ffcd5b52e892b351bceae651b27c0b51920652515cfca9513ee17651234980511fbe8b50fdfb1e50a36825508cb8124f69438b4e04f6154d8ff10f4d599d444cafc42b4c83a5fa4b4da9734ac1b9fc4a2e3ff74966a7df494dc8ea494aa0a1493c1125485aadf0484b38dc47f7571e47d4fca945c7f05645553f884539ae08446036eb43c02be143a802d2405c40e3400d907f3fb540213f674cd43da1925e3d79f0be3ced208a3c2e3a943b9698793b8dcda23ab1f08239fa21cc39a231d3
  | 7, 3 => 0x7e0913087d6d98b07d2cd0197d2405427c35fc257bf245a57bc2d33b7b8560767afcf19b79f6d08479a807f879a554e7786ac26e75b61e1c758401bd750fda7174c0b07974ae44da72d6cc9f72a5a68571e3825270dfdc7e708c04e06fc629b76f9882be6e295eb96d2938e66d25bd346d1fc2b76cfffbae6c6df3a36c5f0b096b56c2126a49066c6919028268cf74db683c854e6810395f67c7435b66ecf7c466cbbb60654e7b8d6501cb2c64e7d4c56401096263e0daa362d50a1d62d1bbfe628166f961f1b53461109d0b608eca505f7f5aa35f57bf115f2c42f95e6694185e0501665d8b50955d36b9835d117f445ca815a85c8581a55c16ec3d5bb5aa93
  | 7, 4 => 0xa668c145a651fbc7a53e5d47a4b936b7a2d4b0bba2b7fc6fa2a366f8a257c8cfa17419bfa13bc272a11191f49fb514999fa5e79f9f5f6e149f1f2f9e9f0ed0ee9e40d3f99df6a5c29dbfc3e49d1992669d0baa739c542b6c9c1828519b32743d9b11dea19a552cae98deb09c9845fb4397826af997202e2097033c9d93745b2a92f3344991e15be49127c9dc9113a2ba9110daea90faa9728ff1716e8e49d6b58e0bc07a8cba98458b02c9b08a09b4da89602e07893d4d39887a3a6288510a068850a225881bae0987ef607b876543ae857d0f57846c584a82af60f18278271582649a2081c22b9281a1e36b8159c9f08150ff1981039ef480b06233800a23d0
  | 7, 5 => 0xc945605bc8c84686c7e40968c7c73524c639282cc5186684c4af9538c45d8fa7c3569fdbc34891afc3376a2fc18604b2c16ce0f6c0c02312c07bc497c0659019c00c683dbf87f530bd816734bc93293bbc389642bc168a4fbac97c48ba83e1f0ba1b9cc9ba1050b3b9b416a7b95c4acbb84a85ddb7ca9ea0b7abe818b6a183e5b656e819b601938fb574d8fab55bb435b398956eb30c7f63b2e2f42eb2c32d25b12eba5eb0e010e0b06bf8f2afba7b93afa095e0af2f0684aedc33f9aeb5fa57ae96334eae42d19aad3007c6acbd1471ac5bd2c7ac013418abd70eb2ab739c09aafa63baaaaf3a22aaa477dfaa7b3ef3a9c19100a8cdcb30a7eea130a6971700
  | 7, 6 => 0xe5630930e4d9e2a0e4d20265e4cb9d88e4bd65a3e4a125cde47653d2e444d4e2e42016fee3c3fafae2a2270fe23069f9e1db59c8e14b4c39e123dac1e0a5088ee0183b01dfc005fcddae5ff1dc203b73dbe64988db968390db57c61adb4abb3edae6a42cdac9caaeda208f12d9c529f5d969bdaed8c49050d8c02ba6d7f3419cd72631afd633f60ad5fe0f03d5f63ab4d46a395dd40d082cd27dc9bcd2306997d18a479ad0e504acd0791578d02833bacfe00e55cfcce651cf1008b0cf007eb0ceb9c2d7ceb9b6ddce50cfe5ce46616dce143b7dcdb5eb8acd679067cd3d5fe9cd2af896cd12eb77cb9fec7acb0790c2cad384d9cad18957c9e741a6c9dbe0cf
  | 7, 7 => 0xffd52eb8ff86af3afed42663fe9d0574fde20363fdacc1effcadcda0fc64b55cfc5fb3e8fc5978d2fb7b65c8fb44f4a7fae590ccfa9bb945f837bb85f7512eeaf73aca35f72cb833f729ef13f66b091df5ef30d3f5cfbdb3f5aa601df53ae9b1f494a606f47418e3f3c280c9f264f621f15d236df03b9b91eefdf988eee682d4eece64ceee9f484bee5c41c7ee0f2c2aedb1d2a7ecfb6a2aecbe5085eba62559eab87239ea010cc7e9d6bf0ce984d8d0e927ea22e8c6a878e8bdf12de8b96856e603d098e5fdd998e5fd3d0de5d3c32de5cf861ae5ba54d6e5784610
  | 8, 0 => 0x1b23c1681aea0a4d1ac0a68719cec22119056fde18d249fc184d87b417f479d317beeb921795e897175364fb15ecdf7b14d87607143b447a13d5d67113c77ffc13741cbf13172ba712afea60127e08431207000812034bf411f56dd811aa665d11a74fbc11337061100673930f3fa5900f0eb80d0e5a47ce0e0815b50dd52f760d7d6c860d0d0f390c773f860c5d09e50b0609310a944c7d0a7c280e0a1fa6d609d68ccf089092cb0833f081075bdb93074f616d072f7f9a068a022605dedabf05bab0a904d9263804c063540449746d03b7b653039fa6b503976f440373a729030285c302aad2c5025d084f02364b0c02211b0c01dbcf08011ae94c0028e6e6
  | 8, 1 => 0x3e95daab3e921bea3d4653de3ccdfadc3ac240543a5d6d8d3958a0f3394fb8b438e13390379bce5137839df33674907336703f89360b263135ca05f6353ad8eb34f2412833af252d3380ffa732f7a626321af598316461b03157935130f8a7682f822b562f2a78582e8161812e5ad0f42d3767d92c54b4db2c3f58a52b7606152a134ad9299e18fb2946da2728c93b4a28c7ba93281f543527b71d7427acf03a264ef7d72629e4ba25050bbd2374e499235e12ff2337f35b22a83ace21fceae32148f68220d44a15209f67771fe0c7f31f598dcd1f521a9e1f233dd11dedaf2f1ca7503e1c92f1f71c726da01c4f95081c429a3b1bfa5e071b3c369e1b2c93f6
  | 8, 2 => 0x5e10b92b5df314645c2d31435bc117205bbbe13e5b642e405b5f44915b0107145abc8ed05ab1743c59e3bf5459ad0f6d5985c237586cdc5d57071c3856cab36255ca6f1f5566f34b54faa4b654c439e753a138d553064a725288adbf51e8ca485184b1505169f3c250a4bc874fb656414f23b3f54ef8d9b44d1f0d0a4cf43aa64c976bcf4ba98a764b9cd3284b8bd0864b7de2204b68370a493fdda948f21333485d335648262bfc4750e8494732c7a14719203d454ab35b4518904744fac76444a1f91243cc67174273a13c426ce2424210a9cf41bedf3841270551411db98440fbaa5140bb7374404f1c0b404bf1993f465bba3f2f8ff33ebff62d3ea9d638
  | 8, 3 => 0x757993917506df3b74b531aa74a1af3c7432ac4a73f5bfea73f2d57473c806ee730253f47289c442728000f8726fb1a8723112c2716e180b712eded371219ea570c409cc6ffad12e6ff842d26fe334a96fdeeb236efb5b9c6e9f6f316dc9ac696d7021b16c7230226be59fe46bdfc9916b6945db6af684036a2305c369dfb63469a020e9698745fb694327da69214476686b79bd67fd978d67c3833567887f66670c27f96640951265bf9eef65a9e55465a3f96a658d4dec650d018564f44a9f640b0b2163edca6b63e0daa362df2e226256236e623d59bb61ea5a3f61aab76f6176ff93615fcb715fe8db155faa0f485f0070025e46c38d5e39d9dc5e292997
  | 8, 4 => 0x91890b86916cbbed9073265d904481bd8fd5b8278f2bc7448ed83cbc8ebcff4e8e8a72468e51afca8e2a5d028d7050208d6ad0bf8d3fc2168cf9d90f8ca08ee28bfe1f158bf9ac1f8bd5dd3d8b0f80e88a5c003189bacef38968caaa890870db887fc317873abcfc873a781286f6d0998679d8ee84a4eb09848e733984554d6183f51b858379858d8324efd282f60cfb82912c5381a96b4a81825f16817a4a4980f867438059a2528028538a7f4e6f717f3218677e6dab6a7e66cd0b7e64327c7dbe67387d7af2fe7be224367ba151157b4f81ea7b19ce8c7a72d5957a4a86af79eed83c79eac4a4796de2c777e7dc9d76f5200b7652482575a3384475835276
  | 8, 5 => 0xabb93d63aba72f48ab8d39dcab8343f3aaf8f363aae6729eaa8f5ebaa9dcb0daa920f00ca9167427a83251dfa7da70eca7d6ccb2a787170ba6ca2c42a6c36e48a69ea38aa693bdeea54897d8a4bc5e18a3a5a005a390573ea2dc573ea2856c09a22ad984a1f93924a1227608a02f27bea01ea3699eb0b8559e57715f9e3da5289e183a729dbed3489d99e6009d88b8ae9d7dd3be9d5b548d9cf57c319c702a6a9c2db8489b2729919a6fb1559a24df759a1f044199f3538199a889eb980b9786973ed327971b78fa971576b396f806e595cf9faa95beaa3695a5e40294ba15be93ef512a93ed392e93bd736392e93b1e92e0a5cc92b76c1d9247594f920cf37f
  | 8, 6 => 0xc9c5b1c5c88e04d1c7b2b977c78ef939c77f12c8c749d4ecc42f1e97c401c7bcc3c94e1ec39c7c4bc397ce49c3951c46c28895cfc25b793ec23db30dc1c7c6d9c1a239bcc16c4e23c0c6d0afc01f313fbf932072bf604b5fbeaa9bedbe46a967bc493651bc25a7b5bb57e24fbaf6b536bac7e909ba5dd02cb9797ea2b94a71c2b8a6039ab89f86c5b87c35b6b85770afb7304f88b6ec6992b63c66bbb5f3d32ab54ee1f2b5416367b36f1e86b359fd8cb2fefee4b2f97e81b2840b19b270e6dfb1b9b89cb12b8a76b0ba412eb074c118afe6373aaee54aa9aec60e88ae13f666ae0840e0ae0204a9adb40031ad59fbe6ad2b887fac905a35ac857047ac03c689
  | 8, 7 => 0xe4ee52bee48b24f7e3db6be9e39c45fae37423f2e2b31bb3e2699555e1daa23be1b418c1e066b343e05891e7e04b7191dff6d8e6dfdf8bdfdfdc66f4dfae7212df7e4a35df632782df333469ded08536dd4e61d9dcdb46dbdcae7700dc63cb42dc3c4b8bdb11189edadc3600da3e4308da3bba91d9ce1a0cd9965c56d980a4dad85ec19bd6d9413cd5a17579d553ab03d4950c5cd46d5c29d422d79ed4029aa7d3803890d3423e67d3360f72d303e22ad2ef6187d2ef3c3dd231485cd220727dd170931fd0a04b2ccf7e006acf539ec1cf2bfc21cd087d4bccaea0ebcbf8a2e1cbe734e6cb510693cb22ca65caff024acad798a1caa8a944ca247a61ca0f6bfb
  | 8, 8 => 0xff8781e4ff4ee851fea82cddfe1aa226fdcbb131fc481500fbb7c077fb8c9ad2fb7f6cb6fad91c3ef9eda84ff9cf5244f9305a69f9073b8ff8213c27f7e6f7f4f7705476f6ba45b7f5fca222f5d284e5f589f083f50052a3f4ea3e47f4d26aa8f4a87c20f4063ffcf4062968f3481209f2d2750bf29f9c74f2721ab8f2301733f1551f9cf11ca230f0ec9208f09436ceef56e089eeeb9debee4e9137edebf3b6ed407379ec06ed34eba13039eb9a0147eb6e52dfea52f08fe9c11186e955a311e86b9dcae7919837e7484ecae6dd75bfe682d354e5e6e061e5ca1755e5b3348ae548998e
  | 9, 0 => 0xfbb07c3ff4ea3e47dec9a6b6d54d50f2c2f82f95b777c4cfb34acaf8ac905a35aa179779a31aba409222e77071b493586aa615616992b6f763e0daa3475dbbe84328eb013d421e4436c21e23343d60ba31caa44b2eaf12402a92cbe4227957f715d5932112859ef011f2fca40542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x8e1b22a981600d9154c0938caa0860498600553024c0242a98100104400806386c8aa6049803855302e01b22a98100118154804008c0aa4031c36455302c00242a981720d9154c080082200403c036455302002302a900a6016154c0a386c8aa6058003855302c00142a981001181548043cc00aa60498364553024c0042a981720d9154c0b00c08aa605c0655043028e1b22a98100118514807000b0aa6040041100201
  | 6, 1 => 0x11c36455302
  | 7, 0 => 0x1c05101000004004040000000008003640620200000820808000a15480800c00aa40400000000040001c05101000c545480800c221240400001001010001c0510100000000004006c80c40400164122020000000001800020188080000208206000010410300000000028005904880800c00aa4040000000006003080b1010019541080800000000080065504202003088a9010000001840c00c022a4040041012202
  | 7, 1 => 0x180002314808000000000600008162020032a821010000e154808000000000c00260552020002a0a10100055100808008c00c40400001041010022a0b1010005945080800c022a40400000000040001c2a90100180254808000001c20600000000030001c0510100000000010000018a20600028552020002c62901000000000040000014202000000000100004629010000005040c00c08aa4040000104101
  | 7, 2 => 0x2028010100000410404008a22a4040036455202000b20a1010000e02880800090144040045504202000000b08180114454808002c828404000000210300000000030000000001800000aa202000081620200000000030018440480800c022a4040000000002000002a88180000000004008a22a4040000855202003004a9010000000840400c2202404000000e103000002a88080000028404000000000c000000a101
  | 7, 3 => 0x34629010005904880800000000020000000005003002a9010001215480800000000080000904202000000108080000048404000000000800600552020001c091010000040040400000000080004855202000000908180000154404000102440400154062020000000002800000184040007024404000010410300000000018001202880800050aa404000000000400000010808009915480800012084040005806202
  | 7, 4 => 0x30808000000001400c021a40400460c520200082201010018405880800002082020000000001000aa0b10100000000004000000000a000480a2020032a82101000000000040000024202006101620200004031010000000001000caa0840400154c520200000820808000e1548080000024202000001210100000800808001a314808002c82440400154542020002c629010000015440c00050aa4040000000003
  | 7, 5 => 0x3002a9010001505080800000000080046006202000b28a1010000e45480800000000020005904202002300310100000000004000000000c0016514202000000908180002314808000522a404006005520200000000018000000001400c2212404000000000400000000028001a154808000000000c00000000040000000002000d9154808000518a4040000000004002322a9010000000000400c22124040000104101
  | 7, 6 => 0x200002154808000d208404000001410300000030808000000000400c00aa40400001041010001c01101000001544040000000006000000210100000000030000000000800000aa20600600952020000000003000000000180001014404000085520200000000028000003840c00c202c4040004855202000040b10100000000010008a8aa404000380220200000000010000050040c00820aa4040000104101
  | 7, 7 => 0x908180000000010002a8a840400058c520200000820808009815480800010244040060055202001b22a90100000000010000000000400000000040022a09101000d9410808000000000c00048c520200230629010000050040c000000000800460c5202000000000080002410808000b00c40400000c51030001c031010000000840400000aa2020000000004002302a9010018405880800000000060005806202
  | 7, 8 => 0x342a9010000041040400000aa202000001610100300869010000004840c002088040400048062020001c2a901000161548080000000006006110d20200000000018000e05880800000000080041105202000aa05101000000000040000014202000000000200004091010000000000c000000c2060026055202000000b08080000000010008002840400154542020002c6290100195314808000000c2020000000001
  | 7, 9 => 0x80002154808000000000200000021010001c011010000000000c00caa084040000000004003002a9010000000840c0001024404003650420200000000020009815480800c021a40400048c52020000000003000004004040000000004000080a2020002c821010000005840c00072084040026055202000002a88180000058404000b208404000000000400000030808001a154808000002820600000c5103
  | 7, 10 => 0x2306290100000000010002c8244040003806202000040310100000000014008c0aa40400610162020001c031010000000001000c00aa404000000210100014031010000041040c000d2084040046055202003080b10100000000010000020820200048552020000009080800000000100000000008000280620200000010818001a41080800000000080000000004000aa2a10100000000010000b0244040000104103
  | 7, 11 => 0x2c0510100000000014006c80c404002605520200000010818001602880800000000080000000001000000000180059048808000000000c00008122020000000001800d9154808000000c20200028c520200000000008001a154808000000c2060036455202000146290100184454808008202440400460c52020000000002000000184040000200202000000000100004051010000041040400002802060065406202
  | 7, 12 => 0xb0818000000001800c622a4040000000004000000000080012018808000b0aa40400364552020001c2a901000000584040000000008000000a10100024031010018443480800000000060003816202000042a9010000000840c000b0aa40400000c5103002088290100000000010000002c206000381620200034629010000000001000c221a40400000551030001c0b1010000a018808008220a4040060055202
  | 7, 13 => 0x46290100101400808000918a4040000000006003002a9010000015440c000b0144040000000001002288a9010005905080800000aa20200000000010001c82101000d9410808000001c20600048c52020001c821010000004840c00072084040002904202000000b0808000a31480800000000040046055202003088090100180454808000002c2020000016103000000508080000000008000000c2060002904202
  | 7, 14 => 0x8208080000048404000000000c0000000001000000b0818000000000400090aa40400000000030000000001800000000040000000004000000210300000000030001604880800002082020003812202000008008080000000010000020820600000000060002c09101000d9154808000028a202000091520200000000030018845480800000000080000000005000000b0808000000000c00000000060036504202
  | 7, 15 => 0x4840c00c00aa404000000000500004031010000000001000c222a40400260552020032a0310100104048808000002420200000000030022a0310100016154808000000000a0065406202000148210100118154804000000000800068c5202000b2091010018445480800000000080000000004
  | 8, 0 => 0x208810000031440c000002c202000008510200000000008000000000400000000020000012102000000000180000000010000000c20400001041020000000002000000184080000080204000000000300000090810000000001000000000060000000003000000000180000048408000000000200001001010000003081000000000100000080204000000000100000000030000000000400000242040000002101
  | 8, 1 => 0x1800000000080000208204000000000100000828810000003840800001aa20400000c510200000070818000000001000000aa204000001610300000828810000004840c000000000200000c5102000000b08080000028408000000c2020000002102000000000200000314408000000000800000411020000000003000000000080000024204000000000400000000008000041040c00000000060000000004
  | 8, 2 => 0x800000384080000000006000000000100000820818000000000400000000020000114102000008208080000054408000000c2040000000001000002a8810000000001000000000060000015102000000a08100000058408000000c204000000e10200000608810000041040400000000040000000003000000b08100000254408000000c204000005510200000000030000000840400000aa20600000c1102
  | 8, 3 => 0x1800000484080000000008000005510200000208810000000000c000000000400000121010000001081800000000140000024204000000000300000090818000005840c000018a2040000000006000000000180000410408000002c202000000000300000010808000031440800000000040000000001000008208100000000010000000c2020000000003000006288100000058404000000000200000c1102
  | 8, 4 => 0x70818000040440800000aa204000000a10100000090810000001840c00000000080000104102000000b08100000058404000002420400000000040000000001800004244080000000002000000000300000030808000015440c0000004204000000000100000828810000000000400000000020000109102000000000180000424408000001c206000000610100000000008000041040400002082060000016102
  | 8, 5 => 0x6a88100000000018000018a20600000551010000005081000000000180000192204000010410100000070818000000000800001aa20400000c510200000000020000000840800000000080000000001000000000200000000004000000c20400000551010000000000800000084080000014202000000000100000820810000000000c000000000c000000210200000010810000045440800002082040000054102
  | 8, 6 => 0x70810000000000c0000228204000005510200000000018000000000c00000042040000000001000000a08100000008408000018a2040000000002000000708100000018408000002c206000005510200000000018000010040800000000040000014102000004a88100000018408000000000800000061020000007081000000000080000014204000000210300000090818000005840400000aa2060000095102
  | 8, 7 => 0x3000000000080000000008000005510100000000018000000001000000042040000000003000006288100000000004000018a20400000c51020000003081800000084080000000002000010410100000000008000000840800000242020000000003000000000180000008408000002c2040000000003000008a081000000000040000000006000000210200000050808000000000400001022040000040102
  | 8, 8 => 0x308100000038408000018a20600000c5103000002a88100000000008000000c204000010410200000000008000000840800000242040000012102000000b08100000410404000000c204000005510200000050810000000000c000002c2040000000001000000b081000000284080000004204000000610200000000008000040440800000242060000104103000000908080000314408000002a2040000000002
  | 8, 9 => 0x2a8810000040440800000aa202000001610200000090808000031440800000000080000104102000002a0810000000000400002082040000000006000008208100000404408000000c2040000000005000000000080000000004000002c20600000c5102000000a0818000043440800002002040000000003000000b081000000284040000228204000005510200000030810000015040800000042060000012102
  | 8, 10 => 0xb08100000314408000002c2040000000004000000908180000028404000019220400000000010000000002000000584080000000004000000000300000000018000015440800000000060000016102000006288100000434408000000c2060000104102000000000200000000008000000000800000c5102000000b08100000000010000010a2040000000003000000308100000150408000018a2040000104102
  | 8, 11 => 0x408810000004840400000000040000000002000002a881000004104080000000002000000e103000000000080000000004000018a20400000c510300000010810000000000c00002082040000002103000000b08100000154404000000000400000000030000062881000000000100000192204000000000100000090810000000001800001922040000000002000000b0810000041040c00000000060000014102
  | 8, 12 => 0x80000008408000000c2040000115102000000000180000154408000022a2040000000003000000000080000000004000001c204000000000200000000018000041040800002002040000012102000000b0810000000000c000002c20600001041020000040881000000084080000000002000000000300000000008000041040800000142040000055103000000108100000028408000002c2040000002102
  | 8, 13 => 0x8000004840c00000000080000000003000002a8810000000000400000aa204000000e10200000050810000015440800000242040000104103000000000180000000004000000000800000121010000062881000000184080000080204000000e102000000000100000410408000000000a000000a1020000000001800001544040000000008000000a10200000000010000001840800002082040000006103
  | 8, 14 => 0x18000000840c000000000c000008510200000000030000000001800000aa20600000161020000000002000004144080000000006000000a10200000010810000005840c000018a204000001210200000000008000000000c000021a204000000210300000800810000001840800000000060000000004000002088100000434408000018a2040000100102000000000100000254408000000000200000c5103
  | 8, 15 => 0x708100000028408000002c2040000000002000002a88100000048408000001c204000000610300000000010000005440800000aa2040000002101000000708100000000008000000000400000161020000000000800000484080000014204000001210200000000020000003840800000142040000000001000002a88100000058408000000c204000000000300000050810000000000400001822040000085102
  | 8, 16 => 0x30000000001000000000080000006101000006288180000008404000022a204000000e10200000000020000000001000000000020000012103000002a8810000035440800002082040000000004000002a881800003144080000014204000000e10200000000018000000840c0000102204000005510200000000030000000840400002082040000000004000002a8810000041040c00000142040000000005
  | 8, 17 => 0x109102000000000080000048408000022a204000000610300000030818000000000400000242040000016103000000000200000454408000000c2020000000002000002a881800000000040000024204000001210200000000010000000000c00001aa204000000e10300000030810000003840800000aa2040000002102
  | 9, 0 => 0x18000000000400000000020000000002000000000080000000008000000000400000000030000000000800000000040000000006000000000200000000010000000000c00000000040000000003000000000100000000008000000000400000000020000000001000000000080000000004000000000300000000010000000000800000000040000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 5 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 6 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 34 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 34 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_448 : ∀ i, 448 ≤ i → i < 450 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 448 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 450 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)))))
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
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 437 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 432 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 437 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 34 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 34 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282366524791605986253628587682824192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_105292__k11_aux

theorem PEqualNP.Outside.V_meta_105292__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524791605986253628587682824192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524791605986253628587682824192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105292__k11_aux.upper, PEqualNP.Outside.V_meta_105292__k11_aux.lower⟩
