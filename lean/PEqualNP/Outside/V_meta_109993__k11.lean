import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109993__k11_aux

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

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffff00ff00ff00000000000000ffffffffff00ff00ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffc0c00000fcfc000000000000ffffffffc0c00000fcfc000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffff00ff00ffaa000000000000ffffffffff00ff00ffaa000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffff00ff00ffcc000000000000ffffffffff00ff00ffcc000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffff00ff00fff0000000000000ffffffffff00ff00fff0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffc0c00000fefe000000000000ffffffffc0c00000fefe000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffff00ff00ffee000000000000ffffffffff00ff00ffee000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffc0ff00fffc000000000000ffffffffffc0ff00fffc000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffff00ff00fffa000000000000ffffffffff00ff00fffa000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffc0ff00fffe000000000000ffffffffffc0ff00fffe000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(8, 72), (24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 72), (64, 96), (80, 88), (80, 112)]
def r1sG : List Nat := [8, 24, 24, 32, 40, 40, 48, 48, 64, 64, 80, 80]
def r2sG : List Nat := [72, 56, 88, 96, 56, 104, 56, 112, 72, 96, 88, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [88064818438216, 88133135255648]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808000000000808080800000004040000040400000404000004040002000200020002000200020002000201010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8cc6037f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafacd6577fad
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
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

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_118
def pairsG : List (Nat × Nat) := [(18, 50), (20, 52), (22, 54), (22, 86), (32, 96), (34, 50), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (48, 50), (48, 52), (48, 112), (64, 96), (66, 98), (68, 100), (70, 86), (70, 102), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116)]
def r1sG : List Nat := [18, 20, 22, 22, 32, 34, 34, 36, 36, 38, 38, 48, 48, 48, 64, 66, 68, 70, 70, 80, 82, 82, 84, 84]
def r2sG : List Nat := [50, 52, 54, 86, 96, 50, 98, 52, 100, 54, 102, 50, 52, 112, 96, 98, 100, 86, 102, 112, 86, 114, 86, 116]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [77129397449312]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055005500000000aa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f8380fc7078e36866dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xadfff7fa3aafd7178e768e6dffe558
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2020202020202020202020202020202, 48, 49)] (by decide +kernel) (by decide +kernel) low_120

def isoMv_122 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_iso isoMv_122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121

def isoMv_124 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121

namespace S_119
def pairsG : List (Nat × Nat) := [(17, 49), (18, 50), (19, 51), (20, 52), (21, 53), (22, 54), (22, 86), (23, 55), (23, 87), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 49), (48, 50), (48, 52), (48, 112), (64, 96), (65, 97), (66, 98), (67, 99), (68, 100), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (80, 112), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 116), (85, 87), (85, 117)]
def r1sG : List Nat := [17, 18, 19, 20, 21, 22, 22, 23, 23, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 48, 48, 48, 48, 64, 65, 66, 67, 68, 69, 70, 70, 71, 71, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85]
def r2sG : List Nat := [49, 50, 51, 52, 53, 54, 86, 55, 87, 96, 49, 97, 50, 98, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 49, 50, 52, 112, 96, 97, 98, 99, 100, 101, 86, 102, 87, 103, 112, 113, 86, 114, 87, 115, 86, 116, 87, 117]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [38839780783200, 93815779373654, 42980934574130, 93558081216598, 91428165673009, 91359058092118, 77129414291808, 78164767367254, 93627188928561, 42980934574132, 42980934639921]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 4
  | 5 => 30
  | 6 => 112
  | 7 => 33
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x906430c8835cdacf2d56efd917020e4b
  | 5, 0 => 0xfc461207e82cc791e411f2bcd8a6e543bf67f1f4b91bb260b6b7bd84b692bf20b6124ddc9951f562994d507295d501007e62dc4a7c5df9af7b26f4dc795e4db86d2090be618a1a2b50ddd9dc3f9de3203ed474c7394d7a463900fd20281db8f925d87d6721f3431d21c58c941ed48dd20ec041c307bb4778
  | 6, 0 => 0x6f50da296c531d8a6bfe2a8468f3b81d68a04e1867c37bdf66e875df66c8fe7564980b295fce0b355f13207b5ecbecbc5ce866d35baae8d35abe33c859a7ec9359802f2b57e29c8c55f7a60254e35e6550b8b5ea507a9e874f7b52564edae85f4c026c324aa461e449d7b28a48284e9c466ed40c46364dc54582e7c3454c1bcb43da4d0941af936140ea90343e0e2e9c3c934b9c3c3240493b0fcc9438c2710b352e761b334f9bcb32d3c61a2e8f866e2b26bd732919f46a1f37548c1e9211461d52378c18eea43c164fe456135bf4211169a37f1001225c0e0204c60b4acd130a53520d0a12d6f507a2669804fc2eb804e75513036293cc01739f5200590545
  | 6, 1 => 0xff3818ebfd0d5f43ee80593beda32f29eb787581e7d710bce5160f08e422cd46df952a18dc68999cdc4fa123da2b37cdd81f8095d3ddc970d255aca2d20785f6d1b30fc8ce11ab03cabab761c9877798c1245bdec077cac1bed76bf8b8bd78c8b7f6d7e9b726baddb45f2be7b456e30bb0f551a8a7984fd9a1f9c83ca1dbf5849fc66b539b19da83984a0dd7975879ff8eaa7cb38d931706883462838618834385c3903d7da3f5c47cddf38b7b79346379e044d479d7db9579a8a97679703135
  | 7, 0 => 0xff3818ebfe93ff06f8739231eda32f29e1bfe3c0dcd4d7f1d3ddc970ae8b23179c3a8c3992f883ab85e85c638381e5777fb503087364ddb36c19aef86ad3d4086981f9dd66c2c4d16502e0db64980b2963548af560f6a6645fbc4a4a5baae8d35b2202474c026c3243da4d09200bb9b71b195de415eddc0214543f840e7a6fca0c0f5fe5
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc000000cc000000cc0000f000f000f000f00000000000000000fe000000cc000000fe000000cc0000f000f000f000f000f000f000f000f0ff00ff0000000000ff00ff00000000f0000000f0000000f0000000f00000ee000000cc000000ee000000cc0000ff00ff00ff00ff0000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aacc000000cc00000000000000000000ff000000ff000000ff000000ff0000fe00fe00f000f000fe00fe00f000f0cc00cc00cc00cc00cc00cc00cc00ccfe000000fe000000fe000000fe0000c000c000c000c000c000c000c000c0fa000000fa000000fa000000fa0000
  | 0, 2 => 0xaa000000aa000000aa000000aa00000000000000000000ff00ff00ff00ffee00ee00cc00cc00ee00ee00cc00ccf000f000c000c000f000f000c000c0ff00ff00f000f000fa00fa00f000f0ff000000cc000000ff000000cc0000ee00ee00ee00ee00ee00ee00ee00eeff00ff00ff00ff00cc000000cc0000
  | 0, 3 => 0xff000000ff00000000000000000000ce00ce00ce00ce00ce00ce00ce00ceff00ff00cc00cc00ff00ff00cc00ccee00ee0000000000ee00ee000000000f000f000f000f000f000f000f000f00000000ff00ff0000000000ff00ffee00aa00cc000000ee00aa00cc0000ee000000ee000000ee000000ee0000
  | 0, 4 => 0xee00aa00ee00aa00ee00aa00ee00aaff00ff0000000000000000000000000000ff000000ff000000ff000000fff0000000f000000000000000000000110011003300330011001100330033fa00fa00fa00fa00fa00fa00fa00faff00ff00f000f00000000000000000ff00ff0000000000ff000000000000
  | 0, 5 => 0xff00ff00f000f000f000f000f000f0aa00aa0000000000aa00aa00000000330033003300330033003300330033ff00000000000000ff000000000000ff00ff00ff00000000000000000000ff000000ff000000ff000000000000f000f000f000f000fa00fa00fa00fafe00fe00fe00fe00fe00fe00fe00fe
  | 0, 6 => 0xf000c000f000c000f000c000f000c0ff00ff00ff00ff00ff000000ff0000aa00aa00ff00ff00aa00aa00ff00fff000f000f000f000f000f000000000cc00cc00c000c000cc00cc00c000c0ee00ee00aa00aa00ee00ee00aa00aaee00ee00ee00ee00aa00aa00aa00aafc00fc00cc00cc00fc00fc00cc00cc
  | 0, 7 => 0xf0000000f0000000f0000000f0000ff00ff00ff00ff00f000f000f000f00000000000000000aa00aa00aa00aafa00f000fa00f000fa00f000fa00f0ff00ff00ff00ff00f0000000f00000cc00cc00cc00cc0000000000000000000000000000000055005500550055ff000000ff000000aa000000aa0000
  | 0, 8 => 0xff00cc00ff00cc00ff00cc00ff00ccff00ff00aa00aa00aa00aa00aa00aaff00ff00ff00ff00ee00ee00ee00ee550055005500550055005500550055ff00ff0000000000aa00aa000000000a000a000a000a000a000a000a000af000f000f0000000f000f000f00000050005000500050005000500050005
  | 0, 9 => 0xff00ff00ff00ff00aa00aa00000000cc008800cc008800cc008800cc0088cc00cc00cc00cc00cc000000cc0000ff00ff00ff00ff00aa00aa00aa00aaff00aa00ff00aa00aa00aa00aa00aacc00ff00cc00ff00cc00ff00cc00ffcc00cc0000000000cc00cc00000000aa00ff00aa00ff00aa00ff00aa00ff
  | 0, 10 => 0x550000005500000055000000550000fc00fc00fc00fc00fc00fc00fc00fcea00ea00ea00ea00ea00ea00ea00eaff00ff00cc00cc0000000000000000ff00ff00ff00ff00ff00ff00000000fa00aa00fa00aa00fa00aa00fa00aafa00fa0000000000fa00fa000000000f00ff000f00ff000f00ff000f00ff
  | 0, 11 => 0xff00aa00ff00aa00ff00aa00ff00aaff00ff00ff00ff00cc00cc00cc00ccff00ff00aa00aa00ff00ff00aa00aaff00ff00ff00ff00aa000000aa0000550055000000000055005500000000ff00ff00ff000000ff000000ff0000ff00ff00ff000000ff00ff00ff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc5090080c407001940030a10020006080804
  | 5, 0, 0 => 0xc6a216854020082c79f5000c69e3601401d1a10e005000c6953601400d0854d005000c684020140031a10c805000c11816014003041cb805005818d085540031a508805000c693160140032410880506342101e3980031a305805
  | 5, 0, 1 => 0xb020b1ead402a082c7a65005818d522d418d441c0066000c6a81201418d089c00e6063510b4c19800308552805000c50416014020042c7805063440b001980031a08a805063510b009180031a111805
  | 6, 0, 0 => 0xc68416e0030006105ae4a0180031adc58f00c001b6082c79f6000c68416d403000635a0b1e0180031a1198f00c0018d10105806000c684642c030006342075c0180031a105b100c0018d6010780606342071e0033831a8820b0099c0031abc58f00c0018d08b96806
  | 6, 0, 1 => 0xc682163c0300060858f4a0180031a8822d00c0018d042cb806000c68b1efc03002c0c684222d80031af858f0cc0018d44085806005818d082deb0006d810b1e0180031a0838f00c0018d781058060635d82163c0380063410f5a0180031a1088074c0018d082dc806
  | 6, 0, 2 => 0xd1041694030006b010b1e01800d084459a00c001c7081c7806007418d08440300063420b8c0180031a1228b00c00b031a105c46000c6841eb4030006351040e018003083d6a500c0018d082e1806000c68b3708030006342175a0180031b0458f00c0018d082e0006
  | 6, 0, 3 => 0xc6849a3c03002c0c68417318016063458f36c0018d09287806003420b88680300063420b9601818d08445803ee00184943d2806000c20b1e9403003a342491e0180031a105c800c00184165d2806000c20b909403000635104160180161a1058f34c0018d442c4806
  | 6, 0, 4 => 0xc6d2082c0300a63420b1e99800d082da9a00c0018d1730d806063420b1e007380063420b1ead8016063420b5cc006841730d006003458f366803031a1038f0039c0031b4810b00c0018da2105806000c68b886c0300063458fa00180031a105cf00c0018d09387806
  | 6, 0, 5 => 0x58184163d2b002c0c684165d800d042c79a00c0c6840e3c03a70035004163c030006a820b1e0180031a085c400c000031a10a805000c684175c03000636b091e0180031a12a8b00c0018d08456806005818d042c7b031a1058f4ce9c00d082d71a00c0018d082c7d46
  | 6, 0, 6 => 0xc6841730030006105cc4a0180031a105db00c00684163cd006001058f4a6803001a10597340180031aa020b00c0018d1eb4d806000c20b889403000634215160180031a085cc00c00192082c7806000c684176803002c0c684163d8003b21058f00c02c2c082c7806
  | 7, 0, 0 => 0xc684163c03031a1010b1e01c003082c7a500d6018d082c7807000c684165c03031a12e8b1e01c0031a8820b00c0db0d082c7807000c6841eb40300063410b1e01818d082c79b00e0018d082d7006063420b1e0033dc063420b1e01c18d082c7804ce7418d082c7807
  | 7, 0, 1 => 0x63420b1e00fb83bc3420b1e01c00d082c79a00c0018d082e20060636b04163c03802c0c684163d8b031a1058f00e0c68417307807063420b1e6803831a105891e01c18d082e48f00e0c6ac082c7807a60c684163c03831a1088b1e01c1c71a1058f00e0c684163d2807
  | 7, 0, 2 => 0x18d082e6006
  | 8, 0, 0 => 0x18d082c7806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 46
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
  | 0, 0 => 0xf00000001e6f03f000000000f00000001e6f03f00ff01f800000ffffe00f000000001f80f00000001e6fffff0000000
  | 0, 1 => 0xccb2a0cccd950f0000000000ffc00f0001fff03f00fffdf80f3cc0f0f1e6ff80000001ff003c00f001e0fc80000001fd
  | 0, 2 => 0xcc800000019500000fffffff0f3cc0fcfde6003c00ff01e0f03f00ffcdf80f000f0001e6cfbee0fcfdf7fffff00001e6
  | 0, 3 => 0xffc0000000000fbce0f0fde70f3ccfffffe6000000fcfc000fc0ff00fe07fffff00001ff0f0000cccde6cf80000001f7
  | 0, 4 => 0xcfb2a0cccdf7000000000000003ff0fffe00f00000000000f0c33f030219fcbfa0ffcdfdf03f0000000000000f000000
  | 0, 5 => 0xf03f00ff01f8000000cccc00f0c33f0f0e1900000f000000ffc000000000ffc00f000000f03f00ffcdfdffbfe0fffdff
  | 0, 6 => 0xf03c00f001f8ffffff0001fffffff0cccdfff03f00ff0000003c00f0f1e0ccb2a0fcfd95cfbee0cccd950f3cc0fff1e6
  | 0, 7 => 0xfc00f000007fffff0ff01f8000000cccd95fcbf00ff01fdfffff00001f80f3cc000000000000f33326affc000000195
  | 0, 8 => 0xfffccff0f1ffccb2a0cccd95fffff0fcfdf7334d5f33326a000000cccc000c80a000cc05f00000ff01f803405f003202
  | 0, 9 => 0xfffff0cccc000f3080c0c1e60f3cc00001e6fffff0cccd95fff2a0cccd950f3ff0ffffe6000000f0f000ccbff0ffff95
  | 0, 10 => 0x33400f00006aff3fc0fff1feccbea0fccdf50f3cc0000000fffffffffe00fcb2a0cccdfd000000ffcc000ffffffffe07
  | 0, 11 => 0xfff2afcccdfffffff0f0f1e6ccb2afffff95fffff000019500000f333200ffc00f0001ffffc00fffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5f14025051e6f53f00aa0140ff94075555fff53f04ff01f8aaebfffffebff514045501f8df94035455f7fffff8aaab40
  | 0, 1 => 0xccb2a1cccd955f1400000140ffd40f5555ffffbfe7fffdff5f3cc2f0f1e6ff94075555ff553c00f001e0fd94055545fd
  | 0, 2 => 0xcc90014445950000075554bfdfbee3fcfdf7f53f04ff01f8fffffdffeffdffd40f5555ffdfbee3fcfdf7fffffafafbe6
  | 0, 3 => 0xffd4080001405fbce3f0fde7ffffffffffff8aaae3fcfcb70ac0fb00fe07551400000140dfb6a3dcddf7df94035455f7
  | 0, 4 => 0xdfb6a3dcddf7aaebf8aaaa00002bf0aaaa00f5140000014020411c030208fdbfa5ffcdfdfffff8aaab40aaebfffffebf
  | 0, 5 => 0xfffffcffabf888a2a1cccc95a0c33d0f0e19aac00f5554bffffff8aaab40ffd40f5555fff53f05ff45fdffbfe7fffdff
  | 0, 6 => 0xf53c04f501f8ffffffffffffddb6a1cccdd5f53f04ff01f85f3cc2f0f1e6cebae3fcfdb7dfbee1ecedd5ff3fc6fff1fe
  | 0, 7 => 0xac00b005407fffffcffabf8000001444495fdbf05ff45fdfffffcffabf85f3cc0a0a14000000611102affd4094445d5
  | 0, 8 => 0xfffccff5f5ffeefbf9eeef95fffffbfefff7334d5e33326aaaebf9eeee950880a100cc05f53f04ff01f802405a003202
  | 0, 9 => 0xfffff9eeefd55f3482d0d1e65f3cc2f0f1e6fffff9eeefd5fff6a9cccdd55f3ff2fafbe60a28c2f0f0a6ccbbf1eeef95
  | 0, 10 => 0x33440e11106aff3fc6fff1feddbea1fccdf5fffff8aaab40fffffffffffffdb6a5ddcdfda8aba5ffccbd0aebfbaafe07
  | 0, 11 => 0xfff6afddddfffffffafafbe6eefbffffffbffffff9eeefd522495e33322affffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 95 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 95 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 95 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 95 then wireAt i else 0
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
  | 5 => 1
  | 6 => 21
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb8bd78c8
  | 6, 0 => 0xedbd8510ec4a942ee1bfe3c0c88860fec813717cb7418282b73a2bf3a2653074a1ead3cd8b4925fd7763797b66c2c4d160f6a66456edf1e1235584151b195de4178a9df516ac5a980b9f7cc50a16852907fbd8f5
  | 7, 0 => 0xfdf919b2b99b7f08b81bd132b16773e67ec2570e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 30 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 30 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 112 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 33 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 33 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 48, 49)] (by decide +kernel) (by decide +kernel) low_122

namespace S_126
def pairsG : List (Nat × Nat) := [(8, 72), (10, 74), (12, 76), (14, 78), (18, 50), (20, 52), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 50), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 50), (48, 52), (48, 56), (48, 112), (64, 72), (64, 96), (66, 74), (66, 98), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [8, 10, 12, 14, 18, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 34, 34, 36, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 48, 48, 64, 64, 66, 66, 68, 68, 70, 70, 70, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [72, 74, 76, 78, 50, 52, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 96, 50, 98, 52, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 50, 52, 56, 112, 72, 96, 74, 98, 76, 100, 78, 86, 102, 88, 112, 86, 90, 114, 86, 92, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [52906822087730, 77163889182816, 92488634359894, 53130160398386, 52906786179128, 77095438010454, 90272431628360, 50707563962418]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 3
  | 6 => 40
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x23e11788
  | 5, 0 => 0x573827a24f5c19b50ef05f7a
  | 6, 0 => 0xef1d8f74eb478e99d53f521eb6213bcdaffe837babe7c392a419e321a154a3a29654c862941b813093a27af190e8d0e190c14e0777c76deb728df8826554d6105e9aa0925de930955ce13a795204903b4900c2cb43fcd4f93ffaa2fb3fbeb21a2f2285752eee3eef2cc3c19824ddc689233de51b20b6c2f51e7f40b418aac52b175643130eb9392b0bd32a630b71c0cb0b71a2b90b1c071e0794ed700114de3f
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66caad8994c9dcc0d1c4b9451aafb03a389f0900429eb586be9ea5623e91edaff877c76deb63fab46e635d6ed14900c2cb45cf79b5407e18383e6da2db3b20f4e134e3af2331348069183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaa0aa00aaa0aa00aaa0aa00aaa0aa0155115511551155115511551155115512a802a802a802a802a802a802a802a8044440000444400004444000044440000aaaaaaaa00000000aaaaaaaa0000000155400001554000015540000155400002aa22a802aa22a802aa22a802aa22a8055555555555555550000000000000000
  | 0, 1 => 0x2222222222222222222222222222222355555555555555555555555400000002828282828282828282828282828282855555555000000000000000000000000aaaaaaaa00000000aaaa00000000000141400001414000014140000141400002222222222222222222222222222222255550000555500005555000055550000
  | 0, 2 => 0xaaaa0000aaaa0000000000000000000111115555111155551111555511115556aa82aa82aa82aa82aa82aa82aa82aa800550055005500550055005500550055aaaa0000aaaa0000aaaa000000000001414155554141555541415555414155540002aaa80002aaa80002aaa80002aaa80000000000000005555555555555555
  | 0, 3 => 0x2222000022220000222200002222000155555555414141414141414141414142aaa8000282800002aaa80002828000055550000000000005555000000000000002200220022002200220022002200221414141414141414141414141414141400000002aaaaaaa800000002aaaaaaad5555555555555555555000055550000
  | 0, 4 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0155554141555541415555414155554142aaaaaaaa22222222aaaaaaaa222222255555555555555555050505050505050aaaaaaaaaa00aa00aa00aa00aa00aa0155555555555400015555555555540002aaaaaaaaa802a802aaaaaaaaa802a8055555555555500005555000055550000
  | 0, 5 => 0x55555555555555555500550055005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0xb14a24050c81c601430851005
  | 6, 0, 0 => 0x40320d25460d814d100620525a640620b14d240640314d25160d814d25760c814d58060d514944060c834450060c818528060d314d24060c548944060c534444060c81c5240640320534f638814d24c6
  | 6, 0, 1 => 0x843215240620534464060e014d24060c814d7c060c815e24062053496406403215149640320534460dd14d240620d25464060dc14d100614d251640640320534960c808524060c818568060c814d6c06
  | 6, 0, 2 => 0xc534944060c88cd24060cd254440689c14d24060c825a500640814d25960c525a44062151496406
  | 7, 0, 0 => 0xc814d2405de10c814d24070c870534901c020534964060d820534901c39c814d24070100c814d258398814d24070c814d25101c00c8545240694320534901ce0c814d2407003205344018320614d24070c816434901c00c814d2406
  | 7, 0, 1 => 0x320d25401800c5349440688320534901c3205349640700320525a01900c814d24070c814d24031c322814d2407
  | 8, 0, 0 => 0xc814d2406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe00007f80ffef1ce607fe6ffdf000007f80ff0f1c0000000ccd000007ffff0000e00000000ffe01c0007f80ffdfffff800000000
  | 0, 1 => 0xe319f99993325fffffffff0000e0f807878f0ec00000000000000000780000000e00000000f0e01ce606666ccdaff0078000fff0
  | 0, 2 => 0xff000000000001cff87fffccdfe0f807ff8ffeffffff807f00f0ff00780000000e0ff87ffff0ef00ff87fff000f00007ffffffff
  | 0, 3 => 0xe300780003320e0f807878f0ece00078000f0e00000780000000e319f801900201f07f87870f13ffff80000fffffffff8000fff0
  | 0, 4 => 0xff007ff80fffffff87f878fffc1ce67ffffccdaffff87878f0ec000007f80ff0fff007fffffff000007ffffff0fff0078000fff0
  | 0, 5 => 0xffff87f80ff0f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xed6ab7fa8ffef7deeaffe6ffdf492aa7f80ff0f3c400a222ccd092957ffff5570ed4032aa8ffe07d6aaffa2ffdfffffc5555aa8f
  | 0, 1 => 0xc319f19993325fffffffffffffe4f817878f0ec929545555000092957ffff5570e44012828f0e03ce60e666ccdaff407aaaafff0
  | 0, 2 => 0xff4040000aa803cff8f777ccdfedfab7ff8ffefb6d55807f00f0ff407aaaafff0e4ff97d7df0ef00bf85555000f00003aaaa5570
  | 0, 3 => 0xc300708883320f6fd57d7df0ecf6407aaaaf5f092007aaaa557082115001900201b07e87870f136d6a80000aa8ffffffffffffff
  | 0, 4 => 0xff6afffaafffffff87fafafffcbef77ffffddfaffffd7d7dfaefdbbfe7fd5ff0fffd57fffffff0dbbffffffff7fffd57fffffff0
  | 0, 5 => 0xffffe7fd5ff8f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 41 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 41 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 41 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 41 then wireAt i else 0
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
  | 6 => 29
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb022fcef14685faf0d81135e6641d04cf097fc5c9dcc0d1b4ef6a46b48b8505ae5a0ed7a61d5513a44baa918870eb7674da41bc721a0e6b6806fd8b62ee083559c88df7572f81a647d0e34d3e6da2db3238b51c321fc6b13134806929bc494728dd5a3c248f65851f376cbd1c041e2e14e06d24
  | 7, 0 => 0xbe7047f6a95904f9a6db65156b3ea21160b05f565f44859744996c482faee1db2ebb9d352cdfff61112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x158358e46d46a4a
  | 7, 0 => 0x256ba6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 40 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 40 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

def isoMv_125 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_iso isoMv_125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123

namespace S_127
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 75), (12, 76), (13, 77), (14, 78), (15, 79), (17, 49), (18, 50), (19, 51), (20, 52), (21, 53), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 49), (48, 50), (48, 52), (48, 56), (48, 112), (64, 72), (64, 96), (65, 73), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99), (68, 76), (68, 100), (69, 77), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (80, 88), (80, 112), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117)]
def r1sG : List Nat := [8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 48, 48, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 70, 71, 71, 71, 80, 80, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85]
def r2sG : List Nat := [72, 73, 74, 75, 76, 77, 78, 79, 49, 50, 51, 52, 53, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 49, 97, 50, 98, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 49, 50, 52, 56, 112, 72, 96, 73, 97, 74, 98, 75, 99, 76, 100, 77, 101, 78, 86, 102, 79, 87, 103, 88, 112, 89, 113, 86, 90, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117]
def mpG : Nat := 0x7fffffffffffffffffffffffff
def pool6G : List Nat := [78267712358496, 93815779373654, 90272431628360, 53134472130866, 78199261382742, 53143011745844, 91462525411377, 52906838929714, 91393417830486, 93592440954966, 93661548666929, 93652286845536, 51811387335217, 52911083511860, 77164195100744, 47396160955441, 91565216510294, 53134455365682, 89168625033288, 78371700629576, 78199261317206, 51811387334706]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 4
  | 5 => 24
  | 6 => 149
  | 7 => 571
  | 8 => 315
  | 9 => 25
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xde903197a841c4529007d417819b1326
  | 5, 0 => 0xf79b4ad0f1b6c607dc42b333b74550d1b15ad892aa9d1affa3134c98a2d839c89c9e0aa695ae3e1f91edb80a6543489c58a0d99a4ce8292c495ae62a461e2e273f4b1a8433ecb66430de5993256a4030245bacc2217e3d5c15eeebd113a2e0fc
  | 6, 0 => 0x4ab14ebb4a219f004980002448f311a548ec213a48599ce045061c884418f5f24337c76042c7ff893fbd0b7f3ed88b2f3cc4c5aa3ca803853c3635f53bed073c3866efdd373fb1ad3701c3713604021434e0079e34456ae332aedf8b2eae53812e5804b92dd64f552dc3b48c2cebedb02c2f7c8b2acbb4b629523f7828a0dbd325d7aa53241651fa23b66f3a221005642193ac07213eedd5210bb7881fd2b7cd1deb2bdb1be934731baf07a91b5718df1af020bc198912151459711a1298e2e01284458b121e811f0f8c32a00f5dce130d7c73820cab157e0bb0f1d60aff05ff09d3b36a08a01d87085744b606b6b55505b20abc010d8a2c005b62dc00366d33
  | 6, 1 => 0xb1c02771b031b772aa56d0f2a5c609e7a19053319dca52f597ee45e397d6980296d9e7ed93d225f590cdb7938fc990588f976de88f6822cc8f342f998e5408ea8cdb9e198aff165f8ad5a6bb8a0ff7cc855a23a984e8e3e681bdb35681ae59b28177b2da7f6199d87f3252a17bc86bd2789afcba758f651e75579346751a2d1b7417333873058b8572ded15f72ddde5170d0531470a76c15707ccf2d7009635a6f4a1b986e3370a46c6cac326bd848026984fb6a688f169666ead25566be614f66b178e764b85f056410cf7e63b7707f60dd5aa75c45ab5e5a315920594311d4586cd7ba5670d30b54baa41e54b33c9b542d7d68529e7f4c4f0276a04d26f40b
  | 6, 2 => 0xfc3eccc5f5d78a13edc6a89eebe7c762e8c6d304e601585de09cacf5df4548b4dd2e7fd5dc3c0833d4dbc3cfd4b8d622d2b0f900cf396a52cd8ce0c2c5a54c7ec44ce0c5c0c5177bbb0149a2b76f1d70b28379ec
  | 7, 0 => 0x113ef713111c0f1710d0e74110c2f50510820ec2107118590fc21ad20e5616c60e3a65150cfb183d0ced781e0cb1462a0c774c3c0c451f2e0bba4a710bb16cc90b54e87e0b37ca880aef37990ae790840a8a9ccb0a35e04f09ab03ee098f4acd0909518d08c5f60d08b4d95c089a90f10853a23f07b3f6a5074bbdc20721faf10703f3cf06e6a5af067fba65066f4cbf06287a7605f64e7405ec455c05e1c03b05b0d54a05a15f60058c07d80585680905566afd04cf7e76049c212e049854cd044cc76403f8ce1903d7999b0313334202075eb201cc892a01cb17110173efe3016e3773010c7b6f0104198300bd337000a6187500828467005c8f5300086ca6
  | 7, 1 => 0x25d7aa5325970400255e07d7252081eb24d9ce6d23daaaca2378220f234eb8fc233f98fe224692d021833ea121146e2c20cf6a4720cd21e820bbe78c20917237208e22141ffdbfd21fca32a51f83d1e61f33d85e1e777df81e40eba91d3b11581cf746f51c71e4881c67affa1c5e9a9f1c4dab911bf5e1041bb80b2e1bb37d8c1bb123a61b61e0a31b5a390f1b594fd71b1bdf051a42a17d1a2c8aec191b9f8b18bdad3f1885cd54185e48ea185335d2183776f31815c0da1775f570175f864b175e0d31174f9ed61749637516c4db7e16aed34e165ad6cc163d2d1715e1007b1521858514742edb13cca60e1385109f13608136135d47ff12d43c9012373fbc
  | 7, 2 => 0x3c766e513bdd2c653b9a63513b8d52153b4f2ebc3b175ce43af7f12a3a12801f39f0b0df39c0a704393dcc74390150a33878e26b37ccf3823765cffc3760f95237253f0436c2c610361f61a736156009352a871634c0a98034b7f902338cd1a733754981336793cd3344202232c06a06327dfa05323c2d9e320abe7131e4767f31d1dc0f315b24cc312906ef30e893b330e72e573096061d306723462f6a5a242f54374e2f3605002ea2529b2da28bf22d0d35552d054bb12ccdadfc2caa9bf32b895bc02b6ded562b4459db2b3be98d2b18875c2a6230c02a23f4e0296c0c4f293bf0c229118cb728e734462879f2b52736b713265d76572604191425f79ed7
  | 7, 3 => 0x4e12982a4e04f6154df4fd874db453214dab52544d974eeb4d6c88044d4045134cafc42b4c83a5fa4c4d22944c4c2cf64c37c6724bdef1464b4d97c54afd6da54afb74aa49dd75b749680422494dc8ea492912ae491384b748471d16483633aa4800f8fb47c2e0ae47b536f447a6db73472c79c245f6b3fe45a8854c4575c7ca45553f884521cb6c44c5664a43725b94434c0281432281ad42ea6715428bfec14286ca784283469f426d23c9424d1e514234e4024201beb641a383524109f4bb40cb0ceb40b4bc804080d4374073459e406732c9405f465d3ff1c1783fc5c2233f883c963f3f760b3e5292743e4a5b243e0eeced3d306db33cf23fa03cca3eb2
  | 7, 4 => 0x68825ff86819581967edfcc667d199da6782860067501ccf6658992665f834e665019c1564271bc1636865346275014361eaee6b61d3d5a4619bbb0c60c2b5c85f57bf115ef794da5d557ca95d2df83f5c64ed535c34b5515be1c1aa5bc1c96e5b2f385c5a7aa17659e265be58b1ba555843081a57efe95c57ef206b57e9e98357df5c5557b3b768572a366256d2f67356522feb560a536255e5f96d55ae46e1556ef3b354c5c3a154adaf95549f4edd549a85505410e65d53b74a9a539ee27653489516530a146a5292a50951faa84251f574195171bdfd5127d9685120f515510e3f3a4fd735c54f8217a04f52bb704f475a144ecd5d2c4e2eba9c4e2ccf5f
  | 7, 5 => 0x8550838c84a63bd9847892e4834dc40282a48f0e8266625e82649a208252b7ba80ea673580b06233806c4422801ede117fe70c397e8e2aa37e0913087d2177ed7d0d2faf7c48adfe7c06d0a07bdf4c367ad042277ab87c387a2dbd727946738f78f6c9e976b425d4767f722f7533679174d11cd373ed845973dba24372df82ed72bd88f7724551d5720bcf6a71bb686171a4de58717a4b4870ff8aad70ec57cc705ddad56efde4a66ed9ebf36e93a4626e3b7b5f6e3149cd6dd475796d3009026cfe743a6cfe579d6cf2899a6cc13a4b6c2baf5e6b68de716b34f9f16acca3e36a0cd27869944ca7694e60a86937a9b76931d896692ad35568da98a768d99ab1
  | 7, 6 => 0x9fe3b1b99faf0e8a9f73db939e9860309e4b06549e2701e89e1e2fe69d8b78239b7673659a9c48d39a7412fe9a552cae9a3f7dfe9a383f6a99c3a88c995eded098dce2479886f9ef9856b99597047a5c96d9e7ed96d51fb7965f42d896416d5295ae6ec9957ad50395769cf1956579cb953923f3950f71d294b95f9b946084ed937bc7e49248a43491d10b01916abb3b91424d99913362cd9113a2ba91109a7f90faa97290243caa8f6822cc8ec594d28e8f31768e7b24738e51afca8da333cb8d32f1478be6761c8a89fb078a4cadd08972a06889497ef888d88a2d880948ff87b334808709dc0086db185886815118866b0c848645f2558645610e861c2e0f
  | 7, 7 => 0xc81d73e1c61e73d1c56630fac537b917c53154c8c42598aac244f79fc24298edc1dcdf04c1af5cdcc19019f2c0c99b53beb67797bcc4b815bcafb1cdbb34bab4baae640cbaa380d7b94cd0e8b8c6f41fb874fc83b8327a40b7c03424b6c19e31b5cbea16b48743cdb3e5304db3dd09e5b32dd002b1da8becb13fee63b0040d53af9c5338af750a15af533944ae3a189dae34a141adbefb81acabc3d2ac65e7a8ac5bd2c7ac1fcc24aa9420a4aa5056b2a9f31830a9db4af4a9a564aca9537333a8a6c1d8a71f7285a641fffca60148cda5ae07a4a401d783a3f43a8ba37e9414a2feb719a2ee4973a209c314a1d567b1a1bba7cca1b19ad69ffe549f9ffc2c02
  | 7, 8 => 0xffb18372fe1ab7c0fd9c6aa0fc792c06fc67ec09fc5978d2f7ae3510f7481018f4d3bca8f3a53ff6f2366f09f1cff767ef241b62ee573222ed970bf3ed4a3ecaed44dcb7ed003f12eb85c85feb477ce2ea5ac554e84f7ceae7bdf8c8e74ea068e668c321e5d3c32de5a5f15ae31ab5a9e25b2778e24042b0e21090ece08e32fbe062fcdbdf358e02de50faa1dc44bed7dbbe72bfdb2135bed72631afd52c3a82d4f3ebffd39c51fed34b7e3fd1ff8e83d16d7dc2d140a754d082c6b3d048927fce4da72fcd679067ccb0237dcc709eafcb529d26cad1201bc97b1a82c94813a0c8c84686c8c49cb4c854bf54
  | 8, 0 => 0x2b61d0852b18875c2a23fcd82a134ad929cf964b28d3e30728d33cda27b71d7426c7b7642651bd622617efd52603f20d251245d024582c8423d66c0120e98c792073dbac1fdcceb81f8b13d91f1de2f31ee09f861ebe6d631e7a9e281cf51ab41b5611741a69146e19cec221191da05117beeb92179e925316410bfc15ecdf7b1526407d14e4c638143b447a13e03d4013d5d67113b0aa6913741cbf1344524f12afea601134d98b10cf47f7100ddd370e5087eb0dadfa5a0ce1d5850c3965cf0bfe0a830b907baf0b0609310a944c7d0a7c280e0a6775ad07d6e69c0703f3cf0681adb40650719204e2615e040b579702c61e3b0207384501701e9d01203cb5
  | 8, 1 => 0x52564fcc4fd860234fd261444f18773d4ed5f4fa4d6518eb4d5b0f1f4c976bcf4b8cf7014a80849f49d14abc48c49ed048262bfc479eb2bf479b573f4747e7a84729fcca46a7880d467d24f345f6b3fe44a1f912431145a4416b83fa4129e34b404bf1993fa2db913ee651823e70b6583d4090303b860e3b3ab9038339a231d33992875d3991c42d394fb8b43918c5e238fa1ff638b598033878e26b38334b8d3758d8c1360b263135fd664934f2412834ee810e342ef2dd3415ef493380ffa7337f06c1333debc0331bd8e232c6f13130f8a76830ef0df930e2f8b8306723462ecb0af82e8161812de250752dc2dfc42d85324f2d5db3a82d194d4a2c54b4db
  | 8, 2 => 0x796de2c778684b4e781bbe887761408c7718055976f5200b7546e97a7432ac4a73ed845973d65445739aba4d737e3fee72f0848b72e839917261ed7971d18b37712eded371246430709f29e0700d6a296dd68e346dd35ccc6dc9ac696ca5b7746c7230226ba28d866aef6af06aad1ab56990f250698745fb6810f87c6633c4bb66337e2b650d0185648b31c7640b0b2163e72fb762e4a82461da8d7c61c4ca09619d587e616e6cfb61437d3a60de9ed7600ff45b5ffebdc45e76f40d5e46c38d5d220a4f5cd9d4965c5e68305c09abb45b03cc9f5aec5f875ad63cb15abc8ed05a3189ca58afec955843cc1457fc45db56cab3625320374052f4ce4052c74340
  | 8, 3 => 0xaf29480eaf01c3a4ae9e95c5ac4113c9aba72f48aa8f5ebaa9dcb0daa9167427a87d0737a7b45779a7451c10a6132c8fa44f8f04a2856c099e57715f9d7dd3be9d74f3089c8387569c702a6a9c5450049b3bcf879ac5a49b9a412a469a1ae87b99563c299953801d9749932f973ed5bb96207c389579d74f94be327a943c37c0925f47ca924c0e4490f3b9b08fd5b8278f0439188e51afca8cf5db518bf9ac1f8bf8ef468b1197d98a4cadd087229b29869920c3863e8dca8517eb878494356b834f78638335bccb8269d18280a4cea980761e00805cdfa17eb1fcf27e439ce07cc55b347c6652a27c35fc257b6994847ae5581c7a915ed17a5260d57a4f0517
  | 8, 4 => 0xfdf39789fc1715cdfaea3f8cf8213c27ef8f5aa1ef463ff4ee573222ee43f5cfeb9773f1ea5ac554e81538b7e6c9add1e6b6c017e5439b84e4fa4eb6e231d891e19a597ce152439ddf7e4a35deea97d0db9cc1d4d7575791d744e4e4d64c5e49d513ef94d4f48d21d2e7ae7fd134612bd1300d07cdfdc547cb56f0a8cb10881bca247a61c9a9074bc963e4c0c93813c2c8ddcc02c88e04d1c8056c20c749d4ecc6160ec4c4c3a943c25b793ec2054b3fc1d0a481c1c7c6d9c1905420bceb6dddbca76cc7b8a6039ab7687b7fb5582d9eb3a73663b30751c1b2aee19fb1c7f7b8b1835a13b0def860af3dcd76
  | 9, 0 => 0xfbb07c3ff7e6f7f4f4ea3e47dec9a6b6cd3d5fe9c56e85b2c2f82f95ac905a35aa83b7fa904481bd85e9baae823aeeab7be7163e4d8b8bdc475dbbe83f2081f130be6335227957f71b37b02519d93785120d0f3e0ebf39420c51f0e90a79ceff06b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffff00ff00ffeeffaaff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccc0000cccc0000cccc0000cccc0000ffff000000000000ffff000000000000ffffffffff00ff00fffafffaff00ff00f0f00000f0f00000f0f00000f0f00000ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000
  | 0, 1 => 0xfffafffaff00ff00fffafffaff00ff00ffffffffff00ff00ff00ff00ff00ff00fafafafafafafafafafafafafafafafaffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f00000000000000000ffffffffffffffffffff000000000000ffffffffff00ff00ffaaffaaff00ff00
  | 0, 2 => 0xffff0000cccc0000ffff0000cccc0000fff0ff00ffc0ff00fff0ff00ffc0ff00eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00ff00ff00ff00fffffffff0f00000fafaaaaaf0f00000ffffffffff00ff00fffaffaaff00ff00ffffffffff00ff00ffeeffeeff00ff00fffe0000ffcc0000fffe0000ffcc0000
  | 0, 3 => 0xffffffff00000000aaaaaaaa00000000ffff0000ffff0000ffff000000000000fafaaaaafafaaaaafafaaaaafafaaaaaffffffff00000000fafafafa00000000fefefefef0f0f0f0fefefefef0f0f0f0ffffffff00000000eeeeeeee00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000eeeeaaaa00000000
  | 0, 4 => 0xf0f0f0f000000000f0f0f0fffffffff00000000ffff000000000000f0f0f0f0f0f00000f0f00000f0f000000000000000000000fffffffffffffffffffffffff0f0f0f0fafafafaf0f0f0f0ffff0000c0c00000ffff0000c0c00000fefefefefefefefefefefefefefefefeffeeffeeff00ff00ffeeffeeff00ff00
  | 0, 5 => 0xffffffffffff0000aaaaaaaaaaaa0000ffffffffffffffffeeeeeeeeeeeeeeeefffffffff0f00000f0f00000f0f00000fffefffeffccffccfffefffeffccffccccccccccc0c0c0c0ccccccccc0c0c0c0ffffffffcccccccceeeeeeeeccccccccffffffff00000000ffffcccc00000000fafafafa00000000fafafafa00000000
  | 0, 6 => 0xffff0000f0f00000ffff0000f0f00000fff0fff0ff00ff00fff0fff0ff00ff0000000000ffffffff00000000ffffffffffffffffcccc0000ffffffffcccc0000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffaaffffff00ff00ffaaffffff00ff00eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffff000000000000000000000000
  | 0, 7 => 0xcccccccccccccccc0000000000000000eeee0000eeee0000eeee0000eeee0000fafafffff0f0f0f0fafafffff0f0f0f0fffffffffffffffffefefefefefefefe0000000000ff00ff0055005500ff00ffc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000ffff0000ffff0000ffff0000ffffcccccccccccc0000cccccccccccc0000
  | 0, 8 => 0x33333333333333333333333333333333fffff0f0f0f0f0f0fafaf0f0f0f0f0f0ffffffffccccccccffffffffccccccccffffffff00000000ffffaaaa00000000ffff0000ffff0000aaaa0000aaaa0000f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000fafafafafafafafafcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | 0, 9 => 0xffffffffffccffccffeeffeeffccffcc0f0fffff0f0fffff0f0fffff0f0fffffeeeeeeee00000000eeeeeeee00000000cccc0000cccc0000ffff0000ffff0000ffff0000ffff00000000ffff0000fffff0f0f0f0f0f0f0f0f0f00000f0f00000fafafafaaaaaaaaafafafafaaaaaaaaaf3f3f3f3f3f3f3f3f2f2f2f2f2f2f2f2
  | 0, 10 => 0xffffccccccccccccffffccccccccccccf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fff00ff00ff00ff00fffafffafffafffafafa0000fafa0000fafa0000fafa0000f0f0fffff0f0fffff0f0fffff0f0ffffffffffffffffffffffffffff00000000ffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000aaaa0000
  | 0, 11 => 0xffffffff00000000ffffffff0000ffeeffeeffccffccffeeffeeffccffccfffffffff0f0f0f0fffffffff0f0f0f0ffffffffc0c0c0c0ffffffffc0c0c0c00011001100ff00ff0011001100ff00ff00000000ffffffffffffffff00000000eeeeffffcccccccceeeeffffccccccccffff0000cccc0000eeee0000cccc0000
  | 0, 12 => 0x5050505050505050505050505050505ffffeeeecccccccceeeeeeeecccccccccccc3333cccc3333cccc3333cccc333300000000333333331111111133333333f0f00000f0f00000ffff0000ffff0000ffffffffffffffffaaaaaaaaaaaaaaaaffffff00ff00ff00ffaaff00ff00ff0000000000ffffffff0000ffffffffffff
  | 0, 13 => 0xeeee0000cccc0000eeee0000cccc0000fffffffffffffffffafaaaaafafaaaaacfcfcfcfcfcfcfcfcecececececececeffff00000000ffffffff00000000ffff0000ffff0f0fffff0000ffff0f0fffffffff0000cccc0000ffff000000000000fffffffff0f00000fffffffff0f00000ffffffff00000000f0f0f0f000000000
  | 0, 14 => 0xffffffff0000000000000000fffffffffffffffff0f0f0f0fefefefef0f0f0f0fefefefeccccccccfefefefeccccccccc0c0c0c0c0c0c0c0cccccccccccccccccccc0000c0c00000cccc0000c0c00000cccccccccccccccc3333333333333333ffffffaaff00ff00ffaaffaaff00ff000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 15 => 0xaaaaffffaaaaffffaaaaffffaaaafffffafafffffafafffffafafffffafaffffffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaaaaaffff00000000aaaaffff000000000000ffff0000ffffffff0000ffff0000f0f0f0f0f0f0f0f0fefefefefefefefefcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 1, 0 => 0xffffffff00000000ffffffff0000ffffffffffffffffffffffff0000ffff0000cccccccccccccccccccc0000cccc00000000000000000000ffff0000ffff0000fffffafafffffafaaaaaaaaaaaaaaaaaccccffffccccffffccccffffccccffff00000000000000005555555555555555ccccccccccccccccffffffffffffffff
  | 1, 1 => 0xcccccccccccc0000cccc0000cccc000033333333333300003333333333330000cccccccccccccccccccccccc88888888fffffffffffffffff0f0f0f0f0f0f0f0aaaaaaaaafafafafaaaaaaaaafafafafffffeeeeffffeeeeeeeeeeeeeeeeeeeef0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffcccccccccccccccccccccccc
  | 1, 2 => 0xffffffffffffffffeeeeeeeeaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ffccffccffccffccffff0000ffff000000000000000000000000ffff0000cccc0000ffff0000ccccccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000ffff0000eeee0000ffff0000eeee0000
  | 1, 3 => 0xcccc0000cccc0000cccc0000cccc0f0f0f0f0f0f0f0f0f0f0f0f00000000ccccccccccccccccddddddddddddddddffffaaaaffffaaaaaaaaaaaaaaaaaaaaf0f0fffff0f0fffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000aaaaaaaaffffffffaaaaaaaaffffffffffff0000cccc0000cccc0000cccc0000
  | 1, 4 => 0xffffffffffff0000ffffffffffff000000000000fffffffffffffffffffffffff0f0f0f000000000f0f0f0f000000000f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0fffffffffffffffff0f00000f0f00000ffffffffffff0000000000000000000033330000333300003333000033330000ffff0000ffff0000fafa0000fafa0000
  | 1, 5 => 0xffff3333ffff3333ffff0000ffff0000ffffffffffffffffcccccccccccccccceeeeffffeeeeffffeeeeffffeeeeffffffff0000ffffffffffff0000fffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffaaaaffffaaaafafaaaaafafaaaaafffffffffffffffffafa0000fafa0000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
  | 1, 6 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffaaffaaffaaffaaffaaffaaf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00f0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f00000f0f000033333030333330303333303033333030fffffffff0f0f0f0fcfcfcfcf0f0f0f00000000000000000f0f0f0f0f0f0f0f0
  | 1, 7 => 0xccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcf0f0f0f0f0f00000f0f0f0f0f0f00000fffffffffffffffffafafafafafafafafffffffffffffffffafafafa00000000aaaaffffffffffffaaaafffffffffffffffffffffafafafaaaaaaaaaaaaaaaaafcfcfcfcccccccccfcfcfcfccccccccc
  | 1, 8 => 0xffffffffffffffffeeeeaaaaeeeeaaaa1111111111111111111111111111111100000000ffffffff00000000ffff0000fffff0f0fffff0f0fffff0f0fffff0f000000000f0f0f0f000000000f0f0f0f0fffafffaffaaffaafffafffaffaaffaaeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa00005555000055555555555555555555
  | 1, 9 => 0xfffffffffafafafafafafafafafafafacccccfcfcccccfcfcccccfcfcccccfcf00000000ffff000000000000ffff0000fffff0f0fffff0f0fafaf0f0fafaf0f0ffccffccff00ff00ffccffccff00ff00bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffff0000ffff0f0fffff0000ffff0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f
  | 1, 10 => 0x333300003333000033330000333300000000000000000000ffff0000ffffccccffffccccffffcccccccccccccccc0000000055555555555555555555555500000000ffffffff55555555ffffffff000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 1, 11 => 0xffff0000ffff0000ffff0000fffcfffcfff0fff0fffcfffcfff0fff0ccccffffccccccccccccffffccccccccfafafafafffffffffafafafaffffffffffff0000ffff0000ffff0000f0f000000000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaafafafafaaaaaaaaaffff0000aaaa0000aaaa0000aaaa0000
  | 1, 12 => 0x333333333333333300000000000000000505050505050505fafafafafafafafaaaaaaaaaaaaaaaaaccccfcfcccccfcfcccccfcfcccccfcfcaaaaafafaaaaafafaaaaafafaaaaafafccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffffffffffff0000ffff0000ffffaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee
  | 1, 13 => 0xffffffffffffffffaaaaaaaaffffffffcccc0000cccccccccccc0000ccccccccf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0f00000f0f00000f0f000000000000033333333333333332222222222222222ffffffff0000ffff0000ffff0000ffff0f0f0f0f0f0f0f0f0000000000000000fffffffffffffffffcfcfcfcfcfcfcfc
  | 1, 14 => 0xffff0000ffff0000ffffffffffffffff05050000050500000505000005050000ffffffffff00ff00fff0fff0ff00ff000000ffff3333ffff0000ffff3333ffffaaaaaaaaaaaaaaaaaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffff
  | 1, 15 => 0xffffccccffffccccffffccccffffcccc05050505000000000505050500000000ffffffffccccccccaaaaaaaa88888888ff00ffffff00ff00ff00ffffff00ff00cccccccc00000000cccccccc00000000ffffccccffffccccaaaa8888aaaa88880f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffffffffffffffffffffaaaaaaaa
  | 2, 0 => 0xffffffffffffffffaaaaffffaaaafffffffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0f00000f0f00000f0f0f0f0f0f0f0f00000ffff0000ffff0000fffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffffffff0000fcfc0000ffff0000fcfc0000
  | 2, 1 => 0xaaaafafaaaaafafaaaaafafaaaaafafa0000ffff0000ffff5555ffff5555ffffaaaa0000ffff0000aaaa0000ffff0000ffffffff00000000fffff0f000000000000f000f00ff00ff000f000f00ff00ffaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaa00000000000000005555555500000000
  | 2, 2 => 0xffffffffffff0000ffffffffffffffff0f0fffff0f0fffff0000ffff0000afafafafafafafafaaaaaaaaaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0fffffffffff0fff0fff0fff0fff0fff0
  | 2, 3 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaacccccccccccccccc8888888888888888ff00ff00ff00ff00ff00ff00ffffffffffffffffffffffffeaeaeaeaeaeaeaeaff00ff00ff00ff00ff00ffffff00ffff00000000333333330000000033333333
  | 2, 4 => 0xffffffffffffaaaaaaaaaaaaaaaaaaaa0000ffff0000ffffffffffffffffffffffffffffffffffffffffccccffffccccf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a000000000000000005555000055550000fffff0f000000000fffff0f000000000ccccccccffffffffccccccccffffffff00000000cccccccc00000000cccccccc
  | 2, 5 => 0xffffffff00000000000000000000ffff000000000000ffffffffff00ff00ff00ff00ff00ff00ff00ffff000000000000aaaa0000000000000000ffff0000ffff0000ffff00000000ffffffffffffffffffffaaaaffffaaaaffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 2, 6 => 0xffffffffccccccccffffffff00000000ffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c00f0f0f0f000000000f0f0f0f00000000ffffffffffffffffcccccccc00000000ffff0000ffff0000cccc0000cccc00000000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff
  | 2, 7 => 0xffffeeeeffffeeeeffffeeeeffffeeeefffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfffffffffffffffffffffffff0f0f0f00000f0f00000f0f00000f0f00000f0f0ffffccccffffccccffff0000ffff0000ffffccccffffcccc000000000000000000000000000000000f0f0f0f0f0f0f0f
  | 2, 8 => 0xffff0000000000000000000000000000f0f0f0f0fffffffff0f0f0f0ffffffffffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffcccc00000000ffffcccc0000000033333333333333330000000000000000ffffffffffffffffcccc0000cccc000033333333000000003333333300000000fffffcfcfffffcfcfffffcfcfffffcfc
  | 2, 9 => 0xfffffffffcfcfcfcfffffffffcfcfcfcffffffffffffffffffffffffffff0000ffffffffeeeeeeeeffffffffeeeeeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x24100200a0100e0602801408030301400a040180802005
  | 5, 0, 0 => 0x302e140d801408140106802006000241c020086540814030600a006000302e160a801400040a04c02005020200c01028018160401818020060602c2206028018180b09008020060602c2202008018000c0803c0c005020381a0602801800040400802005020381a02008018180b01804000a6
  | 5, 0, 1 => 0x30441410801400170a01834005000302e2003001400090a008021f5000781006008014080e0e808020060002c120803005408140e00802006
  | 6, 0, 0 => 0x3016110300400c040a0186205000c1c00040a018022f003000480c05850360160601028021700400e0c058200c0200801c180b0a0b42a01003800180b1603c0c0060003044140305400c00020500c050f801800240602c280d15b000180b0a00854006000a428060286400c0005850500113801800260a0940219003000480c0585046016
  | 6, 0, 1 => 0x9828020086400c00060dc281d008018000c058507a010030102806008143e0070003016141e0e800c000602c0c011d8018000c0a08474390030004c14030e03200600010282d0086400c0c020500c2e02801c000c0b850041500300018371b004320060002c1006008d400c001a01028060a8018000c0b8506615003000180b1901802006
  | 6, 0, 2 => 0x3016081180400c000602428060090d8000c0a018021925b0004c1425014320060602c281c0080014e00060dc2849008018000c0585090470030004c14030f802006020501a020080060e000602c284600801800450602c40060030008814030048600600108180b0a10402c000605c28400c8018180b0401802001fb830160e030f802007
  | 6, 0, 3 => 0x9828061881400c0005850ac010c801800240602caa0600b00018170a0189a0060003028542980400c00291441c06008658000c0a08c0239003000a014030043e0060011416140306800c000602c9e08030018000b0a08474350030004c14008649c006020501a060280060e001211416140313581604070182a01003800480c260500c156
  | 6, 0, 4 => 0x9018170a0182ac000f0380c010c8018000c05818025b0030001614118046a0060602c1c0d0100400e001b8501a011a801816040a0183401003800b40b0a018021960003028062c8e400c00058241c06008658000c058500c5800300018570a0187c00600030281b008e400c001305004050c801800240602c400600b0001814068ac72006
  | 6, 0, 5 => 0x3016140319000c000618c280d008018000b0a06c023500300018090a008026260003016610300400c000a0080219300018000c05850662e003000280600864be0060602c1c0d0301400e000602cbc20030018000c0582004010030001614068ac6a006000302e14030b800c002e8dc282800801800260a0340401003000b80c0585042006
  | 6, 0, 6 => 0x1b028060086400c00060501a01358018000c350500c150030003c14030043e006001a408140e80400c001b850d0010c8018000c1b850026700300018170a0187c006001142806268e400c000602c2806330018000c1b850420100300016090a018021f60003028063286400c0013050041923801800260a0340c050030101c060100432007
  | 6, 0, 7 => 0x30161403064e4c0c058500c1802801c00090a008021918300018170a054e00060009828060090c00c000602c1006238018000c059c40c01003000180b0a04c020060003016141180400c00060800c011c8018000c05850547000300018170a018de00606010286e0100400e00060dc280d00801800241305004010cb000180b0a018da006
  | 6, 0, 8 => 0x2c08080300400c0c05850041a00801c000b0a01802193bb0004c1401004c400600090180b0a08474c000203804010c8018000c05850ec01003000180b0a08c54006000302e160086400c002902c1006008018005d0602c2875003000480c058501a746000306406008e400c00060dc280d39801800240602c100600b0001620030046a006
  | 6, 0, 9 => 0x1808030047200600030f4140300432c0c05850380200801c00240602c287900b00018220a1e032006
  | 7, 0, 0 => 0x180b0a0cc2a00600200480c058500c15700030161429804fe00700148161403014323070602c28060087c003f8000301614030a80200700030287e0300472007000301614031f40200700030d41403004320070002c2840008646a0070003028063e00472007001483c14030043230700090180b0a0180267700030280626804720070002c28060a8146a00700030161403004f6007
  | 7, 0, 1 => 0x30161403220320070021c161403004320070002c281d030046a0070002c2802009886a00700030281d01004720070002c28050c9c06a007000310c14012143200700090180b0a034023a700090180b0a018027f7000310814010043200700030161411804c40070003016140300506007000500c820c8e46a00700030161400a04e00070003028060a91c7200700090180b0a004324e7
  | 7, 0, 2 => 0x302806008652600700030161403248320070003016140300522007000312014030540200700030280600a0472007000302819239c07200700030a2140323c32007000301614030651c00700030161403234c4007000301614460ac320070002c4c1401004320070003016140300516007000301614032280200700090180b0a22402197000300814030f8020070602c1c0600864000a8
  | 7, 0, 3 => 0x3016144d80432007000301614118043e00700030161446004329a7001481614448043230700030161400a64e000700090180b0a0186205700030161403260320070003016140325c0200700090180b0a2580219700090180b4a81802197000306e14010043200700030a21401004320070003016140694c02007000310c140301432947000310c1403014c4007000500c050c8e46a007
  | 7, 0, 4 => 0x500c013f8e46a00700030161450018020070014816144b00432307000302e1403054020070002c2849030046a007000302806410653e00700030280600a6472007000301614008653c007020500c010286400308000301614032740200700030284a00864720070002c280600a706a0070003016143111ce00070003016143700802007002182802008646a0070003028781d06472007
  | 7, 0, 5 => 0x30161452004320070003016143c0e8c4007000306e14030143200700030161417004e0007000301614298648e0070002c280d009c06a007000306e14031cc320070003028063111c720070601028a3010043200800090180b0a0540270700090180b0a0080a197000310c140300432a2700030161406819420070003012140300432947000300814008649c0070014816140681802307
  | 7, 0, 6 => 0x3028065400472007000501a06008e46a00700030160e01004320070029c4c1403004320070002c2806268046a00700174180b1b0043200700090181403054023970017418370a0340200700030161425004c400700298a40b0a018021970003028530a80472007000302e1400864e000700030161401004860070017428a50086472007000310c140e80802007001141614030546a007
  | 7, 0, 7 => 0x4c140100432006000302e14032b832007000301614012203200700174161452804c40070002c281d010046a00700090181400864e039700090180b0a018e8197000300814030c40a007000301614032b504007000315814010043200700031561401004320070003028061700472007000301614550180200700090180b0a0a00c0170003016145481802007000310c140681802947
  | 7, 0, 8 => 0x30161400865680070002c4c140681802007000302e1403004c4007000300814010143200700030161400865660070003028061c06472007000301614030656400700030161458804320070002c280600a046a00700030283300864720070002c2819239c06a007000302806188047200700174180b0a0740200700108180b0a2c002197001481614030648e307000315e14030648e007
  | 7, 0, 9 => 0x306e1452804320070003016b60701802007000303c1403054020070002c28781d0646a00700030285300988720070003028b50086472007000302802008647200700030a214068180200700030a2144b00432007000310c14030648e947000500c19238e46a00700090180b0a1500c01700110161403004c400700090180b0a004c470700174180b0a0345600700090180b0a03404017
  | 7, 0, 10 => 0x3016145e004e0007000303c1400864e00070003016145d8180200700030161403005740070002c280600864c000700090180b0a14c02197000301614030b8003f7000301614030e0c4007000301614030057200700174180b0a2e0320070003028060a8e87200700090181403004c43970002c284a008646a00700030161419804c4007000301614010056e00700090180b0a0182a3f7
  | 7, 0, 11 => 0x301614030058000700090180b0a1040c017001a4180b0a034020070009018630a0180219700090180b0a0083247700090180b0a0340c057000301614032fc320070002c4c14030648e00700090180b0a2f80c1970003016145a804c40070003028061f0047200700090180b0a2f40219700030280641064720070002c28063111c6a00700174180b0a124020070003016090a01802627
  | 7, 0, 12 => 0x5c2806008646a007001741814068047200700090180b0a01832a1700114180b0a0198c0070002c2806008658a00700031881401004c4007000310c14030e0320070002c2806170046a00700030081406808020070002c2806540046a0070002c280d008d5860070003016c21b0180200700030a214030648e00700030280600b04720070009016140305402357000301614030b95c3f7
  | 7, 0, 13 => 0x2b02806008659a007000301614010043e007000301614009fce00070003016141e0180200700030161466018020070003196060086472007000302821030047200700090161400864e0357000301614033288e00700030160e068180200700030160e4b00432007000319214030043200700030161400865900070003016140331c0200700030161403208c40070602c28061f00400308
  | 7, 0, 14 => 0x30280600865a400700344280600865a00070003028010c938720070029c0814030e03200700030981403004320070002c28061c0646a007000902806008647235700030161467a58020070003016144b220320070002c2833008646a0070003016144b054020070602c1c0600814320080003016140333832007000310c140100432007000303c1403004c40070003028060099c72007
  | 7, 0, 15 => 0x180b040180200600031b6140300432007000300814068180a00700098280600814320070003016140310c8e00700030160600865b40070003016146c8180200700030161403005b000700030280602865ae00700030288900864720070003016cb03004c400700030280200865ac0070003028066a864720070003008145e8043200700030161403005a800700030161403005a6007
  | 7, 1, 0 => 0x2c280200a646a0070003028960086472007000301614009889c00700031be1403004320070002c28060a8e86a00700090161403004c435700030160e030648e0070003016de65804320070003016140337432007001a4081403004320070002c28dc030046a0070029c081401004320070002c28b5008646a007000310c14030f80200700030161406ab874007000300814010648e007
  | 7, 1, 1 => 0x30161402865660070009018510a018021970002c2806410646a0070003028024106472007000302806720647200706010280601004c4008003102802008646a00700030161444804c400700030161403005c600700090180b0a019c41970003016144b0056e0070581028060a8040030800030280200865c200700090180b0a019c00170009016260a018021970003016143f01802007
  | 7, 1, 2 => 0x30288c00864720a7000310c14008649c007000302815009c0720070003028020286472007000301614740e8320070003016144b004c40070002c280600b046a00700030161403065ce3f7000782806008646a007000301614030045e00700030161403005cc0070602c280d0300400a2800090180b0a01802e570009018370a018021970002c28061f0046a00700170180b0a1e032007
  | 7, 1, 3 => 0x30161446004c40a70002c28010c9386a00700030161403005d60070009018040a0080219700090180b0a0185619700090180b0a0180243700030161401014c4007002184c14030043294700030161401005380070002c28060099c6a007000301614032dc8e00700030280600865d40070003016140680400e970002d9606008646a0070002c2821030046a00700148a2140300432307
  | 7, 1, 4 => 0x602c2806008143e0080002c280600bc46a0070002c280600865e03070002c280600bbc6a0070003016140680566007000301614520648e0070002c2889008646a00700090180b070180219700030161406804009a70002c2806770646a00700030287e298047200700030161476804320070002c2806009fc6a007000303c147600432007000302802009fc720070003016141680432007
  | 7, 1, 5 => 0x310c1401014320070003016370a034020070029c081406818020070002c2896008646a0070003016f5030043200700030280d010047200700030280600865e8007000302806411fc72007000306e143c004320070009018840a008021970002c1214030043230700030161403005e60070003016142985402007001a408140100432007000301614790043200700114180b0a0082a007
  | 7, 1, 6 => 0x90180b0a01802b7700174180b0a2f0020070002c2815009c06a0070002c2802028646a0070003016140c91d66007000301614010050200700030081403004860070602c280d010040030800170180b0a0182a0070003028060a8e4003f70003016140307c8e00700030161403005ec007001444c140300432007000302e14030043200700148160e030043230700000180b0a08474006
  | 7, 1, 7 => 0x3028060ca84720070002c28064c91c6a0070014828060086472307003e01614030043e0070003016146e018020070009828060086400947003dc18840a0180219700174180b0a0840200700148160e03004320070029c0814030648e00700030441403004320070003028020c91c7200700030280d030147200700030121401004320070002c288c008646a0a70007828060086400307
  | 7, 1, 8 => 0x90180b0a0190a19700030a20e0300432007001142e14033ec32007000301614032083200700030161403005f4007000301614011888e007000306e14030ac3200700174161434004320070602c280d0301400308000310c14068080200700031560b0a0340200700030161400865f2007000301614010053200700144081403004320070003016145e00474007001481614030056e307
  | 7, 1, 9 => 0x302806008660600700030161481004320070003202140300432007000306e140305402007000301614010b80200700032001403004320070009018ff0a0180a19700030161403005fc0070002c28a5008644e00700090180b0a018021f70000018370a0340200600030161403005fa00700031f80600864720070003016140318942007000303c14030043200700148161403004c4307
  | 7, 1, 10 => 0x3016140300610007000982806008647200700030280200865a0007000306e1400864e000700000180b0a08c02006000310c1403004c4947000301614032708e007000500c01310e46a007000310c14010648e00700030280600c1c72007000310c14068180a0070002c28060a8d4003f705898288c030043200800418180b0a03402007000301614009c20a00700090180b0a41002197
  | 7, 1, 11 => 0x30161403005de007000301614030b80a007000310c1403214329470002c280d030146a007000901614030053235700030a214030056e0070002c280600c286a00700090180b0a1000219700030280600c247200700200180b0a0182a00700114180b0a0189a007000914e040a0180219700090180b1b018021970003028063f91c7200700090181401004323970002c080e0300432007
  | 7, 1, 12 => 0x30161401208320070003028530100432007001481614030043e00700000180b0a06c0200600030a21403004c40070002c28060ca846a00700030280600c3c72007000301614030061c00700090180b0a0740c01700090180b0a008026270002c280600c346a007000901814032083239700430161403004320070002c4c1403004c400700030160600866160070003028534106472007
  | 7, 1, 13 => 0x301c06008647200700030161444064e00070009018860a00802197000322c140300432007000302806009ec72007000301614030062a007000303c1401004320070002c28060086629137002182806008646a9470003028060090c7200700030280600c48720070002c4c14032143200700030291100864720070003016140305510007000301710070043200706010288c0100432008
  | 7, 1, 14 => 0x30161401004fe00700030280d2980472007000301719030043200700030160e03004c40070009016140100432357000908a0c058500c15706010288c030143200800090180b0a0340270700030081401004c40070003016140305630007000302802008662e00700090181403004fe39700090180b0a1240c01700174180b0a1500200700030160e030056e00700090180b0a018029c7
  | 7, 1, 15 => 0x32441401004320070002c2806908664000700090180b0a0648e707000301614030063e007000301614030063c0070002c280600c746a007000310c140300538947000301614030680200700030280600adc72007000310c140300486007000301614030ba3800700030171b03004320070002c0814030043e00700030160803004c40070003016140346802007001442806008646a007
  | 7, 2, 0 => 0x602c0814030b80200800090180b0a018029970003016140300614007000324a140301432007001a4180b0a074020070002c1c06008646a00700090180b0a1e0741970001028060086400a27002184c140100432007000102802008646a0070002c28060090c6a00700030161492004c40070003028530c91c72007000303c1444804320070003016140300646007000301608030043e007
  | 7, 2, 1 => 0x500c014c8e46a007000302840008647200700174180b0a0348e00700032541403004860070002c280600adc6a0070003016fc0300432007004a408140300432007000301614030065000700090180b0a0185c01700090180b0a01950017000301614030064e00700090ba0b0a29402197000301614030061a0070003028060087c720070049818860a01802197000008a0b0a0189a006
  | 7, 2, 2 => 0x30161429a0832007002b02802008646a00700030a2140300432007000301614030065800700030161403006120070001028020086400307000304c14010043200700030161420004c400700030280600866560070002c4c1403004320070029c081403004c40070003028020098872007000301614030060e0070029c2806008662e00700030280600865ac94700000180b1001802006
  | 7, 2, 3 => 0x30a01403004c400700090180b0a0840c01700030280600865c3317004c25e0b0a018021970003016140300624007000102806008665c00700090181e0a01802197000301614030063a00700030280600a70720070002c28060087c6a00700030172d0300432007
  | 8, 0, 0 => 0x2c2806008646a001fc000180b0a0180a19002520000c0a01802191cb4001000063fc16140301432008000301614030066419004000000c058501a0100029c00340602c28060286401000000301614032203200700114180b0a0340c01004000180b0a230023a0c8020000c6202c280600988010000602c081406818020080003016140300432d7004000180b0a01a42010c802000000602c1c060086400e000602c28060086628008
  | 8, 0, 1 => 0x114180b0a0183247004000180b0a0180219138020000b0a0194a010c8d40100012148180b0a018021980029c16040a0180219004000000c058500c015b801c00240602c280600814330000602c280200864720080003016040a0183247004001000c058500c010c8020000c058500c010cb58010002e8301614010043200800000480c058501a0600b800180b0a01803330c802000000601028060286400e000621816142500432008
  | 8, 0, 2 => 0x301614032200219004000180b0a0340c01002520180b0a0180219000c0152000602c2806008666800800031fe0b0a0340c010040014e0c058500c15008020005d0602c2806028640100000090180b0a01832477000301614032083239004001880b0a01802191a8020000c0a14c0c010c8e4010000602c280600865c2008000302806008647200054000180b0a01802190028a0000c0585004010c8d4010001203016140300432708
  | 8, 0, 3 => 0x3dc480c058500c010cc000000c05850021959801c01290602c28060086401000538302806008647200800030ae0b0a018021900400018860585004010c8020000c058500d36008640100000031fe14030143200700000180b0a018021f00380018040a01802050c8020000c058500c019a86401000120325e0b0a0180219800000180b0a0082a010038014e0c05850021938002000000602c28064286400e000602c280600988000a8
  | 8, 0, 4 => 0x180b0a0182a050038014e0c058500c0131002000240602c28060a804010002e83016140681802008000014e040a01802190038026e0c058500c010c802000000602c6c060086400e000003028020086472007000908a0c058500c010cc000180b0a018324700252001300602c28060086401000000301614032b8323f700031fe0b0a0183247004000180b0a018027f1c8020000c05851180200864010001203016040a01802198
  | 8, 0, 5 => 0x3016145e2300c01004000000c05850040131001c000b0a01802191ab340100000030161402864e0007000301614068180235004000480c0585002193800200000060500c820c8e400e000602c28020086400308000301614030043338004000480c058500cb0008660000c058501a06008e4010002e83016145280432008000001614030053235003800000c0585080010c801c000c0a1e00c010c8e4010001203016840a01802198
  | 8, 0, 6 => 0x9018ff058500c010cc000000c058500c014e001c000c9d02c28060086401000000310c140100432007000301614030648e39004000180b048500c010c8020005d0602c28060c91c010000602c280600865e0008000301614030648ea10040014e0c430500c010c802000f80602c2806009880100012030280600864720080003016143c0180262004000180b0a2300c050c8020000c058500c010c802730000003016140e81802007
  | 8, 0, 7 => 0x180b0a0189a01003802780c058500c010c8020000c058501a8c03004010000002c2802008646a007000008a0c058500c15003800000c058501a0138001c00520602c28060a80401000060500c010c8e676008000310c0b0a0340c01004000000c0a018027f1c801c00000602c28490300400e005382c2806008646a00800090180b0a01802194a4000180b0a01832471a802000240602c280600988010000602c2806008665c008
  | 8, 0, 8 => 0x901614030043235004000180b0a018021968002000000602c280600a0400e000003016140c91ce00070003008140300432004a4000180b0a0340c01000c20000c058512c010c80061000060500c010c9c072008000310c0b0a0183247004000a40c0a01802191c8020000c0a01802050c8e4010000003016140e808020070003016170a0180219004000000c0a0340c011c801c00520602c28010c9c00100005850f006008646a008
  | 8, 0, 9 => 0x327e0b0a0182a01004000480c058500c011d0660000c9f02c280600864010000003016143c0e83200700030161403004c470004000480c058500c017d866000520602c280600988010000003028060c91c72007000301614031a00219004000180b0a018020531002000240602c2806008646b0009e830161403004320080602c28060081432001848014c0c058500c010c8020000c0585118060c91c010001203016140300432398
  | 8, 0, 10 => 0x30161e0a018021900400018040a01802191c8020000c058500c1923d04010000602c280d032b8020080602c081446018021900480018860a01802050c802000002e82c28a50086400e000602c280600988860080003016140300432cd004000180b0a14c0c010c802000000602c28063111c00e000650016140300432008000301614030648e00184000180b0a0043270003a6000000602c280600a6400e00058500c010c8d401138
  | 8, 0, 11 => 0x2c280600864e035004000180b0a01802198b802000240602c288c03004330002902c2806008646a00800114180b0a0195c190040001614030040a191a8020000c058500c010c802870000602c288c00864000a80000018170a0180219003800480c4302c28060086600045060500c010c8e4010002e83016143c00432008000301614030068419004000000c058500c2e00801c00000602c28065400400e000002c280d030046a007
  | 8, 0, 12 => 0x30161403004c51c004000480c058500c010c8c2000000602c28b50086400e00063fc16140305402008000001614030648e350038001944058500c010c8020000c058500cae0c91c010000602c28e8030043200800114180b0a0180262004000ba0c1b8500c010c802000000602c28061c06400e00000901814030043239700000180b0a0cc021900380100240602c2806008660000c6202c280602864010000602c081403004c4008
  | 8, 0, 13 => 0x328a0b0a01802190040008a0b0a01802191a802000860589828060086401000058102806008646a00800000180b0a01802c1003800000c0f0500c010c801c000c0a01802191c80129000063fc2806008647200800174180b0a0185619004000000c058500c3e00801c00000602c28064106400e000602c28bc0681802008000324a0b0a018021900400018ff05850021938002000000602c28060a8e800e0000090180b0a01802627
  | 8, 0, 14 => 0x148180b0a0180219184000180b0a28c04010c8020000c0a01802191c8026300000030161403004fe00700000180b0a004324e003800d20c058500c010c802000a70602c28020086401000000901614030043235700030161403004320089c000a40b0a0180219000c2000000602c28060099c00e0098090180b0a0180219800030161403004c4004a4000180b0a01802620f802000000602c28210300400e00538301614030e032008
  | 8, 0, 15 => 0x180b0a0540270003800000c0585004050c801c00240602c280200864010000602c280600988720080002c2806008646a004a4000180b0a01802190051e0000c0a018023a0c8e401000688302806008647200800090180b0a01802191fc000181403005f6191c8020000b0a5180c010c8d401000060500c010c8e46a00800030a21403004320018400018860a018021900252000000602c28890086400e00058500c010c8d586008
  | 8, 1, 0 => 0x3dc180b0a01802190040001886058500c01310020000b0a01802191c8d4010000602c280600a700094800030288c030043239004000192f058500c010c8020000c430500c010c8e4010000602c1c060086400308062181614460180219004801580b0a01802191a8020000c058500c011d18801000a4030161403054020080002c0814030043200184000180b130500c010c8020000c058500c017d988010000602c2806009886a008
  | 8, 1, 1 => 0x30a20b0a0180219004000180b0a0180262000c20000b0a01802198a0d4010000602c2806008656600800030161403004c481004000180b420500c010c8020000c058500c015b8006100000030280600988720070003016140300432004d4000a40c0585004010c8020000b0a018023a0c8d401000060500c010c8e40030800030280600865c239004000180b0a2300c0131002001490602c280600864010000621816140300432948
  | 8, 1, 2 => 0x31580b0a01802190040001614030043235000c2000245383016140300433000290301614448043200800032540b0a0180262004000180b0a0185c01310020000c0581028020086401000000310c14030043294700000280600864723500380016144601802191a80200086058500c010c8d401000a50301614030043200800000a40b0a018021918380018c4058500ce20c8020005206078280600864010009303016140300432008
  | 8, 1, 3 => 0xc058500c0121801c000c058500c014c8d40100068830161403004320080029c18040a0180219004000b80c058500c010c802000240602c2878030043300000030a214030043200700030161403004320098c00000240602c280200865c00000589828060086400e000002c2806009886a007
  | 9, 0, 0 => 0x12030161403004320080602c287803004320080003016140100432007538301614030043200806310161403004320080602c280652804320080602c280600864003f80002c2806008646a0070602c2806010043200800030161403004c40070602c2806008640030800030280600864720070602c288c030043200800030161400864e000706218161403004320080003016140305402007
  | 9, 0, 1 => 0x602c2806008e8320080602c2806008646a0080602c280600864720080602c2806008640094800090180b0a0180219722830161403004320080602c081403004320080602c280600864e00082903016140300432008
  | 10, 0, 0 => 0x3016140300432007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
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
  | 0, 0 => 0x1ffff999bfffc01fff801ff8003fc03fc07f807e3c00fc00000000000000f0f0f300000000001f00000000000000000000000001ffffff9bfffc01fff80000000000000007f807e0000fc3f0f0078787878f0f0f3667fffffffe00000000000000000
  | 0, 1 => 0x1ffffff9bfffc01fe0000000003fffc0007fff803fffe33ffcc07fe67fe6ffccfefd000000001ffffffffe00000000ffff00003e00000003fffffe01f801ff80000000000000000003fffffffff80000000000000000000000000ffffcccdfffe00ff
  | 0, 2 => 0x3f000003e00000003c3c3cc000000000003fffc0007ffff83ff8ff3fcfc07e7e7e7efcfcfbf70000000000ffff0001fffe00fffc000000019999999bfc03f0000000000003ffff3337fff803fc0000000007ffffe7effff007f81f800000000000001ffffe600
  | 0, 3 => 0x19999999800000001fffe00007c0000000000000003fe338ccc066666666ffccfed50000000000ffccffcc00000000fc00ffc001fff9fffbfc03f1e00000000003f3f3f3f0000000038e338ccc066666666cccccad50000000000cccccccc00000000
  | 0, 4 => 0x3ff003fc00000000003fc0e1e000000007c0000000000000003f0000000000000000ff00fc00000000001ffffffffffffffffffc00ffc001ff99ff9bfc03f1e0000000007c0000000780078003fff3fffc07ffe7ffefffcffff0000000000fffffcfdfffe00ff
  | 0, 5 => 0xffff0000019999999b33332a01ffffffff83f3f3f3f7e7e7dfbbf0000000000000000ff00fc0001f87e1e00fffffffdffffe6ff0000fc0001e1e1e1e3c003c18007e1f87803f3f3f3f787879b3000000000ff8787878000000000000000000ffccffcc00000000
  | 0, 6 => 0xfc0000003e00000003fc03f0000000000003fffffc07fff803ffffffffff000000000ffffffff81f800001fffffffffe1e1e6000000fc0001fe01fe03c003c1800000000003fffffffffff803ff8ff38ccc066666666fcfcfbd500000000000000000000000000
  | 0, 7 => 0x3f0fc3c000000000000000001c7f800000000000007e7e7dc03f003ff0007fffffffff00fc787fffffffe0fffcfffdfff9fffefffffffffe000066640003fe000001f80003c003c007800783000003ffff07fffffff0000007f81f8000000f0f0f0f1e1e1e600
  | 0, 8 => 0xfc0f03c3fe1e1e1e1c3c3c3267f801ff8003fc03fc07f807e3c00fc3f0f0ffffffffff0f0f366000000001fcccccccc00000000ffff0000000000000333332a01f801ff807ffffffffffffffffc0000000007fe67fe6ffccfefd7e007fe000fff0fff1fe01f8f0
  | 0, 9 => 0x3f0fc3c01fffff9fbffffcdfe07fffffffffffffff807f81ffc0000000007e7e7e7e0000000001f800001f00000001ffffff00ffff000001fffffffc000001fff801ff800000000007f807e0038e338ccc07fe67fe6cccccad57e07ffe1e0ff0cff0dfe19f9f2
  | 0, 10 => 0x3f0fc3c3fe1e1e1e3c3c3cd9807fe007f83fc03fc0007f81c3c0000000007fffffe6fffffeffffc600000000000001ff99fd00fc00ffffc1fffffffffc03f1fffffffffffffffffff800000003fffc0000f80000000ffffff807fff80001f0000000199999500
  | 0, 11 => 0xffff000001fffffffffffffe0007e1f87803fffff3f7ffff9bfff003ff00fffffffffff00fc7800007e001fffffffffe001e0c0fffffffffe000006040003fe01fffffffffffffffff8000000000fc3f0f007ffffffff0f0f36601f800000000000001e1e1e600
  | 0, 12 => 0x73000cfe0066006400cc040a07e1f87803f3f3f3f787879b300fc00f0f007878787f0f0f319fe0781e1ff030303021e1e1933fc0000003e00000003fffffe01ffffffff8333333336666656a80000000007fff8000ffff007fffffffffe0ffffffffffffffff
  | 0, 13 => 0x3f000000000000003c3c3cc01ffffffff8333333337fe67f6a80ffff0ff0787e787ef0fcf3e700007fffff00000000000000ff03ffffffc1fffffffc03fc0ffe07e000007c0000000000000003f0000000fffffffffff00fc000000000000ff00ff0000000000
  | 0, 14 => 0x3fffffffff801ff8003fff3fff7f807e3c00fc3f0f007ffe7ffef0f0f36600007e0000f0f0f0f1e1e1e6cc000000000000000003c003c00007e1f8787c3c3c3c38787864cc0000000007fffe666ffff007f81ff801fff00ff00fe01fe070f
  | 0, 15 => 0xe38cffffc1ffffffff33332bffff19ffff83fffffffffe67f7ff8ff3fcfc07e7e7e7efcfcfbf771c6719980fcfcfcfd999995aa0000000001fffffffc000000000001fffffc00000007fffffc03f003ff0007ffe7ffefffcffff7ff87ffe00fff0fff1ffe1fefc
  | 1, 0 => 0x3ffffffffc000001fffffffffffc00000007fffffc000fc3f0f0000000000f0f0f300000000001f00000001ffffff00fffffff3019999999b33332b5407e1ffff83ffffffff87879bfc00000000f999999993333352a81f87e1e1fffffffffffffffff
  | 1, 1 => 0x3f000000000000003c3c3cc01f81e00007c3c3c3c38787864000fc3f0f0078787878c0c0c2447fffffffe0ff00ff01fe01f8f0e3ffe33fc19999999b33ff2f5ffffffe7e03f3f3f3f7e7e7dfbbf003ff0007f807f800000000001f87e1e00f0f0f0f1e1e1e6cc
  | 1, 2 => 0xffffffffc1f9f9f9fb33332b55f801ff8003fc03fc07f807e3c00000000007ffff878fffff37fffff80000000000000000000000000fc3c01fffffffc0000019807e1f87803c3c3c3c7fffffffc000000000666666660000000071fe00001f00000001f9f9f700
  | 1, 3 => 0xfc3c01e1e1e1e00000019807fe007ffc03fc03f8000000000fc3f0f0ff9f9f9f9f3f3f76efffff19980cccccccd999995aafc00ffffc1fe01fe03fc03f1e1f801ff80000000000000000003ffffffff066666666ffffffff81f800000000000001e1e1e600
  | 1, 4 => 0xffff00003ffffffffffffffe01fffffffffffffffffffffffffc0000000007f807f80000000007e07ffe1e0ff00ff01fe01f8f0ffffffffc000000003fc03f001fffe0000000000000000000003f03c0000f800000000f0f0c807fff80000000000001ff99fd00
  | 1, 5 => 0xffff03c3fe00000003fffffe01ffffffff83c3c3c3c787879b338ff3ffff07ffffffffcfcfbffffffffffff00000001fffffffffc00ffc03ffe01fe03fc03f1e1ffffc6660333333337fe67f6abffffffff000000000ffccfe8071c67f9980fcccfccdf999f5ea
  | 1, 6 => 0xe38ce333019999999b33332b55c719c66603ffff3337fffe57fff003f000078007800ff00fc6001ff801fff0000000001fe070003ff00003e0000000003fc0e01f81e07807c3c003c00787864c3f003ff0007ff87ff8ff00fc780000000000ff00ff01fe01f8f0
  | 1, 7 => 0x3f0fc3c01ffffffffc3c3cdfe07e1f87803ffc3ffc7ff87fbf3f000000007f807f80ff00fc007fffffffe0ffccffcdff99fdfaffffffffc1ff99ff9800000001ffffffff83fffffffffffffffffe33ffcc066666666cccccad501f87e1e00fff0fff1e1e1e6cc
  | 1, 8 => 0xffffffffc19999999bf3f3ef5438060181fc0c0c0c0818182047ffffffff000000000ffffff807fffffe01fff00ff01fffffff0fc00ffc00000000003fc03f1e1c719c66603ffffff37fffe57ff8ff3fcfc066666666cccccad500000e667f3333333266666a55
  | 1, 9 => 0xff8cfff301ff99ff9bff33fbf407e1f87f83c3ffc3ff87879b3ffffc0000000000000ffffff807fffffe000ff00ff01ff99fdf00000000001ffffe1e3fffc01ffff1fc7e78333333336666656abfffc00fff80000000ffffff8781ff801fff00ff00fe01fe070f
  | 1, 10 => 0x3c3c01e1e1e1c000000660000000003fffffff8000003fc0fc3ffff078787878f0f0f3660e398e667f3333333266666a55fffffffffe66666667fffffffe0001ffff83fffffff8000003fc0003fffffffffffff0000007f8000000000fffffffe00000000
  | 1, 11 => 0xffff00003e00000003fffffe01f801ff8003ffffffc7ffffe3fc0fc3f0f007ffffffff0f0f3667fffffffe0ffccffcdffffffffffff00003e00000003fc03f001fffffffffc0003fff80007fc038e338ccc07fe67fe6cccccad571c60000000000000199999500
  | 1, 12 => 0x3e1e1e1e1c3c3c3266000000007c00cc00c801980817fe33ffcc066666666cccccad501f87ffe00fff0fff1e1e1e6fce38ce33fc199ff99ff33332b5e07e1f80003c003c00787879b03ffffffff07fffffff0000007ff1c6719980fcfcfcfdf9f9f7ee
  | 1, 13 => 0xffffffffc19999999bfffffffe07e1f878000000000787879b33f03fff0f07f807f80ff0ffcf9fe000000000000000000000000fc0f03c3c018181818303022440001ffff83fffffff8000003fc0ffc00ff000000000000000007fffffffe0fff0fff1ffe1fefc
  | 1, 14 => 0xffff00003ffffffffffffffffe00e600007c00000000019808000000000007fffff80ffff007ffe07ffffe0fffffffe1e1e19ffe38ce33301ffffffff33332bfff801ff8003fc03fc07f807e3c38ff3fcfc066666666fcfcfbf7000000000000000001ffffffff
  | 1, 15 => 0xfffffc3c3fe1e1e1e3ffffff98000000007c00cc00c8000000000fc3f0f0066666666c0c0c2440000000000fffffffffffe00ff0000000001e1e1e1e000000001fffff8780303030306666656200fc000f0f807f807f00f003067fffffffffffffffff999995aa
  | 2, 0 => 0xffffffffc1ffffffff33332bfff801ff807ffffffff8000000000ffc00ff00066006600cc02857e00000000ff00ff01fe01f8f00000ffffc1fffffffffffffffff801ffff83fc03fc07f807e3fffffc0000f80000000fffffffffff800001f00000001ffe1fe00
  | 2, 1 => 0xe38cfff301ff99ff9b33332bf40001fffffffffffff99999abfffffc0000000000000ffffff80000000001fff00ff0000000000fffffffffe000001fc0003fe01ffffc6660333333337fffffeab8e33ffff066666666cccccad5000000001f3333333200000000
  | 2, 2 => 0xffffffffc1fffffffffffffffffffe007ffc00000007fffffc038fff8cff066666666cccccad57fffffffe000000001ffffffffffffffffc00000000000000001c719c66603fffffffe666656abf003ff0007fffffffff00fc787e007fe000ffffff01fffff8ff
  | 2, 3 => 0xe38cffffc19999999b33332bffc719c6660333333336666656abffffffff066666666cccccad501f87e1e00c0c0c0c1818184880000000001fffe0003ffffffffffffffff83f333f337e667d7a80000000007fffffffffff007ffe0781e1e0000000001e1e1933
  | 2, 4 => 0xffffe333019999999b33332b540001ffffffffffffffffffffffffffffffff8787878ffffffe67e007fe000cc00cc01fe01f8a0000000003e00000000ccccd400000000007ffc03fc0000000003ffffffff078787878ffffffff81f87e1e0000000001e1e1e6cc
  | 2, 5 => 0x3ffffffffc000000000001ffff8000000000000003fc0000000007fff8000ffff007f800000000000000000000000000000ffffc1fffffffc00000001ffffffffff33333337fffffeabfffc0000fffffffff0000000071c6719980cccccccdffffffff
  | 2, 6 => 0x3f0fc3c3ffffffffc00000001fffff87803c3c3c3c787879b33ffffffff078007800f000f060000000001f00ff00fe00000000ffffffffc1e1e1e1e000000001fffe00000000000007878798000003ffff00000000000000000000000001fffffffffffffffff
  | 2, 7 => 0xffffff3f3ff9f9f9fbffffffddfffe00007ffc03fc07fffffc03fffff0f0fffffffffffffffe67ffffffffffffffffffe01f8f00000ffc001fe01fe00000001e1fffff8787c00000007fffffc03fffff0f000000000000000000000000001f00ff00fe01fe070f
  | 2, 8 => 0x1ffffffff83fc03fc07fffffffffffff000ff8007800ffffffe0000000001ff0f0f0f000000000fc0f03c3c00000000000000001ffffffff80000000078787980000000000f87878787000000007ffffffe1ffff0fff1fffffffc
  | 2, 9 => 0x1ffe1fff87fffffffffff87fbf3fffffffffffffffffffffff8071fe7f9f9ffffffffff9f9f7ee
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdb6fb7fff7fffffdfffffd6ffff921ff8013fc03fc07f807e3c09fc12000128282828f0f0f300492500001f55555554aaaabf00db6fb7fffbffffffdffffd7bfff92090001154015407f807e0009fc3f0f0178787878f0f0f3667ffffffff0aaaaaaab555540ff
  | 0, 1 => 0xdb2db7f75bffffff9bfffd7bffb6df6fffe3fffeaaaffff803fffe73ffcc2ffe67fe6ffccfefd492549555ffffffffeaaaabf00ffff48003eaaaaaaabfffffe01f921ff8002a802a805500503c3fffffffffffffffffffffffffedb7dbfff9ffffeeeffffe95ff
  | 0, 2 => 0xb7fa48003eaaaaaaabd7d7fe01fb6adaaab3fffd5407ffffe3ff9ff3fcfc1fe7e7e7efcfcfbf7249292aaa8ffff0001fffe00fffedadaaaabffddffdffd13fa01b6df6ffff7ffffffbffffaf7ff6dbedfffdffffff7fffff5bfffffea4000f55555555ffffff00
  | 0, 3 => 0x924a92aaa3dddddddd11112a01fffe90007d55555557fffffc03fe73accc2eee66ee6ffccfed54925495555ffeeffeeaa88bd00fed8ffea0ffff9fffbfd53ffe1249525554ffbfbfbfaa2a2dc038e338ccc0e6666666cccccad54925495553fefefefea8a8b700
  | 0, 4 => 0x1250015400000000002a8001f249525557ffffffffaaaaafc03f2436a0027f807f80ff00fc00000000000f55555554aaaabf00fedaffeaabffddffdffd13fbe16db490007d55555557aaaffc03fff3fffc3fffe7ffefffcffff65b6dbbfabfffffcfdfffeb7ff
  | 0, 5 => 0xffffdaaaa3dddddddfbbbbaa01ffffffffcffbfbfbfff7f7dffffb6b6aaaa7fd57fd5ff00fc007ffeffffaffffffffdffffffff26d0fc2805e1e1e1e3c143cd816ff5fd7d4ffbfbfbffa7a7df32492a4aaafffffffff55555f804904495105ffccffccaa88bd00
  | 0, 6 => 0xfeda48003eaaaaaaabfd57fe01b24b6faab3fffffc07fffae3fdb6d5b555000000000aaaaa07fdbfd6d555fffffffffebebff00b490fe8009fe01fe03d403f181965b6fffa7ffffbbbffffa57ff9ff3accc1ee6e6e6efcfcfbd54925495550aaaaaaaa00000000
  | 0, 7 => 0x27f0fc3c014141414282828199cff890000d51515157e7e7dc03fa63ffaa2fff77ff7ff44fef87ffffffff7fffefffffffdffff249048000c000022200002d4004921f80003c003c007800783000002dfff0555555550000007f93f86c1402f0f0f0f1e1e1e600
  | 0, 8 => 0xd80f03c3fa1e1e1e1c3c3c3267fdb5ff8057fd13fd17fa27f7c2dfebfafaffffffffff5f5ffe6492549555ffffffffeaaaabf00ffff4800228888888bbbbbaa01f921ff803ffd57fd57faafffc0000000002aaa22aa255445e807f687ff406fff0fff1fea1fef0
  | 0, 9 => 0xfffffffff7fffffdffffffeffe06df6fffeeabfeabf807f81ffe092248a81fe7e7e7e54545b8013f824000f55555555ebebff00ffff48002000000002aaaa8001f921ff8013fc03fc07f807e3c3ce33cecc2ffe67fe6ddccded57e4fffe1f5ff0eff0ffe1df9f3
  | 0, 10 => 0xb7fafc3c3febebebebd7d7ff99224b252a93fc03fc02ad52e03d249495556ffffaaa2ffff5effffce24000555445545ff99fd00fc90ffffc9ff55ff57fc03f1ffffffffffffffffffffffffffffffff6aaafffffffffffffff807fffa4001f55555555ffffff00
  | 0, 11 => 0x6db5daaa8155555556aaaa8001dffbfefeaffffff3f7ffffdffffb6bffaafffffffffff55fff85b6d7f555fffffffffeaabffc034924880a80000060400029000db6adaaabd55555557fffffffe9fe3fafa1ff7f7f7ff4f4fbe65bfd24001354545455e9e9f700
  | 0, 12 => 0x63000cf40066006400cc040b6ff5fc7c4ff3f3f3f7a7a7df309fc12f0f12d2d2d2df0f0f319a40280a0ac0101010016160833fc9048001eaaaaaaabfd57fe01ffffffffc7bbbbbbbf777757ff6dbc9555cffffa222ffff4affb6dab6aaa000000001555540ff
  | 0, 13 => 0xa7f8480006a8a8a8abd3d3ee01ffffffffd7ffbbffbfff77f7fc9ffff0ff9f87f787ff0fef3e7c92512aabf55555554aaaabfff0125b7ffc15555555402a801ff6ff490007d55555557afaffc03fb6b6aaafffffffffff55ff804925495554ffaaffaaaa00b800
  | 0, 14 => 0x924a92aaa15555555400000001fdb5ffd55ffffbfffffaa7ffc2dfe3faf83fffe7ffef5f4ffe612487e0002f050f051e0a1e6c026d0480004a0a0a0a3c143cc004fe1f87836969696952d2d67336dbe9dddcffffe666ffff4aff81b7801ffb00ff00fe01fe070f
  | 0, 15 => 0xe38cf7ffc3dddddddf33332bffff39ffff97ffbbffbffe67f7ffdffbfefe9ff7f7f7ffcfcfbf771e6799d83fcfcfcfdb9b9b7aa820892aa83dddddddd11112a0000016fffbffffffffaaaaafffff243ff003ffaa7faaff54fff87ff87ffe06fff0fff1ffe1fefc
  | 1, 0 => 0x924a92aabffffffffd55557e01fffffffffffffffffffffffffc9fc3f0f0178787878f0f0f366000000000f55555554aaaabf00fffffff323dd99dd9bbbbbabf44fe1ffff8bebebebef87879bfc000000007088888881111150013f87e1e0ff5f5f5f5ebebffcc
  | 1, 1 => 0x27f0d82805e1e1e1e3c3c3cc01b01e0505743c3c3c38787864009fc3f0f0178787878f0f0f3667ffffffff4ffaaffabff55f8ffe3ade337439999999b33bb2b5ffffffe7e4ff3f3f3f7f7f7dfbbf243ff0027f807f80ff00fc785bfd7f5f52fafafafbe1e1e6cc
  | 1, 2 => 0xffffffffe7fdfdfdfffbfbeffffdb5ffd553feabfeaff807e3c12494955557fffa828ffff537fffffa4001000000001555540000000b6be8155555554000001984fe1f8780bc3c3c3c787879b32492a08888e666666644444a807bff24001f55555555fbfbff00
  | 1, 3 => 0xb43c01414141400000019806de007fec03fc03f807f81c3c9fc3f0f0778f8f8f8f1f1f7667ffff59991cccccccdddddd5aafc90ffffc9ff55ff57fc03f1fffdb5ffd542aaaaaaad500503c3bef7bddd0e6666666eeeeeaffdbfd24001250505051e1e1e600
  | 1, 4 => 0xffffdaaabffffffffffffffe00db6adaaabd55555557fffffffe40024a0027f807f8055005c007e4fffe1f4ff0aff0bfe15f8f3ffffffffe9ff55ff57feabf1ffffffb55542aaaaaaad55550003603c0000e828282820f0f0c807fffa4001555445545ffddfd00
  | 1, 5 => 0xffff4bc3febebebebffffffe67ffffffffcbebebebefd7d79bff9ff3ffff1ff7f7f7ffcfcfbffffffb6aabf55555555fffffffffedaffc03ffeabfeabfd57ffe1ffffd6665777337737ff77f6abffffffffafff77ff7ffeefefff3ce7f9981fcccfccdf999f5ea
  | 1, 6 => 0xf3cef3bba3dddddddf33332b55f7dfefffe7ffffbbbffffe57fff243f00027a807a80ff00fc6001b7801ffb00ff00fe01fe070f036f00003600aa00a803fc0e01b01e0780743c143c10787864c3fb6bffaab7ffd7ffdff50ff78000000000455005500aa00b800
  | 1, 7 => 0x27f0fc3c05e1e1e1e3c3c3cd984fe1f8781bd7c3d7c7af87fb33f2436a0027f807f80ff00fc007ffffffff5ffeeffefffddfdffffffffffebffddffdfffbbfbffdf7bffff87bbbbbbbf777757ffff7bffee8f7777777eecceafd5bf87f5e06fff0fff1ebe1fecc
  | 1, 8 => 0xffffffffe7fdfdfdfffbfbeffe30060181f00c0c0c0818182045b6d5b555000000000aaaaa07fffffffe01fff55ff55fffffff06c906d400000000002a80281e1f75befeeb7ffffff37fffef7ff9ff3fcfc0f6767676ececeaf700000a666e3333333222222a55
  | 1, 9 => 0xffdefffbabffddffdfff33fbf44fe1f87f8bc3ebc3ef87879b3db6d52000000000000aaaaa0007fffffe015ff44ff45ffddfdf04b65b57d55ffffe1e3fffd4dfff71fc7e7c73b3b3b3e767656effffd2055faaaaaaaaffffff878092800aab0055005401fe070f
  | 1, 10 => 0x3c3c01414141400000066000000000000000000000000009fc3ffff17d7d7d7df0f0f37f861886222e1111111066666a556db56d555c22222222eeeed5fe00004aaa8000000000000003fe492adffffffffffff55555fff8000495540aaaaaaaa00000000
  | 1, 11 => 0x6db548001eaaaaaaabfffffe01ffebfffabbffffffc7fffffbfc9fc3fafa17d7d7d7df0f0f3667fdefffba5ffccffcdffddfdffffff48003eaaaaaaabfffffe00492090001c000155500007fc03cf3bceeeafff77ff7ddccded579e72000114444444599999500
  | 1, 12 => 0x1a0a0a0a081414320000000000280044004000880803fe73ffcc0f7667766eecceafd13f87ffe02faf0faf1e1e1e6fce38ce33fc399dd99df33332b5e4fe1f8000bc143c14787879b03ffffffff855555555aaaaa07ff1c6719983dcdcdcddb9b9b7aa
  | 1, 13 => 0xffffffffe3dddddddfbbbbabfe4fe0d828094141414787879b33f257ff0527f807f80ff0afc79fe4824000455005501fe01f800d80f03c3e21c1c1c1c3838226724956fffc2aaaaaaa8000003fc0dbc00ff80055005500aa0007fffffffff6fffafffbfff5feff
  | 1, 14 => 0xffff48003eaaaaaaabfffffe0000c600006800440040019808036dbedfffe7fffffd5ffff5c7fa402dbffe0aaaaaaaa141400ffe38ce333039999999b33332b55fdb5ff8053fc03fc07f807e3c39ef3bcdc0e6666666ececeaf700000000000000000000000000
  | 1, 15 => 0xfffffc3c3febebebebffffff98008400116800cc00c800880802dfebfafa8f7777777e4e4eae62492dbffe8ffffaaabfffe00ff0240902805e1e1e1e141414c01fffff8784793939397777757300da800fad807f807f00f503867fffffffffffffffffffffffff
  | 2, 0 => 0xffffffffe3dddddddfbbbbabfffdb5ffd57ffffffffffaafffc00dbc00ff88077007700ee0287fe4824000455005501fe01f8000000b7ffc155555554000001fff921ffaa93fc03fc07f807e3fffffd2000faaaaaaaaffffff807ffd24001f55555555ffebff00
  | 2, 1 => 0xe38cf7f303dd99dd9b33332bf400016fffbaeeeeeee88888abffbef520000a2222222eeeeea80492549555ffffffffeaaaabf0026da482aa6000001fc00028e01df7bd6660733333337777756ab8e33dfff0f7777777cccccaff800000000e1111111022222a00
  | 2, 2 => 0x6db5ffffc155555556aaaa81fffffe907ffd57fd57fffffffc3f8fbf8cff8e6776677cceecad7fffffffff0aaaaaaab555540ff6db56d554000000002aaaa81ffc719e77707bbbbbbbe666656abf243ffaa27fd57fd5ff00fc787ffffffffcffffffabfffff8ff
  | 2, 3 => 0xe38ce777439999999b33332bffe79dc6664733333336666656abbef7bddd0e6666666eeeeeaff93f87e1e00e0e0e0e1c1c1c4cc4925255551fffe0003fffc01ffffffffffc7fbbbfbbff777d7fd2494955547fff8000ffff007fa40280a0a00000000014140033
  | 2, 4 => 0xfffffbbba3dddddddfbbbbab5400016fffbffffffffaaaaaffffffffffffffffffffffffffffffe487fe004ff00ff01fe01f8f0000000001c2222222044445401249525007ffd57fd52aaaafc01bfd7f5f5178787878fafaf37f92d8360a0000000001414140cc
  | 2, 5 => 0x1eaaaaaaa955557e0000004aaa8000000000000003ff6dbc9555c7fff8000ffff007fc92500001144444444888895000000b7ffc155555554000001ffffffffffffffffffffffffffffffff6aaafffffffffffffff8071c6719981cccccccd999995aa
  | 2, 6 => 0xb7fafebebfffffffffd7d7ff99fffff8784bc3c3c3c7d7d79b33ffffffff87d557d55faaaf07f812500155b00ff00fe00aa0700ffffffffe5f5f5f5f7ebebcdfffffe90004941414147d7d798000002dfff0555555550000007fc92549555ffffffffeaaaabf00
  | 2, 7 => 0xffffff3f3ffbfbfbfbffffffddffffb5007ffd57fd57fffffc03fffffafafffffffffffffffe67fffffffffffffffffffffffff0000b7c00154015400000001e1fffff8787fd7d7d7d7ffffff33fffff0f0850505050aaaaa066000000000b0055005400aa0700
  | 2, 8 => 0x924a0000200000000000000001fb6bffaa93fc03fc07fd57e3fffffff000ffaaafaaaffffffe0492548141ff5f5f5f4aaaabf00d80f03c3e01414141428280067ffffffffcbebebebefd7d79bfe40280a0ae8787878705050c807ffffffe1ffff5fff5fffffffc
  | 2, 9 => 0x1fff5fffd7fffffffffffaffff3ffffffffffffffffffffffffffbff7fdfdffffffffffbfbffee
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 103 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 103 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 331 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 331 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 331 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 331 then wireAt i else 0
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
  | 5 => 3
  | 6 => 97
  | 7 => 809
  | 8 => 499
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe33a86f663e837a231c5a4d2
  | 6, 0 => 0x788c44d87821b33a75419aa86fdd04f86e8aaa406d83d3dd6bd9714e6a11d6826405ab19630861a45cb2106e5af05b7f59cab69e57e3b190562ac7fe5520054e50ebddcd4feae5684f8dc8494f5865c34d59fb3d485b9bb746982b5a4572e4f64480493d440efe6143d8078742e88dd6421823f940466ee43ecc06863d843a463c796c593bf38b793bb22468355dac2534194d7933a8ee9e309ef894304ec02f2e2ac7832d9447ee2c0115732bf15cb22ba7b16a2afac5c02ae9b58327c5b48e26e2686b2542272d1c6e78cf1b77dd1e1757caf3136adfdf126cc6530c6bdf5f0b9d5cb20b28ac560aa3621c0967c427050f5b2f044cc7640400056201c6b552
  | 6, 1 => 0xf6fa5bb4ef8673c7e8ac76e0dbb81e95d34b7e3fd2c81dc6ccf58f1dc8d1c9c6c6766d19c16d18f0bedcf06bb853499cadb63f87aae1d2d6a60148cda3b4b5a4a13af7999847ea3691504ffa8ec4ef45890e09fe88c32a7988a62d75876bad0986fbb62e86ee688f8630973c8081dd847eee9ba57dc920bc7cc765257a1b1230796e947f
  | 7, 0 => 0xc7fb08e0c7697f70c51f0e90c1620b20bf9b96f0bcedc7f0bc7503e0bb963950b9cd77b0b4507a70b0786ce0a91bd830a5779500a4866b60a2dc35509f9386e09e815d909cc390809c352630971519808ff05a50894db8b087b508f0877c8980868d31f0854b334080ed28007d7ed97076ca8b5073101d60728576d06ea8bbd06d3d5a706b831c806af82ed06a5887306293b21061c45b505b7634a0562d82e0536ccb804c274a204bc78390414915903fa30bf039d8bc803983001036ac188034829b8032038d302c3ed5002c0323a0298add0027f7625025be68501dfc60501d9bbc601c6afaa01c1d4af016eee0900e3454100ddacaa00957acb008fd607
  | 7, 1 => 0x18f85fc118d90b4118bc9b5318b00d691874ded0182e784d17f82e6017dcf0d8173fb09716e500d916db87d516af9674166030cc1651579f163044fe160187df15c4d82714f09fbe14e9bf2214d7ac8414a7a4591455064214260f3d13fdc17713db80c413b0044513a69426137d159a135606d1133d416c131dec391305d17812f79db5122b430412210860121c531b120d0f3e11ed677b11bc4585119315e11184775f10e7060f10b7f35f10a1038e1090d4931058ad200fd0eae90fa9733d0fa57d720f5ab08d0f53520c0f2360c70eb4685e0e9bbe830e657e930e150fb00e0c5a510dffa8a60d8828d40d69f8b30d4096dc0d1c85c60cd582ae0cbe7aec
  | 7, 2 => 0x2636069325b64e9e259602d125952790258993a22559e1072551c1ca254128a7251c576524b2ba812449b05c2421e4f823f4142323d66c0123622185233bb589231a64bb22ee679722e2f89f22cac6db22bed460223690b1222105b121f97daf21aef5ac2184631e215c99cb2095c4822086e9f0200b82a61fe61bc21fd4b6831f8edde81f5c86281f0ebbb21efb0e661e1458bc1df8bd821df125b11dd46e5c1dc56f2a1dbcaf411d54a8761cfaceec1cd4e2461caf01861cadccc41c9b82401c8014c21c2440a01c1edb651c1b4f211bbca6341bad57cd1b3e165a1b37b0251ad7126d1ad303bf1ace148f1ab58e3a1a1cd7b019c335571931313f18fa9369
  | 7, 3 => 0x342ef2dd3416267d33f4f10c33a1d4ea3394978f3347b6d533153461328181fc327d376f3270a40e32607e9c324b965f31e7888831932a8631336a2330fdb59830cb4cad30be63353020404e300dcf042ffdb8462fcf205e2f4f3ae72ee83a8a2e5488252e2afef12de920fd2d8901cd2d84f1f12d7e1fcd2d1f897c2cc663a72cbc75032c76e7bc2c6000622bdfc8002bd80c312bc41b672bbd11232b87e9732b7899f42b03ffa72ac8d3692abb391d2a3acd562a35613d29e3487529d8b8d129bd61b229b979b429ab40a12946032728f4c9af28c82b42289e16f42899f5ac289969d027a47321278b7ca5272ca48626ee0abc26c7b764268e3f46264e2f2e
  | 7, 4 => 0x3f61959f3f5ade7b3f4384b93f2e5e1d3f0028873ecc601d3eb9fe2e3eb6b16d3ea0d5ee3e5784fc3e5214dd3e402fca3e2400eb3dfd546b3df1af803dc122773d6763583d2f48c03c3132a73c1d7d8b3c1464d73bc6ce883bac22e33ba5cbe53b9698793b8dcaae3b56b80b3b0164463ad32eb03acbca7e3a6dfa2b3a49bb1f39cae2fd39c5acda39c4b5a939886664398723eb393070e1390a1faa38c0621238468b1c383a15fa380bdca037cda43737a9b3b8377d3bda377b65ae37754f5e37535db6372e4aa637235dc336e058d836a54b32365fa8203652973f35d2ac5935c8ed59358ad629358a3eb335698f6935179ab534ee810e349b70193489fd6b
  | 7, 5 => 0x4eec50ff4eb01f0b4e6491014ddf04e94dd2f6ac4d8ff10f4d5727714ca79cec4c7b214e4c76b6584c2d0a244c1cf3cc4bf7bf074bf060da4bec6c984be9b81f4bd2085f4bc22b444b36c4684acb698b4ab3b23d4a80849f4a6c5dec4a1e2fb049ba94ef495d7fa148e36a4a4841fa0347f7571e477d641f47575b0e474f6aeb47227eea46c36d35463fb2194611317c45901eb44536b55c44b670734434ab2042c239c342bf322f427d6d00425cbab842308009422a4e42421a610e41ee1c4e41e3a4fe41a98f12416478b34162830c4152bf764141bd05412ec884412de94d412b806d40b9507d40b0f8cf4025e69b3fd7371e3fbaa9753fa1949d3f688156
  | 7, 6 => 0x60f5c7d660f3eff560c74965602a08815ff310fc5fe1b2e85f02e4255ece017d5ec12da15e7eeda35e4d2a625e2af37d5da9cdb15d2738d75cd78c065cbea7345c240b335bd404c65ba40c035a9addfb5a965afb5a9404515a3f1ea55a25d2055a1f307859d13eaa59b96e775860b06657fc45db57896fd057070c4f56c60c8356b3e7e0568df1eb566de424565609d955d71e3d55d23dd355cf124055a56d0754dc619954d16d1a548c513f547a41505429d84b5402e19b53fe502253f4d42853ba1c8253a6c74252fb25a852564fcc520bfec051d91ac951bceae6518a81b5511a28bf50e9c05a50546cb050447e7d4fd0fd9e4fa9cd984f85a9594f3d0cc0
  | 7, 7 => 0x7671f94a763e52c07635c756761b003275a999bc753cd87c74ca009b741e30077378819a7376092573405c5672e83991729ab36a728c1df7727c228272792a9472395a88717509e2715faa2e7131f8f070f2bb8470b063d4708d871c708c04e0706e7105705096566f9882be6f776f6e6ea2cc196e295eb96e13b0096df22b9e6d97da976cd6c8606cb71cf26c7422766c5f0b096be78ade6ba53ddb6b91a0936b704acf6b4df5586af397156889e073682b5ec46810f87c67ba188f675cdf696747949566c92d0466a5e3ea666906cc65cee4de64e7d4c5642f99e063e67dd563e0daa362e40f5e625d6376622c788561e7721761c90b8661c630e361072352
  | 7, 8 => 0x8b76b0ec8b25766d8b1197d98a6c67b38a1e2f2d8a09b4da896c9c9e894eb3d188b6579988856b3a882df267882176cf88100a5d87e2d2c087c5dd09879cb8be878ee18486e6368f8653a9c8857a9b8084c31ad4848f9194842f58ea842ce84783fe0d7283e6ada883e4a92083b60a8a8398e33283276b4f832734518269d182823aeeab81c13d0e81104681806297bd7ff077797fd1139b7fa543ec7f1d24c57e1af66f7e09ce287de86fc37ddc08ac7d4e079d7d475ee27d3698b97cea88a37c35fc257b4e07a07b2762c17b2246947ae5581c7a9013887a5ea19079f6d084794fb8d078ee185978c323a5786ac26e78273e62776d562d77210dc976b53c2b
  | 7, 9 => 0xa00816c69fa7d0499f25729f9ef5815a9e8267929e57715f9e176ecb9dbfc3e49dbd96649d6834e89d1cd3b69cd7f1cd9cb6c4159c5450049c2486ca9b6934b99b56ddee9b3bcf879a90102d9a5746929a3e72399a0a5e8b99eba47299d39a8b998d9e2a99890587993a630599341ec898d7655998d1cf5498cd05709823d74397acbdb19757991a96ec295d9560a453955aa24e94e862f89487dfc6941cd0bf93da54a193cbe0d291fefe1091519451913c4cbb913be5a19126458f9117501e90c0102f90bc0181901b65d28faa386b8f3c0d418eec82708ed7b53c8e49d6b58e4095808d391bff8d31ab898d28ae598c5bedf68c492e8e8c0fcc978bea85a1
  | 7, 10 => 0xbc62989dbc0d8811bbe5a1e7bba7e2a8ba417da3ba2541ddb9b17a84b98de3f4b8d73c9cb89c9b0fb89a4bd5b86da8c8b845b87ab7d86cd2b7bd130eb7a1f54db6d29461b6223002b5582c3eb44b4698b42f5aa3b4098ec8b374fb76b3184682b298a124b032edd5aff5525cafa095e0af716426af01d4f2aded6138ac124d99abbbaa1babb50135ab933007ab739c09ab468195aafa63baa96babe1a9430d46a92d13a9a7e0a385a6d67604a6b39975a6971700a64fa0e7a640357ba5f6ccc6a596f8baa56db6dba55672b6a51d4be4a4d3afe8a4c2c051a48b30b0a371ff8fa2af6169a28f9fb3a26cdf26a1d88848a13bc272a0fd57dfa0fc0317a0c698b2
  | 7, 11 => 0xe3ce679fe38693b2e1e899f6df8e9053dedfcd84ddbba01fdca201e3dbc2816ddbbbd8b2db8828b0db57c61ad9540efed8aed5b3d82b1f97d7eff94dd74b9fccd6f70c71d5fe0f03d3dcf19fd3ba4fddd3a5818ad33df032d31ed56bd31eb0b6d2a55aa0d280a71fd09a36e9d03f9e2ed02833bacf007eb0ce2f878cce229952cddc2cc9cdd54932cd3d5fe9cd1e72efcc493475cc3ff22ccb82671bcb781917cb1e4658cad384d9ca6dabcfca1b98ddca0578e5c9e74de4c871321ac6db6c58c67f23bdc5f8d7a5c5baed76c48290e4c463f80ac4484cb1c439c78cc2a9caabc28dedf6c2217747c1816788c1609695c11c134cbe116d8cbdd6c696bd339cbe
  | 7, 12 => 0xff6babe3fe6bb3f9fdf39789fde618fefd77de46fa82cad5fa73d564fa6d2ca9f9fde3c6f906bdb1f8b10098f84907b6f7db01daf766e720f72cb833f6be1b59f473714bf0f93e04f0efa983efeb3a30eeaa9cb3ee5db8d9edc161b4edb1d2a7ec48cf8fec327af5ebe9a055ebbf6fd7eba62559eb502601eab07953ea7e5a58e9f30323e984d8d0e8b96856e8551ca6e7f9ecdfe603d098e4f807a6e4e67999e3e840e8
  | 8, 0 => 0x1203cd3d12034bf41201c57111f56dd811a74fbc113370611088948f100673930fd78a7a0fccaf800f5790440f3fa5900f2555520f0eb80d0ebc67fb0e1ba54d0e0815b50dd52f760dc84fe20cf90b1c0ce9471e0c773f860c6a0e1c0c5d09e50adca4e30ab35a530a7b81a90a7084620a6e173a0a39349c0a318f150a1fa6d60a1983df098434f4089092cb0833f081075bdb93074f616d074f5184072f7f9a069910f806313f6305dedabf05bab0a9053879fc04f8aa7204d9263804c063540449746d0437229603c5ab72039fa6b5030285c302bdf6fc02aad2c5029f3d0302364b0c021425eb01dbcf08012c9525011ae94c00ddf2a30028e6e600274461
  | 8, 1 => 0x2e33970b2d964cd22d8fa4172d4e2c012d3767d92cfa0dc62b6edaf12adb030f2a709c152a68cb132a4383fa29c1469029bd37e2299e18fb294fefd22946da27292cd5a0290b68da28c93b4a28c111d327acf03a27700177264ef7d725c7729b254a64ef25050bbd24ebbc022406283b239cfdf323511c7e2337f35b22e2f89f224ab55920d44a151fe0c7f31f6c42e51f233dd11dedaf2f1ca7503e1c92f1f71c726da01c4f9d401bfa5e071b7a5e6c1b5837d81afe2ed51ac0a6871a0a904719056fde18d249fc184d87b4182316f117e236e61795e897168f19c1166078f414d87607148bea7d145fd9fd13f182571398ef501363b45d13172ba712621fea
  | 8, 2 => 0x4813172c47b97a1f47aa86504750e8494732c7a14719203d465f8381465611ed4518904744bce07c44542e9c43007ac441bf3ebf40fbaa5140bb7374404f1c0b3f6bf1183f22939f3ef803273eeef4383eb9d19d3ea9d6383e95daab3e921bea3e26646d3d79f0be3ceb48163ccdfadc3cc3a4413c7335f03c1a0eb13bef7fd43bec44403b833cf43b772aa23a9b4ae03a5d6d8d38e13390378e462f37839df336b8da2f35d682b2353ad8eb351f28e73517af45346eef69342fa729340a2dc333fa8a6f32624d2e326090e2321af59831fa58a831f62cad31cf51d531cd2cc231a90883316461b03157935130dfb2f8304d10ac2f6adf782efd20052e5ad0f4
  | 8, 3 => 0x5f0070025ed814615ec4e5225e2929975e10b92b5df314645d9313835d7a95f95c99a7b05c2fe5c95c0969285b9c324c5b642e405b5f44915ab1743c5a4f1bf459e3bf5459e10fc7583fe4dd5709eed657071c3856821911561caa3e55802c5955432b305531749d551c322b551bf51d54faa4b653af9a6d5398c6f2530624a6529774c25288adbf528823fa5146eedb5024b8534f47666b4f402cf04f3dc68f4ef8d9b44ee79c974e608dc84d654bd94d4d1ae64d1f0d0a4d0926484ceeee9e4c197ce34beff0934bc1e32f4b8bd0864b7de2204b68370a4b1a6c944ad6c4c94a3e12424982a83a493fdda948f2133348ecdfec4881287348729a87485d3356
  | 8, 4 => 0x7f3218677e66cd0b7e5546467cd1c3137cc8d37b7c5139427be224367b71e4607b4f81ea7b19ce8c7aa961167a71e2597a4a86af7a32246e79eed83c77d5462576c6f06576104223757c98e975799391755088bc74b531aa72ddcc4d726882b67265fc2771e3484c71df6540705be07b6ff842d26fe334a96fdfd4706fdeeb236fc23a426f18262b6ece9a516e9f6f316def1a866d9071996d7021b16be756ea6ba5f3e66ad2bbe86a43e06669a020e9694327da687be4eb66a83bea6684927765ac0cb865a9e55465a3f96a658d4dec64551b2863e0daa3632cf898629d57ab6256236e623d59bb61ea5a3f61aab76f6176ff9360e283725faa0f485f42f66a
  | 8, 5 => 0xa6ccf1cda69ea38aa4a1cf37a443ceb6a22ad984a1b7ccb9a0cdf1f5a01ea3699f796eda9f7083209ea809f79e6b37349b2729919a6fb15599f3538199ef25fd99eba47298a02c33988a940b980b9786971b78fa971576b3969dce7693ef512a9315886a92e93b1e92e0a5cc92b76c1d925864339117501e90bdf752904481bd8e8a72468d8d8c8c8d7050208d6196138d2ca4e58cf9d90f8ca426748c564a1f8b46ae33891d8b73891622078900296988d05816887fc3178870e3ea879cb8be878f7c00873a78128679d8ee84554d6184515c62843c130383f51b85838f11738379858d81825f168166b81280bf2f298028538a7fe33ba27fc58d287f4e6f71
  | 8, 6 => 0xd553ab03d4950c5cd4289873d4029aa7d220727dd1a4df00d12c9509cf7e006aceb0de56cd75390eccf611f9cb510693cb0bf4d2caea6e3dcaada87dc9dc7472c949d226c6ff1725c550af1cc401c7bcc397ce49c32161ebc31a71ffc28895cfc23db30dc1c961a3c1a17268c174ce48c16c4e23c0b1d38bc0847af0c01f313fbffa6377bf6ba5fcbee9bc69be47eddbbcb47917bc99bf6dbc493651bb73ec4eb94a71c2b917cd8fb8d96746b89cf869b7eb502eb78bf1b0b6c71285b63c66bbb4005fd8b36f1e86b359fd8cb3294770b2c7bb5ab270e6dfb1b9b89cb07cfb78aec60e88acd12ef0ac905a35ac88f15aab8d39dcaaa5def9a854886da7325707
  | 8, 7 => 0xfea82cddfe1aa226fe02d276f9eda84ff7e6f7f4f7705476f76ac41ff6ba45b7f5d284e5f4ea3e47f4d53b27f498f3c6f2301733f0f93e04f0ed0e96f0cb414af0af7675f09d6ea6ef86a911ee4e9137ee18f3a5ec49cb77ec02065ceb6e52dfea1cb7a9e92179cde7b46f4be642a797e605e7c2e4f1973be4ee52bee48b24f7e3db6be9e39c45fae2b31bb3e293db94e1e9a166e1b418c1e052c65fdff6d8e6dfdc66f4dfae7212df632782dcdb46dbdc400327d9ce1a0cd980a4dad9572f2ed8bf007fd85ec19bd5d1d8d7
  | 9, 0 => 0xebbf6fd7d54d50f2d292fa8ecbc2a3a1c439c78cb777c4cfb34acaf8a31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e586cdc5d3dd5d1c13d421e4436c21e2331caa44b2eaf12402a92cbe429b9032415d5932113753dcd12859ef011f2fca40542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x197518054c1400000000060000000004000000000100000000018008c980404000000000400000000010000000000102c221260a00000000042ea3040982b1118354c14000000000cc4460d530282a30209828010505880902c621260a0000000004000000000180000000008000000000800000000040020a011011058c414c140000000000000000000300000000000000010441c00000000018c45115305
  | 6, 1 => 0x200000000001908c1aa60a00000000000000000002001053108093a8c08260a004100e202000000000231118354c093a8c02a60a0000000004000000000190588414c1400c020a404000000000420b1882982800000000000000082202c4460d530200000000000000010440400c620a4040000041101000000000180000000000000000000c8161109305622306a9828000000001000000000080000000003
  | 6, 2 => 0x642306a9828010530080800000000060040500202000000000200000000018000000000099210413054c908209828000000000c0000000006c4460d5302000000000300000000012128c10260a5d46015305000000000300000000000000000000918350d5305002080910100000000000000000000000000411010000000001b1118354c0800000000069d460413054c90820982801850588080000000008c8460d5305
  | 6, 3 => 0x0
  | 7, 0 => 0x380000000008000000000e000000000300034209028000000000c006402a40a0000000007000b28a101000942548140000000004006010d202003106290280000000004008618840a00000000030001c0b1010001a31081400c220240400028412050018864102800062048140080a004040000000007003088a902800841048140060182404001640e202000000000300000000008004a12a40a0000000006
  | 7, 1 => 0x326a10280000000004000302440400265142050030884902800c8354814006c02a40a0000000001000000000100000000010008c10240a004310d2020021a0910100184304808008619040a0036002202000140710280099038814000000000c0000000004001a86a90100059038808000708240a00000000060000c0b10280002048808000000000c0031016205003088a9010000000000800000000000000000006
  | 7, 2 => 0x100019038808000000000400320d52050001c0b1010000000000400000000000036041205000a82a901000c4314808000000000e000000000600000000030001903881400000000040060508205001906a902800c0310808006202c40400008c4202000000000380180454808000000000c000280e205000a8209028000605481400c41aa40a000000000700000000038000000000c00c221a4040000000002
  | 7, 3 => 0x1c4090280000000000000008220200605042050020a0b1010011810481400000000060036081205000140a902800c8204814000000000e00000000000000c091010000000001c00c622a40400019012020021862101000c8048814000b22a40a00165142050000000000800d800880800000000080000000000002306a90100000000008000000000c004511520200000000008000a204814000008220e0000000006
  | 7, 4 => 0x212409028000000001800c421a40a002640e205000000000180114454814000508240a00604c8205000340a90280000000018000000000200038152050013280101000d4354808000122a4040000000001000000000300081058814002a08240a00038122020001c8090100000000018006402440a00000000020000c071010000000001c004c81c40a00430c4205000000000100000000018000000000e0000000007
  | 7, 5 => 0x3088a90100114454814000000000c00000000010000c64102800d8028814006210240a0000000006000000000200002304808006c82a40a00604c82050000000003800000000040000000004006210d205000346210100000000018000000c204006210520500000000030001a05481400000000080004816202000320910280019450814000319040a0000000007000000000280189410814000000000c0000000007
  | 7, 6 => 0xb28a101000c43148080000000006000000000600014209028018c414808002c81c4040036514202003106a9028000000001c000302c40a00360062050008020901000c4104814008a22a40a000000000100310869028000000000c0000000008000280e2050000000003000c4058808000301c40400600c5202000140910280016054814008c1aa4040004841205000000000000000450408006c00c40a0000000007
  | 7, 7 => 0x800c031480800000000060042508205003028210280000000008006a1aa40a000381220500034601010000a054814000000000200008c420200000000008000e104814000000000e000000000100000000030000204880800c620a404000181620200308869010000a31081400c41aa40a00350d52050001c0910280119310808000c82440a0000041107001b0011010000000001000000000020002812205
  | 7, 8 => 0x318829010018c414814008c1aa40a0001812202000000000080000000008002a0aa4040065441205000000000100181210814000000000800000000010002440902800d800880800000000060000000006000342090280000000018000000000e00300c4202002288a90100000000018000b22a40400018d52020001c0b101000c4314814006201c40a0065481205000000000100000048408008c02a40a0000000006
  | 7, 9 => 0x2288a901000000000180007024404003201620500308649028010c434814000000000e0000108105001328a101000c10588080000000008000000000600000000008018c424814008c1aa40a0036514205000000000300000000018000000000e0000000001000000000300019038814000a82440a00430c4202000a82a902800d503880800c020a404003201620500308649028000000001c00808244040000000007
  | 7, 10 => 0x218011010018c41480800000000000000000006000000000300054104814000d18840a0006514202000320910280002058808000c92840a000180e20200000000030018c424814006c82440a00365142050000c20902800d8018808000000000c000000000700188209028000e058814000000000c0000000003000000000100000000004000102c40400604c4205001a86a901000000184080000202204002640e205
  | 7, 11 => 0x31882901000d94508080020a2a40a00430c8205003188a9010018442481400c01aa404003100e205000000000380000000008008621a40a0000000006001b28a101000c4058808000d08240a00320d5205000000000200180314808000000000e0000000001002306a90100000038408000b02a40a0000000005000b20710280180414808000d18840a00620c520500014091028000a01881400c098840a0001812202
  | 7, 12 => 0x300000000018002ca2840a00601052020000000001000c405481400c021a40400068c0202000322a1028001904881400ca90240a0005812202003188a90280000000018000522a40a0000000002000000000380185420814000000000c000010010200218641028000000001800c221240a00360152050000000000800d8104814006410240a0004841205000000000200006300808000000000c0000000007
  | 7, 13 => 0x8000e204814008602c4040046041205000240b1028000000000c006c00440400430c4202001884090280180414808000c8a840a0045115202000000000300000000008000000000e00000000070000000001000c4434808000000000e0016514205001322090280000000004006a8244040000816202000000000300002310808000722a40a0042481205000006208100006414808000118a4040000000001
  | 7, 14 => 0x1880710100000000008000000000600038152050000c0b10280000000008000000000e000000000600230209028000000000c000a02a4040000000002000000000380000048408008c81c40400350d5202000328a1028000e048808000000000e00000000060000000001000c030480800c422a40a0000000001000000000100015454814002410240a000640e205001020b10280099450808000000000200600d5202
  | 7, 15 => 0x3188290100000058408006ca284040060416202000320710100000000014000000000c00604c42050000000003800c405880800c21aa40a0000015102000040310100000000004000000000c00068c4205002306a9010000000001c00c2a00404000000000600000600810000000000000c602c404000181620500000000020000000001c000301c40a00310d5202001aa409028010c434808004ca084040000000007
  | 7, 16 => 0x188071010018c4148140000000002004310d2050000000000800c8038814000910240a0000000004000000000180000000018002082c40a0000000004000040b10100006354814000000000400064d42050000000000800c4314814006418840a000391520200000000038000000001c008c02a40a000000000100034621010000010441c000302a40a0004915205000000000080184354814006218a40a0000000004
  | 7, 17 => 0x20001504881400001802040000000002001b0409028018443481400000000040026514202000000000080019048814000000000400604c420500180609010005903881400c4a0840a000000000200004071010000000001c0086188404000000000500000000030010c43481400c01aa4040040500202001900710280000000004000020020400000061020031282102800c4354808006081c4040000000007
  | 7, 18 => 0x10000000001c000b1aa40a00320d520500000000020000000001800c2a0040400000411010000000003000194508140086188404004310d2020013207102800994108080000000004000001210200188071010000000001c008c82a40a00000000020001c0a9028000000000800c018a4040001812205000000000080181320814000121a40400320152050000000000800c4048808002c81c40a00404c4202
  | 7, 19 => 0x380099104814000702c404000080e20200190091028000000001c000c81c40a0000000005000000000300181420814000000000c0006454205000000000080000038408008a22a40a0015041205001020b1028000000001c000000000c0030101202000326a1028018c454814000001c2040004915202001906a90280000000018000100c404000000000100000000030001903880800000000020000000001
  | 7, 20 => 0x1886a9010018035480800c099040a000180a20500000000038010541080800000000000000000001001a86a9028000a310814008682c40400000000070000000003000c4354808000102440400058c4202002180710100000000008006a1aa40a0006881205000040b1010000e04881400000000060000041107001900910280000000004008288240a0030412202000802090100000000004000510240a0000000000
  | 7, 21 => 0x403101001854008080000000004000641220500000000010000000001000000000080000000002002188690100000048408000702c4040036015205001880710100000300408006402c40a0021085205003108a90280000000004000000000c0000000001001b28a10280118354814004210a40a0000000006001084290280118354814000d02a40a000180a20500188091010000000000c000a82440a000000e102
  | 7, 22 => 0x3800c4354808000702c404000000000400000090810000000001800c622a404004144120500000000030000e058814000000000400000000070000000000800c8454814006210240a00364122020032a2090280181210814000002c204004310d20200080209010010c0488080000000004000000000400230031010000000001000000000040042508205000000000080000000018000902c4040042508205
  | 7, 23 => 0xc0b1010000000001000c622a40a003108120500000000038018c454814006402a40a0003816202001aa0710280184454808000000000a00000000070010820902800160548140000000002000481620200188091010018c454814008c02a40a00000000060010820902800000000100000000006000184120500000000030000000000c0000000002002508120500000000030000e058814008c1aa40a0041504202
  | 7, 24 => 0x3220b1010000003840800c682c4040000000003003188a90100000000004000b1aa4040000000002000000b08100000000008000c81c40a0063115202000000000100188454814000902c40a00460d52020018062101000401048080000000004004340e202001888a90100000000000004210a40a000640e205000240b10280000000018004c88240a0000000006003108a902800d8018814006a82a40a0000806202
  | 7, 25 => 0x200188641028000035040800000000040060484205003200b10100012058808006a82440a0000000002
  | 8, 0 => 0x62081000001204140000000002000000610500000820828000000840800000000040000006105000000708100000404408000000000e000001210500000000010000015041400000000020000006102000000000380000104414000021a204000001210500000030828000003841400000042040000101102000000000080000310414000001c20400001041020000009082800000184080000218204000000a105
  | 8, 1 => 0x38000031441400000a820a0000000001000000000300000000014000000000800000121050000080881000000000040000188204000000000100000000038000003840800000000020000000006000000000380000000008000008220400000c8105000000308100000058408000000000c0000085105000008a88100000048408000001c20400000c0102000000b0810000000840800000000020000012105
  | 8, 2 => 0x108100000058414000001c20a000001210200000000028000000001c000002c20a000009510500000030828000005840800001a82040000002102000000508280000304408000020820a000000000700000828828000003840800001aa20a0000016102000000000300000000004000021820a0000081105000008288280000104414000000000e0000002102000008a88100000324414000000c204000010c105
  | 8, 3 => 0x6a08280000058408000000000a0000000007000006288280000054414000000000a00000d5102000000908100000204414000002a204000000e102000002008100000038414000000000e0000000007000000908100000054414000000000c0000000006000008a08280000058408000000000200001011020000009081000000184140000000004000000610200000640828000043040800000000020000006102
  | 8, 4 => 0x18000000000400000042040000000006000000000380000100408000000000a00000121020000080081000000000180000000004000001610200000090810000001840800001882040000016102000006a8810000045440800001a820a000000e10200000408828000030040800001882040000000002000006008100000314414000000000a00000c810500000640828000025041400000000020000000006
  | 8, 5 => 0x640828000000001800001aa204000001210500000000008000000001800000282040000081105000000000100000000008000001c20a000000000500000868828000000001c000021220a000000e102000004a0828000035040800000000040000000007000006208280000058414000000000e0000012105000006088100000000008000020a2040000055105000000000380000100408000000000a0000016102
  | 8, 6 => 0x64082800000000180000000008000000e102000006408280000210414000000000c000000e102000008a88280000304408000019020a0000000005000008088100000410414000019020a0000000001000002088100000154408000010a20a0000006102000000908280000000004000010820a000010c1020000042082800000184080000000002000010410500000640828000003841400000242040000016105
  | 8, 7 => 0x908100000350414000021a2040000095105000006a8828000000001800000000040000000006000008608100000310408000008020400000c8105000000308100000324414000000000a0000041105000006a8828000040040800000242040000114102000000108100000430408000002c20a000010d102000000708100000420414000019020a0000016102000000308280000038408000010220a0000081105
  | 8, 8 => 0x4088280000154408000002a20a0000016105000000908100000000008000022820a00000000010000040882800003544080000000002000000e105000008a0828000000000800001a82040000006102000006088100000000014000001c20a000000210200000620828000000000800000042040000000006000004a882800000184140000000002000000610500000070828000000000800001882040000000006
  | 8, 9 => 0xb08100000018414000010220a0000016102000000708100000050408000002c20a000000e105000000b0828000002841400001882040000000002000000308280000450408000001c2040000081105000006208100000320414000000000e0000000006000004088280000000004000010220a000000a1050000007081000003204140000180204000011510500000090810000000001c00000000020000000002
  | 8, 10 => 0x2a08280000008408000000000c0000000002000000000000000018414000002a20a0000000002000008288280000314408000018020400000c4102000008608280000058414000000000e0000000002000008a88100000450414000000c20a0000012105000000000100000204414000000c20a00000401020000007082800000184140000200204000000e10200000090828000005040800000242040000012105
  | 8, 11 => 0x860828000005841400001a820a0000000006000000908280000450408000018820a0000016105000000a0810000004840800000000020000000007000000b0828000000001400000aa20a00000c4102000000708100000048408000000000e000001610500000868828000000001800000aa2040000016105000000b08280000000008000000c20a0000054105000006a8810000004840800000042040000016102
  | 8, 12 => 0x38000031040800001802040000015105000000000180000054414000000000e0000000005000000000300000434408000000000a0000012102000006208280000424414000000000c0000115105000000b08100000038414000000000a000010c105000004088280000048414000002c20a00000c410200000000010000000001c000000c204000000000400000000028000000001c000002c2040000016102
  | 8, 13 => 0x428828000000001800001aa20a00000161020000009082800003204140000000002000010d1050000086082800000584080000000004000010d105000008a0810000000001c000002c2040000015105000000a88280000050408000000000c000000e10200000090828000001840800000822040000000001000000000080000058408000001c20400000c41020000003082800000384140000000002000000e105
  | 8, 14 => 0x6a882800000544140000024204000000e102000000708280000310408000002a20a0000115102000002088100000054414000002c204000000e105000000508280000058414000000000a0000012102000006208100000054414000000000a0000012102000000708280000000014000002c20a000001210500000070828000043440800000000040000085105000000000300000038414000000000200000c8105
  | 8, 15 => 0x48414000022a20a00000d4102000008a88280000048408000002420a0000000002000000000280000354414000001c2040000000002000000a88280000454414000002c20400000c4102000000000380000054414000002c2040000000007
  | 9, 0 => 0x8000000000a0000000002000000000100000000008000000000a00000000050000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000014000000000a0000000005000000000280000000014000000000a0000000002000000000100000000014000000000a0000000005
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 5 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 6 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 7 => checkCutEntry dom_123 roots_123 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 149 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 149 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 571 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 560 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 571 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))))))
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
private theorem z8_304 : ∀ i, 304 ≤ i → i < 315 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 304 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 315 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 25 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 25 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920862296432818584047872638976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [8, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109993__k11_aux

theorem PEqualNP.Outside.V_meta_109993__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862296432818584047872638976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862296432818584047872638976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109993__k11_aux.upper, PEqualNP.Outside.V_meta_109993__k11_aux.lower⟩
